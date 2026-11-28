#!/usr/bin/env python3
"""Contributor accounting, using batch descriptions and paginated GitHub fixtures."""
import contextlib
import io
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    'contributors', Path(__file__).resolve().parents[1] / 'contributors.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)


def page(nodes, more=False, cursor=None):
    return {'nodes': nodes, 'pageInfo': {'hasNextPage': more, 'endCursor': cursor}}


def pr(number, login='alice', title='refactor: simplify a proof', body='', comments=()):
    return {'number': number, 'title': title, 'body': body, 'headRefName': 'cleanup',
            'author': {'__typename': 'User', 'login': login}, 'comments': page(list(comments))}


def notice(body, association='COLLABORATOR'):
    return {'body': body, 'url': 'https://example.test/comment', 'authorAssociation': association}


class ContributorsTest(unittest.TestCase):
    def test_batch_539_inclusions_exclusions_and_incidental_links(self):
        body = f'''This lands #412 and #413, ported onto #324.
From https://github.com/{c.REPO}/pull/262, all of:
- https://github.com/{c.REPO}/pull/174 refactor: reuse translation invariance
- #54 proof cleanup
Added here:
- #155 clear denominators
Two PRs from #262 are not included:
- #116 conflicts
- #242 conflicts
Not included:
- #400 needs rebasing
'''
        self.assertEqual(c.included_prs(body), {174, 54, 155})

    def test_real_exclusion_headings_with_explanations(self):
        for heading in ['Left out for other reasons:',
                        'Left out because they are labelled `awaiting-author`:',
                        'Excluded PRs (conflicts):']:
            with self.subTest(heading=heading):
                self.assertEqual(c.included_prs(
                    'Included:\n- #174 cleanup\n' + heading + '\n- #120 conflicts'), {174})

    def test_multiple_prs_in_exclusion_bullet(self):
        self.assertEqual(c.included_prs(
            'Included:\n- #1 cleanup\n- #2 cleanup\n- #3 cleanup\n'
            'Not included (conflicts):\n- #1, #2 and #4: conflict with #3'), {3})

    def test_attributed_commits_sentence(self):
        self.assertEqual(c.included_prs(
            'Apply the reviewed group from #91, preserving the attributed commits from '
            '#70, #71 and #75. This restores proofs from #57.'), {70, 71, 75})

    def test_exclusion_wins_and_later_inclusion_section_resumes(self):
        self.assertEqual(c.included_prs('''Included:
- #1 cleanup
Excluded:
- #1 conflicts
- #2 conflicts
## Included
- [x] #3 cleanup
> - #4 quoted example
```
- #5 code example
```
- https://github.com/another/repo/pull/6 unrelated
'''), {3})

    def test_closed_listed_pr_counts_without_a_closure_comment(self):
        batch = pr(539, title='chore: batch cleanups', body='Included:\n- #174 cleanup')
        with patch.object(c, 'comments', side_effect=AssertionError('unnecessary comment scan')):
            self.assertEqual(list(c.batch_merged([pr(174)], {539: batch}))[0]['number'], 174)

    def test_unmerged_batch_and_incidental_mentions_do_not_count(self):
        closed_batch = pr(539, title='chore: batch cleanups', body='- #174 cleanup')
        ordinary = pr(600, body='- #174 needs work')
        self.assertEqual(list(c.batch_merged([pr(174), closed_batch], {600: ordinary})), [])

    def test_real_closure_notices(self):
        notices = [
            f'This PR is now merged as part of https://github.com/{c.REPO}/pull/539, '
            'which batches small cleanups into one full build.',
            "Closing: this landed on main in #539, which merged the #262 batch as a single commit.",
        ]
        for text in notices:
            with self.subTest(text=text):
                self.assertEqual([p['number'] for p in c.batch_merged(
                    [pr(174, comments=[notice(text)])], {539: pr(539)})], [174])

    def test_rejected_proposed_untrusted_or_foreign_confirmation(self):
        texts = [
            'This PR will be merged as part of #539.',
            'This PR was not merged as part of #539.',
            'Superseded by #539; changes were not included.',
            'This PR is now merged as part of https://github.com/other/repo/pull/539.',
            'This PR is now merged as part of #999.',
        ]
        for text in texts:
            with self.subTest(text=text):
                self.assertEqual(list(c.batch_merged(
                    [pr(174, comments=[notice(text)])], {539: pr(539)})), [])
        self.assertEqual(list(c.batch_merged([pr(174, comments=[notice(
            'This PR is now merged as part of #539.', 'NONE')])], {539: pr(539)})), [])

    def test_comment_pagination(self):
        original = pr(174)
        original['comments'] = page([], True, 'next')
        response = {'data': {'repository': {'pullRequest': {'comments': page([
            notice('This PR is now merged as part of #539.')])}}}}
        with patch.object(c, 'gh_graphql', return_value=response) as api:
            self.assertEqual([p['number'] for p in c.batch_merged([original], {539: pr(539)})], [174])
            self.assertEqual(api.call_args.args[0]['after'], 'next')
            self.assertEqual(api.call_args.args[0]['number'], 174)

    def test_pull_request_pagination(self):
        responses = [{'data': {'repository': {'pullRequests': page([pr(1)], True, 'next')}}},
                     {'data': {'repository': {'pullRequests': page([pr(2)])}}}]
        with patch.object(c, 'gh_graphql', side_effect=responses) as api:
            self.assertEqual([p['number'] for p in c.pull_requests('main', 'CLOSED')], [1, 2])
            self.assertEqual(api.call_args.args[0]['after'], 'next')
            self.assertTrue(api.call_args.args[0]['comments'])

    def test_deduplication_across_bases_batches_and_pending(self):
        batch1 = pr(539, title='chore: batch cleanups', body='- #174 cleanup')
        batch2 = pr(600, title='chore: batch more', body='- #174 cleanup\n- #1 cleanup')
        direct = pr(1)
        closed = pr(174)
        def pulls(base, state):
            return [direct, batch1, batch2] if state == 'MERGED' else [closed, direct]
        output = io.StringIO()
        with patch.object(c, 'pull_requests', side_effect=pulls), \
                patch.object(c, 'pending', return_value=[closed, direct]), \
                patch('sys.argv', ['contributors.py', '--pending', '174']), \
                contextlib.redirect_stdout(output):
            c.main()
        self.assertIn('2 total', output.getvalue())
        self.assertIn('1 via batches', output.getvalue())
        self.assertNotIn('3 total', output.getvalue())

    def test_ci_pr_about_batches_is_not_a_batch(self):
        self.assertFalse(c.is_batch(pr(1051, title='Batch queue: build on the hand-made batch')))
        self.assertTrue(c.is_batch(pr(438, title='Post-module-consolidation batch',
                                      body='This batches various PRs onto `main`.')))

    def test_aliases_bots_batches_and_auditable_totals(self):
        merged = pr(1, 's-celles')
        closed = pr(174, 's-celles-bot')
        bot = pr(3); bot['author']['__typename'] = 'Bot'
        deleted = pr(4); deleted['author'] = None
        batch = pr(539, title='chore: batch cleanups')
        seen = {p['number']: p for p in [merged, closed, bot, deleted, batch]}
        output = c.render(seen, {174: closed})
        self.assertIn('2 total', output)
        self.assertIn('[1 merged]', output)
        self.assertIn(f'1 via batches ([#174](https://github.com/{c.REPO}/pull/174))', output)
        self.assertEqual(c.counts(seen.values()), {'s-celles': 2})


if __name__ == '__main__':
    unittest.main()
