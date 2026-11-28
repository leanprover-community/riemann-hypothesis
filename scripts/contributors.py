#!/usr/bin/env python3
"""Build CONTRIBUTORS.md from merged PRs, including confirmed batch integrations.

Counts GitHub merges into `main` or `alpoge`, plus closed PRs explicitly listed as included
in those merged batches. Exclusion lists and incidental links are ignored. Maintainer comments
confirming integration through a merged PR also count, for older batches without an explicit list.
This is conservative: unrecognised inclusion/closure wording needs manual review. `--pending`
remains an explicit override. Accounts in `ALIASES` are credited to their owners; bots and batch
PRs are excluded. Every PR counts once, even when several batches mention it.

Usage: python3 scripts/contributors.py [--pending N ...] > CONTRIBUTORS.md
`--pending` counts open pull requests that a batch is about to merge. Needs `gh`, logged in.
"""
import argparse
from collections import Counter
import json
import re
import subprocess
import sys

REPO = "leanprover-community/riemann-hypothesis"
# Accounts that act for a person ("Bot of @x" on their profile): their pull requests are credited
# to that person.
ALIASES = {"s-celles-bot": "s-celles"}
OWNER, NAME = REPO.split("/")
QUERY = """
query($owner: String!, $name: String!, $base: String, $state: PullRequestState!,
      $comments: Boolean!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: [$state], baseRefName: $base, first: 100, after: $after) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number title body headRefName author { __typename login }
        comments(first: 100) @include(if: $comments) {
          pageInfo { hasNextPage endCursor }
          nodes { body url authorAssociation }
        }
      }
    }
  }
}
"""


COMMENTS_QUERY = """
query($owner: String!, $name: String!, $number: Int!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      comments(first: 100, after: $after) {
        pageInfo { hasNextPage endCursor }
        nodes { body url authorAssociation }
      }
    }
  }
}
"""
TRUSTED = {"OWNER", "MEMBER", "COLLABORATOR"}
# Deliberately match explicit confirmations, not arbitrary references to other PRs.
REFERENCE = rf"(?:https://github\.com/{re.escape(REPO)}/pull/|#)([1-9][0-9]*)\b"
INTEGRATED = re.compile(
    r"\b(?:this (?:PR|pull request) (?:is now |was |has been )?merged "
    r"(?:as part of|via|through|in)|this landed (?:on `?(?:main|alpoge)`? )?in)\s+"
    + REFERENCE, re.IGNORECASE)


def gh_graphql(variables, query=QUERY):
    args = ["gh", "api", "graphql", "-f", f"query={query}"]
    for key, value in variables.items():
        if value is not None:
            args += ["-F" if isinstance(value, (bool, int)) else "-f",
                     f"{key}={str(value).lower() if isinstance(value, bool) else value}"]
    data = json.loads(subprocess.run(args, check=True, capture_output=True, text=True).stdout)
    if data.get("errors"):
        raise RuntimeError(f"GitHub GraphQL errors: {data['errors']}")
    return data


def pull_requests(base, state):
    after = None
    while True:
        data = gh_graphql({"owner": OWNER, "name": NAME, "base": base, "state": state,
                           "comments": state == "CLOSED", "after": after})
        page = data["data"]["repository"]["pullRequests"]
        yield from page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            return
        after = page["pageInfo"]["endCursor"]


def comments(pr):
    page = pr["comments"]
    while True:
        yield from page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            return
        data = gh_graphql({"owner": OWNER, "name": NAME, "number": pr["number"],
                           "after": page["pageInfo"]["endCursor"]}, COMMENTS_QUERY)
        page = data["data"]["repository"]["pullRequest"]["comments"]


def leading_prs(text):
    """Only the leading PR list: references in a title or explanation are incidental."""
    while match := re.match(REFERENCE, text):
        yield int(match[1])
        text = text[match.end():]
        separator = re.match(r"\s*(?:,\s*(?:and\s+)?|and\s+)", text)
        if not separator:
            return
        text = text[separator.end():]


def included_prs(body):
    """Read PR bullets in inclusion lists, never all references in the batch description."""
    included, excluded = set(), set()
    accepting, fenced = True, False
    for line in body.splitlines():
        text = line.strip()
        if text.startswith("```"):
            fenced = not fenced
        if fenced or text.startswith(">"):
            continue
        heading = text.lstrip("# ").strip("* ").rstrip(":").lower()
        if re.match(r"(?:not included|excluded|left out|deferred)\b|.*\b(?:not included|left out)$",
                    heading):
            accepting = False
        elif re.match(r"(?:included(?: PRs)?|added here|from .*)$", heading, re.IGNORECASE):
            accepting = True
        # Older batches, such as #115, put their inclusion list in a sentence.
        attributed = re.search(r"preserving the attributed commits from ([^.]+)", text,
                               re.IGNORECASE)
        if attributed and accepting:
            included.update(int(m[1]) for m in re.finditer(REFERENCE, attributed[1]))
        bullet = re.match(r"[-*]\s+(?:\[[xX ]\]\s+)?(.*)", text)
        if bullet:
            (included if accepting else excluded).update(leading_prs(bullet[1]))
    return included - excluded


def batch_merged(closed, merged):
    """A closed PR needs an inclusion list or a trusted integration notice in a merged PR."""
    listed = set()
    for batch in merged.values():
        if is_batch(batch):
            listed.update(included_prs(batch["body"]))
    for pr in closed:
        if pr["number"] in listed:
            yield pr
            continue
        for comment in comments(pr):
            if comment["authorAssociation"] not in TRUSTED:
                continue
            matches = INTEGRATED.finditer(comment["body"])
            if any(int(match[1]) != pr["number"] and int(match[1]) in merged for match in matches):
                yield pr
                break


def is_batch(pr):
    title = pr["title"].lower()
    return (title.startswith("chore: batch ")
            or (title.startswith("land ") and title.endswith(" batch"))
            or pr.get("body", "").startswith("This batches ")
            or pr.get("headRefName", "").startswith("batch/"))


def contributor(pr):
    author = pr["author"]
    if author is None or author["__typename"] == "Bot" or is_batch(pr):
        return None
    login = ALIASES.get(author["login"], author["login"])
    return None if login.endswith("[bot]") else login


def counts(pull_requests):
    tally = Counter()
    for pr in pull_requests:
        login = contributor(pr)
        if login:
            tally[login] += 1
    return tally


def pending(numbers):
    for number in numbers:
        out = subprocess.run(["gh", "pr", "view", str(number), "-R", REPO, "--json",
                              "number,title,author"], check=True, capture_output=True, text=True)
        pr = json.loads(out.stdout)
        login = pr["author"]["login"]
        bot = pr["author"].get("is_bot") or login.endswith("[bot]") or login.startswith("app/")
        yield {"number": pr["number"], "title": pr["title"],
               "author": {"__typename": "Bot" if bot else "User", "login": login}}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--pending", nargs="*", type=int, default=[])
    args = parser.parse_args()
    merged = {pr["number"]: pr for base in ("main", "alpoge")
              for pr in pull_requests(base, "MERGED")}
    closed = pull_requests(None, "CLOSED")
    batched = {pr["number"]: pr for pr in batch_merged(closed, merged)
               if pr["number"] not in merged}
    seen = {**merged, **batched}
    for pr in pending(args.pending):
        seen.setdefault(pr["number"], pr)
    sys.stdout.write(render(seen, batched))


def render(seen, batched):
    tally = counts(seen.values())
    direct = counts(pr for number, pr in seen.items() if number not in batched)
    lines = [
        "# Contributors",
        "",
        "Contributors by total accepted pull requests, including closed PRs listed in merged batches "
        "or explicitly confirmed integrated by maintainers. Both editions, "
        f"including the earlier edition preserved on [`alpoge`](https://github.com/{REPO}/tree/alpoge) "
        "are counted. Batch-integrated PRs are linked separately because GitHub does not mark "
        "them merged. Detection uses inclusion lists and explicit maintainer confirmations; other wording "
        "may need manual review. This file is generated by `scripts/contributors.py`.",
        "",
    ]
    for login, count in sorted(tally.items(), key=lambda item: (-item[1], item[0].lower())):
        link = f"https://github.com/{REPO}/pulls?q=is%3Apr+is%3Amerged+author%3A{login}"
        parts = [f"[{direct[login]} merged]({link})"] if direct[login] else []
        numbers = sorted(n for n in batched if n in seen and contributor(seen[n]) == login)
        if numbers:
            links = ", ".join(f"[#{n}](https://github.com/{REPO}/pull/{n})" for n in numbers)
            parts.append(f"{len(numbers)} via batches ({links})")
        lines.append(f"- [{login}](https://github.com/{login}): {count} total — " + "; ".join(parts))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    main()
