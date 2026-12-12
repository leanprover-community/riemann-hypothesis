"""The push build can skip staging only when the queue has an artifact to publish."""
import argparse
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch

script = Path(__file__).resolve().parents[1] / "ci-github.py"
spec = importlib.util.spec_from_file_location("ci_github", script)
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)


class QueueArtifact(unittest.TestCase):
    def test_publisher_waits_for_push_run_to_appear(self):
        sha = "a" * 40
        push = {"id": 2, "event": "push", "head_branch": "main", "status": "completed"}
        queue = {"id": 1, "event": "merge_group", "status": "completed"}
        args = argparse.Namespace(sha=sha, run_id=None, wait_minutes=1)
        for initial in ([], [queue]):
            with (self.subTest(initial=initial), patch.object(ci, "runs", side_effect=[initial, [push]]),
                  patch.object(ci, "problem", return_value=None),
                  patch.object(ci, "artifact", side_effect=lambda run, _: "cache" if run == push else None),
                  patch.object(ci.time, "sleep") as sleep, patch.object(ci, "outputs") as out):
                ci.find_run(args)
                sleep.assert_called_once()
                out.assert_called_once_with(run_id=2, artifact="cache", event="push")

    def test_completed_push_failure_is_terminal(self):
        args = argparse.Namespace(sha="a" * 40, run_id=None, wait_minutes=90)
        push = {"event": "push", "head_branch": "main", "status": "completed"}
        with (patch.object(ci, "runs", return_value=[push]), patch.object(ci, "problem", return_value="failed"),
              patch.object(ci.time, "sleep") as sleep, self.assertRaisesRegex(ValueError, "no successful")):
            ci.find_run(args)
        sleep.assert_not_called()

    def test_queue_skip_agrees_with_publisher_on_artifact_availability(self):
        sha = "a" * 40
        name = f"cache-{sha}"
        run = {"repository": {"full_name": ci.REPOSITORY}, "path": ci.WORKFLOW, "head_sha": sha,
               "event": "merge_group", "status": "completed", "conclusion": "success", "id": 1, "run_attempt": 1}
        jobs = [{"name": ci.JOB, "conclusion": "success", "labels": [ci.LABEL]}]
        for rows, available in (([], False), ([{"name": name, "expired": True}], False),
                                ([{"name": name, "expired": False}], True)):
            responses = {
                f"actions/workflows/build.yml/runs?head_sha={sha}&per_page=100": {"workflow_runs": [run]},
                "actions/runs/1/attempts/1/jobs?per_page=100": {"jobs": jobs},
                "actions/runs/1/artifacts?per_page=100": {"artifacts": rows},
            }
            with (self.subTest(rows=rows), patch.object(ci, "api", responses.__getitem__),
                  patch.object(ci, "outputs") as out):
                args = argparse.Namespace(sha=sha, run_id=None, wait_minutes=0)
                ci.queue_tested(args)
                out.assert_called_once_with(tested=str(available).lower())
                if available:
                    ci.find_run(args)
                    out.assert_called_with(run_id=1, artifact=name, event="merge_group")
                else:
                    with self.assertRaisesRegex(ValueError, "no successful self-hosted build"):
                        ci.find_run(args)


if __name__ == "__main__":
    unittest.main()
