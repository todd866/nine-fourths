"""The physics side may shrink. It grows only when the author raises a limit in tools/scoreboard.json."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class Scoreboard(unittest.TestCase):
    def test_no_count_is_over_its_limit(self):
        result = subprocess.run(
            [sys.executable, str(ROOT / "tools" / "scoreboard.py")], capture_output=True, text=True
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
