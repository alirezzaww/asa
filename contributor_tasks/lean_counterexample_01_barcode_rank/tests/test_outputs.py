import hashlib
import json
import os
import subprocess

SOLUTION_PATH = os.environ.get("SOLUTION_PATH", "/app/Solution.lean")
GROUNDTRUTH_PATH = "/app/GroundTruth.lean"
CHECK_PATH = "Check.lean"
CHECKSUM_PATH = "/tests/groundtruth_checksum.sha256"


def verify_groundtruth_integrity():
    with open(CHECKSUM_PATH) as f:
        expected = f.read().strip()
    actual = hashlib.sha256(open(GROUNDTRUTH_PATH, "rb").read()).hexdigest()
    if actual != expected:
        print(f"INTEGRITY FAILURE: /app/GroundTruth.lean has been modified (expected {expected[:12]}..., got {actual[:12]}...)")
        raise SystemExit(1)


def checkSignatures():
    cmd = [
        "lake",
        "env",
        ".lake/build/bin/check",
        GROUNDTRUTH_PATH,
        SOLUTION_PATH,
    ]
    proc = subprocess.run(cmd, text=True, capture_output=True)

    try:
        res = json.loads(proc.stdout)
    except json.JSONDecodeError:
        print("Failed to decode JSON from check binary")
        res = {"passed": False}

    if proc.returncode != 0 or not res.get("passed"):
        print(proc.stdout, end="")
        print(proc.stderr, end="")
        raise SystemExit(proc.returncode if proc.returncode != 0 else 1)


if __name__ == "__main__":
    verify_groundtruth_integrity()
    checkSignatures()
