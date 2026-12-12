#!/usr/bin/env python3
"""RLT-EC-001C evidence manifest.

Deterministic artifacts (sources, registered fixtures, generated correspondence records) are
listed in SHA256SUMS; `--check` verifies them. Execution logs and timing-bearing results vary
between runs and are listed in SHA256SUMS-LOGS for provenance only (never checked).
Usage: python3 -I sha256sums.py <research-dir> [--write | --check]
"""
import hashlib, pathlib, sys

R = pathlib.Path(sys.argv[1]).resolve()
mode = sys.argv[2] if len(sys.argv) > 2 else "--write"
VARIABLE_PREFIXES = ("logs/",)
VARIABLE_FILES = {"comparator-results.json", "comparator-results-dual.json", "SHA256SUMS",
                  "SHA256SUMS-LOGS", "mutations/configs"}
EXCLUDE_PARTS = {".lake", "__pycache__"}

def files():
    for p in sorted(R.rglob("*")):
        if p.is_file() and not EXCLUDE_PARTS & set(p.relative_to(R).parts):
            yield p.relative_to(R).as_posix()

def variable(rel):
    return rel.startswith(VARIABLE_PREFIXES) or rel in VARIABLE_FILES or rel.startswith("mutations/configs/") \
        or rel.endswith("-partial.json")

def h(rel):
    return hashlib.sha256((R / rel).read_bytes()).hexdigest()

det = [r for r in files() if not variable(r)]
var = [r for r in files() if variable(r) and r not in ("SHA256SUMS", "SHA256SUMS-LOGS")]
if mode == "--write":
    (R / "SHA256SUMS").write_text("".join(f"{h(r)}  {r}\n" for r in det))
    (R / "SHA256SUMS-LOGS").write_text("".join(f"{h(r)}  {r}\n" for r in var))
    print(f"wrote SHA256SUMS ({len(det)} deterministic) and SHA256SUMS-LOGS ({len(var)} variable)")
else:
    bad = []
    for line in (R / "SHA256SUMS").read_text().splitlines():
        d, rel = line.split("  ", 1)
        if not (R / rel).exists() or h(rel) != d:
            bad.append(rel)
    listed = {l.split("  ", 1)[1] for l in (R / "SHA256SUMS").read_text().splitlines()}
    print("mismatched:", bad)
    print(f"checked={len(listed)} mismatched={len(bad)}")
    sys.exit(1 if bad else 0)
