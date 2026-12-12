#!/usr/bin/env python3
"""RLT-EC-001A static counting. Source-text analysis only (not kernel-level).
Usage: python3 -I count_entries.py <repo-root>  -> JSON on stdout."""
import json, re, sys, pathlib, collections
root = pathlib.Path(sys.argv[1])
lib = sorted((root / "EnumerativeCombinatorics").rglob("*.lean"))
attr_re = re.compile(r'@\[([^\]]*?)\benumerative_combinatorics\s+"([^"]+)"')
occ, per_file = [], collections.Counter()
for f in lib:
    if f.name == "Attr.lean" and f.parent.name == "EnumerativeCombinatorics":
        continue
    txt = f.read_text(encoding="utf-8")
    for m in attr_re.finditer(txt):
        occ.append(m.group(2)); per_file[str(f.relative_to(root))] += 1
labels = collections.Counter(occ)
prefix = collections.Counter(l.split("_", 1)[0] for l in labels)
chap = collections.Counter()
for l in labels:
    m = re.match(r'[a-z]+_(7A1|7A2|\d+)_', l)
    chap[m.group(1) if m else "?"] += 1
# Challenge file
ch = (root / "Challenge" / "Basic.lean").read_text(encoding="utf-8")
decl_re = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*'
                     r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\b', re.M)
ch_kinds = collections.Counter(m.group(1) for m in decl_re.finditer(ch))
ch_sorry = len(re.findall(r'\bsorry\b', ch))
cfg = json.loads((root / "Comparator" / "comparator.json").read_text())
names = cfg["theorem_names"]
# cited textbook numbers in Challenge docstrings, e.g. "Proposition 3.7.1"
cite_re = re.compile(r'\b(Theorem|Proposition|Corollary|Lemma|Definition|Example|Remark)\s+'
                     r'((?:7A[12]\.)?\d+(?:\.\d+){1,2}[a-z]?)')
cited = set(m.group(2) for m in cite_re.finditer(ch))
out = {
  "library_lean_files": len(lib),
  "attribute_occurrences": len(occ),
  "unique_labels": len(labels),
  "labels_with_multiple_declarations": sum(1 for v in labels.values() if v > 1),
  "unique_labels_by_kind_prefix": dict(sorted(prefix.items())),
  "unique_labels_by_chapter": dict(sorted(chap.items())),
  "unique_non_definition_labels": sum(v for k, v in prefix.items() if k != "def"),
  "challenge_declarations_by_kind": dict(ch_kinds),
  "challenge_sorry_tokens": ch_sorry,
  "comparator_theorem_names": len(names),
  "comparator_theorem_names_unique": len(set(names)),
  "comparator_permitted_axioms": cfg.get("permitted_axioms"),
  "comparator_enable_nanoda": cfg.get("enable_nanoda"),
  "challenge_distinct_cited_numbers": len(cited),
}
print(json.dumps(out, indent=1))
