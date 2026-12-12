#!/usr/bin/env python3
"""Map each comparator theorem name to the @[enumerative_combinatorics] label on its library
declaration (source-text analysis). Usage: python3 -I map_challenge_labels.py <repo-root>"""
import json, re, sys, pathlib, collections
root = pathlib.Path(sys.argv[1])
names = json.loads((root / "Comparator/comparator.json").read_text())["theorem_names"]
decl = re.compile(r'((?:@\[[^\]]*\]\s*)*)(?:(?:private|protected|noncomputable)\s+)*'
                  r'(?:theorem|lemma|def|abbrev|instance|structure)\s+([^\s:({\[]+)', re.M)
label_of = {}
for f in (root / "EnumerativeCombinatorics").rglob("*.lean"):
    txt = f.read_text(encoding="utf-8")
    ns_stack = []
    # namespace tracking (simple, line-based)
    pos_ns = [(m.start(), m.group(1), m.group(2)) for m in re.finditer(r'^(namespace|end)\s+(\S+)', txt, re.M)]
    for m in decl.finditer(txt):
        ns = []
        for p, kind, nm in pos_ns:
            if p > m.start(): break
            if kind == "namespace": ns.append(nm)
            elif ns and ns[-1] == nm: ns.pop()
            elif ns and ns[-1].endswith("." + nm): ns.pop()
        full = ".".join(ns + [m.group(2)])
        labs = re.findall(r'enumerative_combinatorics\s+"([^"]+)"', m.group(1))
        if labs: label_of[full] = labs[0]
mapped = {n: label_of.get(n) for n in names}
unl = [n for n, l in mapped.items() if l is None]
labs = collections.Counter(l for l in mapped.values() if l)
out = {"challenge_names": len(names), "names_with_label": len(names) - len(unl),
       "names_without_label": len(unl), "distinct_labels_among_challenge": len(labs),
       "labels_with_multiple_challenge_statements": sum(1 for v in labs.values() if v > 1),
       "distinct_labels_by_kind": dict(collections.Counter(l.split('_')[0] for l in labs)),
       "unlabelled_examples": unl[:15]}
json.dump(out, sys.stdout, indent=1); print()
json.dump(mapped, open(root / "research/rlt-ec-001a/challenge-label-map.json", "w"), indent=1)
