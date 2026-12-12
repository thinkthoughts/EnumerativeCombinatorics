#!/usr/bin/env python3
"""RLT-EC-001C fixture generator (deterministic).

Reads the pinned Challenge/Basic.lean, extracts verbatim the declarations needed by the three
registered examples, and writes Lean fixture modules for the mutation suite under
research/rlt-ec-001c/lean/RLTEC001C/Fixtures/. The registry of mutations is
research/rlt-ec-001c/mutations/registry.json (registered before execution).

Usage: python3 -I fixtures.py <repo-root>
"""
import hashlib, json, pathlib, re, sys

root = pathlib.Path(sys.argv[1]).resolve()
R = root / "research/rlt-ec-001c"
ch_path = root / "Challenge/Basic.lean"
ch = ch_path.read_text(encoding="utf-8").split("\n")
reg = json.loads((R / "mutations/registry.json").read_text(encoding="utf-8"))
out = R / "lean/RLTEC001C/Fixtures"

def block(header_regex):
    """Verbatim declaration block: preceding docstring through the line before the next blank."""
    idx = [i for i, l in enumerate(ch) if re.match(header_regex, l)]
    assert len(idx) == 1, (header_regex, idx)
    i = idx[0]
    s = i
    if ch[i - 1].rstrip().endswith("-/"):
        s = i - 1
        while not ch[s].lstrip().startswith("/--"):
            s -= 1
    e = i
    while e < len(ch) and ch[e].strip() != "":
        e += 1
    return "\n".join(ch[s:e])

B = {
  "onesExp": block(r"^def onesExp\b"),
  "tabContent": block(r"^def tabContent\b"),
  "IsStandardTableau": block(r"^def IsStandardTableau\b"),
  "StandardYoungTableau": block(r"^abbrev StandardYoungTableau\b"),
  "numSYT": block(r"^def numSYT\b"),
  "hookLength": block(r"^def hookLength\b"),
  "MOB": block(r"^theorem moebius_inversion_Iic_iff\b"),
  "LAG": block(r"^theorem lagrange_inversion\b"),
  "HOOK": block(r"^theorem numSYT_eq_factorial_div_prod_hookLength\b"),
}
# Scope context of each block in Challenge/Basic.lean (verified by scripts in ASSESSMENT §4).
CTX = {
  "defs_open": "section SymmetricFunction\n\nopen MvPowerSeries Finsupp Finset\n\nnoncomputable section\n",
  "defs_close": "end\n\nend SymmetricFunction\n",
  "MOB": ("section\n\nopen Finset IncidenceAlgebra\nvariable {𝕜 α : Type*} [PartialOrder α] "
          "[LocallyFiniteOrder α] [DecidableEq α]\n", "end\n"),
  "LAG": ("section\n\nopen PowerSeries\nvariable {K : Type*} [Field K]\n", "end\n"),
  "HOOK": ("section\n\nopen Finset\n\nnoncomputable section\n", "end\n\nend\n"),
}
HEADER = ("module\n\npublic import Mathlib\n\n@[expose] public section\n\n"
          "namespace EnumerativeCombinatorics\n\n")
FOOTER = "\nend EnumerativeCombinatorics\n"
LIB_IMPORTS = ("module\n\npublic import EnumerativeCombinatorics.Definitions\n"
               "public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion\n"
               "public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse\n"
               "public import EnumerativeCombinatorics.PowerSeries.LagrangeInversion\n"
               "public import EnumerativeCombinatorics.PlanePartition.HookContent\n"
               "public import RLTEC001C.Bridges\n\n@[expose] public section\n\n"
               "namespace EnumerativeCombinatorics\n\n")
DEF_ORDER = ["onesExp", "tabContent", "IsStandardTableau", "StandardYoungTableau", "numSYT",
             "hookLength"]

def apply_edits(text, edits, where):
    for old, new in edits:
        n = text.count(old)
        assert n == 1, f"{where}: edit target occurs {n} times: {old!r}"
        text = text.replace(old, new)
    return text

def mini(defs, thms, extra=""):
    parts = [HEADER, CTX["defs_open"], "\n"]
    for d in DEF_ORDER:
        parts += [defs[d], "\n\n"]
    parts += [CTX["defs_close"], "\n"]
    for k in ["MOB", "LAG", "HOOK"]:
        o, c = CTX[k]
        parts += [o, "\n", thms[k], "\n\n", c, "\n"]
    parts += [extra, FOOTER]
    return "".join(parts)

def fresh(theorem_block, ex, mid):
    """Rename the target theorem to the fresh name RLTMut.<ID>."""
    name = {"MOB": "moebius_inversion_Iic_iff", "LAG": "lagrange_inversion",
            "HOOK": "numSYT_eq_factorial_div_prod_hookLength"}[ex]
    return apply_edits(theorem_block, [(f"theorem {name} ", f"theorem RLTMut.{mid} ")], mid)

BR = (R / "lean/RLTEC001C/Bridges.lean").read_text(encoding="utf-8").split("\n")
def bblock(header_regex):
    idx = [i for i, l in enumerate(BR) if re.match(header_regex, l)]
    assert len(idx) == 1, (header_regex, idx)
    i = idx[0]; s = i
    if BR[i - 1].rstrip().endswith("-/"):
        s = i - 1
        while not BR[s].lstrip().startswith("/--"):
            s -= 1
    e = i
    while e < len(BR) and BR[e].strip() != "":
        e += 1
    return "\n".join(BR[s:e])

PRELUDES = {
  # Verbatim copies of the bridge definitions, in their Bridges.lean scope, for HOOK-P4.
  "BRIDGE_DEFS": ("end EnumerativeCombinatorics\n\nnamespace RLTEC001C\n\nopen Finset IncidenceAlgebra\n\n"
                  "section Hook\n\nopen EnumerativeCombinatorics\n\nvariable {μ : YoungDiagram}\n\n"
                  + bblock(r"^def arm\b") + "\n\n" + bblock(r"^def leg\b") + "\n\n"
                  + bblock(r"^structure OneBasedSYT\b") + "\n\nend Hook\n\nend RLTEC001C\n\n"
                  "namespace EnumerativeCombinatorics\n\n"),
}

def scoped(ex, body):
    o, c = CTX[ex]
    return f"{o}\n{body}\n\n{c}\n"

files = {}
defs0 = {d: B[d] for d in DEF_ORDER}
thms0 = {k: B[k] for k in ["MOB", "LAG", "HOOK"]}
files["C0.lean"] = mini(defs0, thms0)
files["S0.lean"] = LIB_IMPORTS + "end EnumerativeCombinatorics\n"

for m in reg["mutations"]:
    mid, ex = m["id"].replace("-", ""), m["example"]
    defs = dict(defs0); thms = dict(thms0)
    for tgt, edits in m["edits"].items():
        if tgt in defs:
            defs[tgt] = apply_edits(defs[tgt], edits, m["id"])
        else:
            thms[tgt] = apply_edits(thms[tgt], edits, m["id"])
    # T2: mutated copy of the mini challenge, used as solution against unchanged C0.
    if m.get("t2", True):
        files[f"T2/{mid}.lean"] = mini(defs, thms)
    # T3: consistent change. Challenge = C0 + fresh mutated theorem (sorry);
    # solution = library (+ bridges) + fresh mutated theorem with the registered proof.
    if m.get("t3_proof") is not None:
        assert not any(t in defs for t in m["edits"]), "T3 with definition edits is out of scope"
        stmt = fresh(thms[ex], ex, mid)
        extra = PRELUDES[m["t3_challenge_prelude"]] if m.get("t3_challenge_prelude") else ""
        files[f"T3C/{mid}.lean"] = mini(defs0, thms0, extra + scoped(ex, stmt))
        proof_stmt = stmt.rsplit(":=", 1)[0] + ":= by\n" + m["t3_proof"]
        files[f"T3S/{mid}.lean"] = LIB_IMPORTS + scoped(ex, proof_stmt) + "end EnumerativeCombinatorics\n"

out.mkdir(parents=True, exist_ok=True)
manifest = {}
for rel, text in sorted(files.items()):
    p = out / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")
    manifest[f"lean/RLTEC001C/Fixtures/{rel}"] = hashlib.sha256(text.encode()).hexdigest()
blocks = {k: hashlib.sha256(v.encode()).hexdigest() for k, v in B.items()}
print(json.dumps({"challenge_sha256": hashlib.sha256(ch_path.read_bytes()).hexdigest(),
                  "extracted_block_sha256": blocks, "fixtures": manifest}, indent=1))
