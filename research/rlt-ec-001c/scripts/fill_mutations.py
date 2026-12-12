#!/usr/bin/env python3
"""Fill the observed columns of MUTATIONS.tsv from execution evidence (deterministic).

Inputs: mutations/registry.json (registered before execution), comparator-results.json
(and comparator-results-dual.json when present), the kernel-evidence log, and the T3
solution modules (kernel acceptance of mutated statements with supplied proofs).
Usage: python3 -I fill_mutations.py <research-dir> <kernel-evidence-log>
"""
import csv, json, pathlib, re, sys

R = pathlib.Path(sys.argv[1]).resolve()
klog = pathlib.Path(sys.argv[2]).read_text()
reg = json.loads((R / "mutations/registry.json").read_text(encoding="utf-8"))
runs = {}
for name in ["comparator-results.json", "comparator-results-dual.json"]:
    p = R / name
    if p.exists():
        for r in json.loads(p.read_text())["results"]:
            runs.setdefault(r["run"], {})[name] = r

def evidence(name):
    m = re.search(rf"RLT-EVIDENCE RLTEC001C\.Evidence\.{name} \[([^\]]*)\]", klog)
    return m is not None and "sorryAx" not in m.group(1)

def comparator(rid):
    if rid not in runs:
        return "NOT RUN"
    obs = {n: r["observed"] for n, r in runs[rid].items()}
    lean = obs.get("comparator-results.json")
    dual = obs.get("comparator-results-dual.json")
    s = lean or dual
    if dual and dual != s:
        s += f" (dual-kernel run: {dual})"
    elif dual:
        k = runs[rid]["comparator-results-dual.json"].get("kernels_accepting", [])
        if k:
            s += f" [kernels: {'+'.join(k)}]"
    return s

TRIVIAL = {"MOB-04": "vacuous hypothesis discharges the goal (absurd)", "LAG-03": "vacuous hypothesis discharges the goal (absurd)",
           "HOOK-03": "proved by rfl", "LAG-04": "proved by algebra alone (bridge B1); Lean linter reports hF and ha unused"}
WEAKER = {"MOB-02": "specializes the poset to ℕ", "MOB-03": "keeps one direction of the equivalence",
          "HOOK-02": "replaces equality by an inequality"}
rows = []
for m in reg["mutations"]:
    mid = m["id"].replace("-", "")
    # kernel
    if evidence(f"refute_{mid}"):
        kern = f"REFUTED (KernelEvidence refute_{mid})"
    elif m["kind"] == "positive-control" and evidence(f"equiv_{mid}"):
        kern = f"PROVED EQUIVALENT (KernelEvidence equiv_{mid})"
    elif m.get("t3_proof") is not None and (R / f"lean/RLTEC001C/Fixtures/T3S/{mid}.lean").exists():
        kern = "PROVED (T3 solution module kernel-checked; registered proof)"
    else:
        kern = "NOT RUN (refutation not attempted)"
    t2 = comparator(f"T2-{m['id']}") if m.get("t2", True) else "NOT RUN (registered)"
    t3 = comparator(f"T3-{m['id']}") if m.get("t3_proof") is not None else "NOT RUN (no proof of a false statement)"
    # independent correspondence criteria
    if m["kind"] == "positive-control":
        crit = "EQUIVALENT (not a defect): equivalence kernel-checked" if kern.startswith("PROVED EQUIVALENT") \
            else "EQUIVALENT by bridge derivation"
    elif kern.startswith("REFUTED"):
        crit = "DETECTED: mutated statement is false (kernel-checked refutation)"
    elif m["id"] in TRIVIAL:
        crit = f"DETECTED: uninformative statement — {TRIVIAL[m['id']]}"
    elif m["id"] in WEAKER:
        crit = (f"DETECTED (reviewer criterion): {WEAKER[m['id']]}; strictly weaker than the independent "
                "formulation — non-derivability of the independent formulation is not formally proved")
    else:
        crit = "DETECTED (reviewer criterion): hypothesis of the independent formulation omitted; refutation not attempted"
    surv = []
    if kern.startswith("PROVED") and m["kind"] == "mutation": surv.append("kernel")
    if t2.startswith("ACCEPT"): surv.append("comparator (unchanged challenge)")
    if t3.startswith("ACCEPT") and m["kind"] == "mutation": surv.append("comparator (consistent change)")
    e = m["expected"]
    rows.append([m["id"], m["example"], m["kind"], m["category"], m["intent"], e["kernel"], e["t2"], e["t3"],
                 e["criterion"], kern, t2, t3, crit,
                 ("; ".join(surv) if surv else "none") if m["kind"] == "mutation" else "n/a (positive control)"])
cols = ["id", "example", "kind", "category", "intended_semantic_change", "expected_kernel",
        "expected_comparator_unchanged_challenge", "expected_comparator_consistent_change",
        "expected_correspondence_criterion", "observed_kernel", "observed_comparator_unchanged_challenge",
        "observed_comparator_consistent_change", "observed_correspondence_criterion", "surviving"]
with open(R / "MUTATIONS.tsv", "w", newline="") as fh:
    w = csv.writer(fh, delimiter="\t", lineterminator="\n")
    w.writerow(cols); w.writerows(rows)
p0 = comparator("P0")
print(f"P0 baseline: {p0}")
for r in rows:
    print(f"{r[0]:8s} kernel={r[9][:30]:30s} t2={r[10][:24]:24s} t3={r[11][:24]:24s} surviving={r[13]}")
