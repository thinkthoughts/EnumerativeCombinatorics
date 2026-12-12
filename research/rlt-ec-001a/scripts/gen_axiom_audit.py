#!/usr/bin/env python3
"""Generate AxiomAudit.lean: kernel-environment axiom closure for every comparator theorem
plus every declaration carrying an @[enumerative_combinatorics] tag is out of scope here
(tags are not stored in the environment: the attribute's `add` is a no-op).
Usage: python3 -I gen_axiom_audit.py <repo-root> > AxiomAudit.lean"""
import json, sys, pathlib
root = pathlib.Path(sys.argv[1])
names = json.loads((root / "Comparator/comparator.json").read_text())["theorem_names"]
print("import EnumerativeCombinatorics\nopen Lean Elab Command\n")
print("def rltNames : List Name := [")
print(",\n".join(f"  `{n}" for n in names))
print("]\n")
print('''run_cmd do
  let env ← getEnv
  let mut missing : Nat := 0
  let mut tally : Std.HashMap Name Nat := {}
  let mut nonStd : Array (Name × Array Name) := #[]
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in rltNames do
    unless env.contains n do
      missing := missing + 1
      logInfo m!"MISSING {n}"
      continue
    let axs ← liftCoreM (Lean.collectAxioms n)
    for a in axs do
      tally := tally.insert a ((tally.getD a (0 : Nat)) + 1)
    if axs.any (fun a => !std.contains a) then
      nonStd := nonStd.push (n, axs)
  logInfo m!"RLT-AXIOM-AUDIT checked={rltNames.length} missing={missing} nonstandard={nonStd.size}"
  for (a, c) in tally.toList do
    logInfo m!"RLT-AXIOM-TALLY {a} {c}"
  for (n, axs) in nonStd do
    logInfo m!"RLT-NONSTD {n} {axs}"
''')
print("#print axioms EnumerativeCombinatorics.moebius_inversion_Iic_iff")
print("#print axioms EnumerativeCombinatorics.lagrange_inversion")
print("#print axioms EnumerativeCombinatorics.numSYT_eq_factorial_div_prod_hookLength")
for n in ["moebius_inversion_Iic_iff", "lagrange_inversion", "numSYT_eq_factorial_div_prod_hookLength"]:
    print(f"#check @EnumerativeCombinatorics.{n}")
print("set_option pp.all false in\n#print EnumerativeCombinatorics.hookLength")
print("#print EnumerativeCombinatorics.numSYT")
print("#print IncidenceAlgebra.mu")
print("#print PowerSeries.substInvOfIsUnit")
