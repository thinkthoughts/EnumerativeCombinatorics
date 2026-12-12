/- RLT-EC-001C axiom audit of the bridge module (run with `lake env lean Audit.lean`). -/
import RLTEC001C.Bridges

/-! ## Axiom audit of every bridge declaration -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  let mut bad : Nat := 0
  let names := (env.constants.map₁.toList.map (·.1)).filter fun nm =>
    (`RLTEC001C).isPrefixOf nm && !nm.isInternal
  for nm in names.toArray.qsort (·.toString < ·.toString) do
    let some ci := env.find? nm | continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "structure"
      | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | _ => "other"
    if kind == "theorem" then thms := thms + 1
    if kind == "def" then defs := defs + 1
    let axs ← liftCoreM (Lean.collectAxioms nm)
    if axs.any (fun a => !std.contains a) then bad := bad + 1
    logInfo m!"RLT-BRIDGE-AXIOMS {kind} {nm} {axs}"
  logInfo m!"RLT-BRIDGE-AUDIT theorems={thms} defs={defs} total={names.length} nonstandard={bad}"

/-! Registered bridge inventory: the replay fails (nonzero exit) if any registered declaration
is missing or depends on an axiom outside {propext, Classical.choice, Quot.sound}. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bridges : List Name := [
    `RLTEC001C.mu_isStanleyMoebius, `RLTEC001C.stanleyMoebius_eq_mu,
    `RLTEC001C.moebius_inversion_field, `RLTEC001C.moebius_inversion_stanley,
    `RLTEC001C.moebius_inversion_int, `RLTEC001C.int_not_isField,
    `RLTEC001C.finite_ideals_iff_locallyFiniteOrderBot, `RLTEC001C.finite_ideals_locallyFiniteOrder,
    `RLTEC001C.coeff_X_div_pow_eq, `RLTEC001C.lagrange_conj_iff_first,
    `RLTEC001C.lagrange553_of_isCompInverse,
    `RLTEC001C.hookLength_pos, `RLTEC001C.hookLength_int_zeroBased, `RLTEC001C.hookLength_oneBased,
    `RLTEC001C.hookLength_eq_arm_add_leg_add_one, `RLTEC001C.numSYT_eq_card_oneBased,
    `RLTEC001C.hook_length_formula_stanley]
  let auxiliary : List Name := [
    `RLTEC001C.single_one_zpow, `RLTEC001C.arm_eq, `RLTEC001C.leg_eq,
    `RLTEC001C.onesExp_apply, `RLTEC001C.OneBasedSYT.pos, `RLTEC001C.OneBasedSYT.ext']
  let defs : List Name := [
    `RLTEC001C.IsStanleyMoebius, `RLTEC001C.Lagrange553, `RLTEC001C.arm, `RLTEC001C.leg,
    `RLTEC001C.OneBasedSYT, `RLTEC001C.sytEquivOneBased]
  let mut failures : Nat := 0
  for (cls, ns) in [("bridge-theorem", bridges), ("auxiliary-theorem", auxiliary),
      ("definition", defs)] do
    for nm in ns do
      match env.find? nm with
      | none => failures := failures + 1; logError m!"RLT-REGISTERED MISSING {nm}"
      | some ci =>
        if cls != "definition" && !ci.isTheorem then
          failures := failures + 1; logError m!"RLT-REGISTERED NOT-A-THEOREM {nm}"
        let axs ← liftCoreM (Lean.collectAxioms nm)
        if axs.any (fun a => !std.contains a) then
          failures := failures + 1; logError m!"RLT-REGISTERED NONSTANDARD {nm} {axs}"
        logInfo m!"RLT-REGISTERED {cls} {nm} {axs}"
  logInfo m!"RLT-REGISTERED-SUMMARY bridge_theorems={bridges.length} auxiliary_theorems={auxiliary.length} definitions={defs.length} failures={failures}"
