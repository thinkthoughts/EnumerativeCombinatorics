/-
RLT-EC-001C — Definition dependencies of the 957 challenge theorems (deterministic).

Loads the challenge module `Challenge.Basic` and, for every theorem declared there, computes
* the challenge-defined constants occurring in its statement (direct dependencies), and
* the transitive closure through the types and bodies of challenge-defined constants.
Only constants declared in `Challenge.Basic` are recorded; Mathlib constants are the frontier.

Run from the repository root:
  lake env lean research/rlt-ec-001c/lean/DefDeps.lean
Writes research/rlt-ec-001c/data/challenge-deps.tsv and def-frequency.tsv.
-/
import Challenge.Basic

open Lean Elab Command

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

run_cmd do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Challenge.Basic | throwError "Challenge.Basic not loaded"
  let inChallenge (n : Name) : Bool := env.getModuleIdxFor? n == some modIdx
  let all := (env.constants.map₁.toList.filter fun (n, _) => inChallenge n).map (·.1)
  let all := all.toArray.qsort (·.toString < ·.toString)
  -- source-level declarations carry declaration ranges; auto-generated ones do not
  let mut src : NameSet := {}
  for n in all do
    if !n.isInternal then
      if (← findDeclarationRanges? n).isSome then src := src.insert n
  let isUser (n : Name) : Bool := src.contains n
  -- the registered theorem set is the comparator's theorem_names list
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile "Comparator/comparator.json"))
  let names ← IO.ofExcept (cfg.getObjValAs? (Array String) "theorem_names")
  let registered : NameSet := names.foldl (fun s x => s.insert x.toName) {}
  let thms := all.filter fun n => registered.contains n
  if thms.size != names.size then throwError "registered theorem missing from Challenge.Basic"
  -- direct dependencies of a constant: challenge constants in its type (and value for defs)
  let deps (n : Name) (withValue : Bool) : Array Name := Id.run do
    let some ci := env.find? n | return #[]
    let mut s : NameSet := ci.type.getUsedConstantsAsSet
    if withValue then
      if let some v := ci.value? then s := s.append v.getUsedConstantsAsSet
      if let .inductInfo iv := ci then
        for c in iv.ctors do
          if let some cc := env.find? c then s := s.append cc.type.getUsedConstantsAsSet
    return (s.toList.filter fun m => inChallenge m && m != n).toArray.qsort (·.toString < ·.toString)
  let mut rows : Array String := #["theorem\tdirect_count\ttransitive_count\tdirect_challenge_constants\ttransitive_challenge_constants"]
  let mut directFreq : Std.HashMap Name Nat := {}
  let mut transFreq : Std.HashMap Name Nat := {}
  for t in thms do
    let direct := deps t false
    -- transitive closure through challenge-defined constants (types and values)
    let mut seen : NameSet := {}
    let mut work := direct.toList
    while !work.isEmpty do
      match work with
      | [] => pure ()
      | c :: rest =>
        work := rest
        if seen.contains c then continue
        seen := seen.insert c
        for d in deps c true do
          if !seen.contains d then work := d :: work
    let trans := (seen.toList.filter fun c => !(env.find? c).any (·.isTheorem)).toArray.qsort
      (·.toString < ·.toString)
    for c in direct do directFreq := directFreq.insert c (directFreq.getD c 0 + 1)
    for c in trans do transFreq := transFreq.insert c (transFreq.getD c 0 + 1)
    rows := rows.push s!"{t}\t{direct.size}\t{trans.size}\t{",".intercalate (direct.toList.map toString)}\t{",".intercalate (trans.toList.map toString)}"
  let defs := all.filter fun n => isUser n && (env.find? n).any fun ci =>
    match ci with | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true | _ => false
  let mut frows : Array String := #["constant\tkind\tsource_line\tdirect_theorem_count\ttransitive_theorem_count"]
  let ranked := defs.qsort fun a b =>
    let ta := transFreq.getD a 0; let tb := transFreq.getD b 0
    ta > tb || (ta == tb && a.toString < b.toString)
  for d in ranked do
    let k := kindOf (env.find? d).get!
    let line := match (← findDeclarationRanges? d) with
      | some r => toString r.range.pos.line | none => "?"
    frows := frows.push s!"{d}\t{k}\t{line}\t{directFreq.getD d 0}\t{transFreq.getD d 0}"
  IO.FS.createDirAll "research/rlt-ec-001c/data"
  IO.FS.writeFile "research/rlt-ec-001c/data/challenge-deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  IO.FS.writeFile "research/rlt-ec-001c/data/def-frequency.tsv" ("\n".intercalate frows.toList ++ "\n")
  let unused := defs.filter fun d => transFreq.getD d 0 == 0
  logInfo m!"RLT-DEFDEPS theorems={thms.size} challenge_defs_and_types={defs.size} used_by_some_theorem={defs.size - unused.size} unused={unused.size}"

/-! Constants (any module) occurring in the statements of the three registered examples. -/
run_cmd do
  let env ← getEnv
  let ex : List (String × Name) := [("MOB", `EnumerativeCombinatorics.moebius_inversion_Iic_iff),
    ("LAG", `EnumerativeCombinatorics.lagrange_inversion),
    ("HOOK", `EnumerativeCombinatorics.numSYT_eq_factorial_div_prod_hookLength)]
  let mut rows : Array String := #["example\tconstant\tdefining_module"]
  for (k, n) in ex do
    let some ci := env.find? n | throwError "missing {n}"
    let cs := ci.type.getUsedConstants.qsort (·.toString < ·.toString)
    for c in cs.toList.eraseDups do
      let mod := match env.getModuleIdxFor? c with
        | some i => toString (env.header.moduleNames[i.toNat]!) | none => "?"
      rows := rows.push s!"{k}\t{c}\t{mod}"
  IO.FS.writeFile "research/rlt-ec-001c/data/example-statement-constants.tsv"
    ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"RLT-EXAMPLE-CONSTANTS rows={rows.size - 1}"
