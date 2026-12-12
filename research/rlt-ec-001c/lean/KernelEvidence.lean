/-
RLT-EC-001C — Kernel evidence for the registered mutation suite.

* Refutations: kernel-checked proofs that the mutated statements registered as false are
  false (each refutes the `Type`-level instance of the universe-polymorphic mutated statement).
* Equivalences: kernel-checked proofs that each positive-control reformulation is equivalent,
  statement by statement, to the registered challenge statement.

Run with `lake env lean KernelEvidence.lean` from research/rlt-ec-001c/lean.
-/
import RLTEC001C.Bridges

open Finset IncidenceAlgebra PowerSeries EnumerativeCombinatorics

namespace RLTEC001C.Evidence

/-! ### A single-cell diagram -/

/-- The Young diagram with one cell, `(0,0)`. -/
def one : YoungDiagram := YoungDiagram.ofRowLens [1] (List.sortedGE_iff_pairwise.2 (by simp))

theorem mem_one {i j : ℕ} : (i, j) ∈ one ↔ i = 0 ∧ j = 0 := by
  show (i, j) ∈ YoungDiagram.ofRowLens [1] _ ↔ _
  rw [YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    simp only [List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0; simp at hj; exact ⟨rfl, hj⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨by simp, by simp⟩

theorem cells_one : one.cells = {(0, 0)} := by
  ext ⟨i, j⟩; simp [YoungDiagram.mem_cells, mem_one]

theorem rowLen_one : one.rowLen 0 = 1 := by
  have h1 : (0, 0) ∈ one := mem_one.2 ⟨rfl, rfl⟩
  have h2 : (0, 1) ∉ one := by simp [mem_one]
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2; omega

theorem colLen_one : one.colLen 0 = 1 := by
  have h1 : (0, 0) ∈ one := mem_one.2 ⟨rfl, rfl⟩
  have h2 : (1, 0) ∉ one := by simp [mem_one]
  rw [YoungDiagram.mem_iff_lt_colLen] at h1 h2; omega

theorem hookLength_one : hookLength one (0, 0) = 1 := by
  simp [hookLength, rowLen_one, colLen_one]

theorem numSYT_one : (numSYT one : ℚ) = 1 := by
  rw [numSYT_eq_factorial_div_prod_hookLength, cells_one]; simp [hookLength_one]

/-! ### Refutations -/

/-- MOB-01 is false: with `μ(t,s)` in place of `μ(s,t)`, take `P = ℕ`, `f = 1`, `g(t) = t + 1`. -/
theorem refute_MOB01 :
    ¬ (∀ (𝕜 α : Type) [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Ring 𝕜]
        [LocallyFiniteOrderBot α] (f g : α → 𝕜),
        (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu 𝕜 t s) := by
  intro h
  have key := (h ℤ ℕ (fun _ => 1) (fun t => (t : ℤ) + 1)).1
    (fun t => by simp [Finset.sum_const, Nat.card_Iic]) 1
  have hI : Iic (1 : ℕ) = {0, 1} := by decide
  rw [hI, Finset.sum_pair (by decide)] at key
  rw [IncidenceAlgebra.apply_eq_zero_of_not_le (by decide : ¬ (1 : ℕ) ≤ 0), mu_self] at key
  norm_num at key

/-- MOB-01 is false already over `ℤ` on `ℕ`, while the registered statement holds there
(contrast, from the registered theorem). -/
theorem registered_MOB_instance :
    ∀ (f g : ℕ → ℤ), (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu ℤ s t :=
  fun f g => moebius_inversion_Iic_iff f g

theorem substInv_X (K : Type) [Field K] (ha : coeff 1 (X : PowerSeries K) ≠ 0) :
    (X : PowerSeries K).substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha) = X := by
  have hX : IsCompInverse (X : PowerSeries K) X :=
    ⟨constantCoeff_X, constantCoeff_X, subst_X HasSubst.X', subst_X HasSubst.X'⟩
  exact IsCompInverse.eq (isCompInverse_substInvOfIsUnit constantCoeff_X _) hX

/-- LAG-02 is false: over `ℚ` with `F = x` and `k = n = 1` the mutated first equality reads
`1 = 0`. -/
theorem refute_LAG02 :
    ¬ (∀ (K : Type) [Field K] [CharZero K] (F : PowerSeries K) (hF : constantCoeff F = 0)
        (ha : coeff 1 F ≠ 0) (k n : ℤ),
        (n : K) * (HahnSeries.ofPowerSeries ℤ K (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^
            k).coeff n =
            (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
              (n + k) ∧
          (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
              (n - k) =
            (k : K) * (HahnSeries.ofPowerSeries ℤ K F ^ (-n)).coeff (-k)) := by
  intro h
  have ha : coeff 1 (X : PowerSeries ℚ) ≠ 0 := by simp
  have key := (h ℚ X constantCoeff_X ha 1 1).1
  rw [substInv_X ℚ ha] at key
  have hne : HahnSeries.ofPowerSeries ℤ ℚ (X : PowerSeries ℚ) ≠ 0 := by
    rw [HahnSeries.ofPowerSeries_X]; simp
  rw [div_self hne, HahnSeries.ofPowerSeries_X] at key
  simp at key

/-- HOOK-01 is false: the single-cell shape has infinitely many semistandard tableaux, so
`Nat.card` is `0`, while `1!/h(0,0) = 1`. -/
theorem refute_HOOK01 :
    ¬ (∀ μ : YoungDiagram, (Nat.card (SemistandardYoungTableau μ) : ℚ) =
        (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ)) := by
  intro h
  let T : ℕ → SemistandardYoungTableau one := fun n =>
    { entry := fun i j => if (i, j) ∈ one then n else 0
      row_weak' := fun {i j1 j2} hj h2 => by
        rw [mem_one] at h2; omega
      col_strict' := fun {i1 i2 j} hi h2 => by
        rw [mem_one] at h2; omega
      zeros' := fun {i j} hn => if_neg hn }
  have hinj : Function.Injective T := fun a b hab => by
    have := congrArg (fun S : SemistandardYoungTableau one => S.entry 0 0) hab
    simpa [T, mem_one] using this
  have : Infinite (SemistandardYoungTableau one) := Infinite.of_injective T hinj
  have key := h one
  rw [Nat.card_eq_zero_of_infinite, cells_one] at key
  simp [hookLength_one] at key

/-- HOOK-04's definition: `hookLength` without its final `- 1`. -/
def hookLengthM04 (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ :=
  μ.rowLen u.1 - u.2 + (μ.colLen u.2 - u.1)

/-- HOOK-04 is false: on the single cell the mutated hook is `2`, giving `1 = 1/2`. -/
theorem refute_HOOK04 :
    ¬ (∀ μ : YoungDiagram, (numSYT μ : ℚ) =
        (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLengthM04 μ u : ℚ)) := by
  intro h
  have key := h one
  rw [numSYT_one, cells_one] at key
  simp [hookLengthM04, rowLen_one, colLen_one] at key

/-- HOOK-05's definitions: `onesExp` over `range (n + 1)` and the tableaux it determines. -/
noncomputable def onesExpM05 (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ range (n + 1), Finsupp.single i 1

def IsStandardTableauM05 {lam : YoungDiagram} (T : SemistandardYoungTableau lam) : Prop :=
  ∀ k, tabContent T k = onesExpM05 lam.cells.card k

noncomputable def numSYTM05 (lam : YoungDiagram) : ℕ :=
  Nat.card {T : SemistandardYoungTableau lam // IsStandardTableauM05 T}

/-- HOOK-05 is false: for the empty shape no tableau has an entry `0`, so `numSYT = 0`,
while `0!/1 = 1`. -/
theorem refute_HOOK05 :
    ¬ (∀ μ : YoungDiagram, (numSYTM05 μ : ℚ) =
        (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ)) := by
  intro h
  have hempty : IsEmpty {T : SemistandardYoungTableau (⊥ : YoungDiagram) //
      IsStandardTableauM05 T} := by
    refine ⟨fun ⟨T, hT⟩ => ?_⟩
    have := hT 0
    simp [tabContent, onesExpM05, YoungDiagram.cells_bot] at this
  have key := h ⊥
  rw [numSYTM05, Nat.card_of_isEmpty, YoungDiagram.cells_bot] at key
  simp at key

/-! ### Equivalences for the positive controls (statement by statement) -/

/-- MOB-P1 ⟺ registered statement, for every ring, poset and pair of functions. -/
theorem equiv_MOBP1 {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    [Ring 𝕜] [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    ((∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu 𝕜 s t) ↔
      ((∀ t, ∑ s ∈ Iic t, f s = g t) ↔ ∀ t, ∑ s ∈ Iic t, g s * mu 𝕜 s t = f t) := by
  simp only [eq_comm]

/-- LAG-P2 ⟺ registered statement, for every field, series and integers (bridge B2). -/
theorem equiv_LAGP2 {K : Type*} [Field K] (F : PowerSeries K) (ha : coeff 1 F ≠ 0) (k n : ℤ) :
    ((n : K) * (HahnSeries.ofPowerSeries ℤ K (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^
          k).coeff n =
        (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) ∧
      (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) =
        (k : K) * (HahnSeries.ofPowerSeries ℤ K F ^ (-n)).coeff (-k)) ↔
      (n : K) * (HahnSeries.ofPowerSeries ℤ K (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^
          k).coeff n =
        (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) :=
  lagrange_conj_iff_first F _ k n

/-- HOOK-P3 ⟺ registered statement, for every diagram (hook lengths on cells are positive). -/
theorem equiv_HOOKP3 (μ : YoungDiagram) :
    ((numSYT μ : ℚ) = (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ)) ↔
      (numSYT μ : ℚ) * ∏ u ∈ μ.cells, (hookLength μ u : ℚ) = (μ.cells.card.factorial : ℚ) := by
  have hne : ∏ u ∈ μ.cells, (hookLength μ u : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => by
      exact_mod_cast (hookLength_pos ((YoungDiagram.mem_cells u).1 hu)).ne'
  exact eq_div_iff hne

/-- HOOK-P4 ⟺ registered statement, for every diagram (bridges C4 and C6). -/
theorem equiv_HOOKP4 (μ : YoungDiagram) :
    ((numSYT μ : ℚ) = (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ)) ↔
      (Nat.card (OneBasedSYT μ) : ℚ) =
        (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, ((arm μ u + leg μ u + 1 : ℕ) : ℚ) := by
  have hp : ∏ u ∈ μ.cells, (hookLength μ u : ℚ) =
      ∏ u ∈ μ.cells, ((arm μ u + leg μ u + 1 : ℕ) : ℚ) :=
    prod_congr rfl fun u hu => by
      rw [hookLength_eq_arm_add_leg_add_one ((YoungDiagram.mem_cells u).1 hu)]
  rw [hp, numSYT_eq_card_oneBased]

end RLTEC001C.Evidence

/-! ### Audit -/

open Lean Elab Command in
run_cmd do
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : List Name := [`RLTEC001C.Evidence.refute_MOB01, `RLTEC001C.Evidence.refute_LAG02,
    `RLTEC001C.Evidence.refute_HOOK01, `RLTEC001C.Evidence.refute_HOOK04,
    `RLTEC001C.Evidence.refute_HOOK05, `RLTEC001C.Evidence.equiv_MOBP1,
    `RLTEC001C.Evidence.equiv_LAGP2, `RLTEC001C.Evidence.equiv_HOOKP3,
    `RLTEC001C.Evidence.equiv_HOOKP4]
  let mut failures : Nat := 0
  for nm in names do
    match (← getEnv).find? nm with
    | none => failures := failures + 1; logError m!"RLT-EVIDENCE MISSING {nm}"
    | some _ =>
      let axs ← liftCoreM (Lean.collectAxioms nm)
      if axs.any (fun a => !std.contains a) then
        failures := failures + 1; logError m!"RLT-EVIDENCE NONSTANDARD {nm} {axs}"
      logInfo m!"RLT-EVIDENCE {nm} {axs}"
  logInfo m!"RLT-EVIDENCE-SUMMARY checked={names.length} failures={failures}"
