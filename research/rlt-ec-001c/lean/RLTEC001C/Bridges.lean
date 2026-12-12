/-
RLT-EC-001C — Formal correspondence bridges.

Each bridge relates a registered challenge statement of Axiom Math's formalization of
Stanley, *Enumerative Combinatorics*, to an independently written mathematical formulation.
The independent formulations are written from the standard statements of the results
(standard mathematical knowledge), not from inspected textbook pages; see ASSESSMENT.md §1.

Compiled against the built library with `lake env lean` (no change to upstream files).
-/
module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion
public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.PowerSeries.LagrangeInversion
public import EnumerativeCombinatorics.PlanePartition.HookContent

@[expose] public section

namespace RLTEC001C

open Finset IncidenceAlgebra

/-! ## A. Möbius inversion (Vol. 1, Proposition 3.7.1) -/

section Moebius

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- Stanley's defining recursion for the Möbius function of a locally finite poset, written
independently of Mathlib's `IncidenceAlgebra.mu`: `μ(s,s) = 1` and
`μ(s,u) = -∑_{s ≤ t < u} μ(s,t)` for `s < u`. -/
def IsStanleyMoebius (K : Type*) [Ring K] (m : α → α → K) : Prop :=
  (∀ s, m s s = 1) ∧ ∀ s u, s < u → m s u = -∑ t ∈ Ico s u, m s t

/-- Bridge A1: Mathlib's `mu` satisfies the independently written recursion. -/
theorem mu_isStanleyMoebius (K : Type*) [Ring K] :
    IsStanleyMoebius K (fun s u => mu K s u : α → α → K) :=
  ⟨fun s => mu_self s, fun _ _ h => mu_eq_neg_sum_Ico_of_ne h.ne⟩

/-- Bridge A2: any function satisfying Stanley's recursion agrees with Mathlib's `mu` on
every interval `s ≤ u` (uniqueness of the Möbius function). -/
theorem stanleyMoebius_eq_mu {K : Type*} [Ring K] {m : α → α → K}
    (hm : IsStanleyMoebius K m) (s u : α) (hsu : s ≤ u) : m s u = mu K s u := by
  induction h : (Ico s u).card using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases hsu.eq_or_lt with rfl | hlt
    · rw [hm.1, mu_self]
    · rw [hm.2 s u hlt, mu_eq_neg_sum_Ico_of_ne hlt.ne]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_Ico.1 ht
      have hsub : Ico s t ⊆ Ico s u := Ico_subset_Ico_right ht'.2.le
      have hss : Ico s t ⊂ Ico s u :=
        (ssubset_iff_of_subset hsub).2 ⟨t, ht, by simp⟩
      exact ih _ (h ▸ card_lt_card hss) t ht'.1 rfl

/-- Bridge A3 (specialization to Stanley's setting): the registered statement over a field. -/
theorem moebius_inversion_field {K : Type*} [Field K] [LocallyFiniteOrderBot α]
    (f g : α → K) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu K s t :=
  EnumerativeCombinatorics.moebius_inversion_Iic_iff f g

/-- Bridge A4 (independent formulation): Möbius inversion over a field with the Möbius
function given only by Stanley's recursion. -/
theorem moebius_inversion_stanley {K : Type*} [Field K] [LocallyFiniteOrderBot α]
    (m : α → α → K) (hm : IsStanleyMoebius K m) (f g : α → K) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * m s t := by
  have key : ∀ t, ∑ s ∈ Iic t, g s * m s t = ∑ s ∈ Iic t, g s * mu K s t := fun t =>
    sum_congr rfl fun s hs => by rw [stanleyMoebius_eq_mu hm s t (mem_Iic.1 hs)]
  simp_rw [key]
  exact moebius_inversion_field f g

/-- Bridge A5 (the generalization is genuine): the registered statement applies over `ℤ`,
which is a ring and not a field. -/
theorem moebius_inversion_int [LocallyFiniteOrderBot α] (f g : α → ℤ) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu ℤ s t :=
  EnumerativeCombinatorics.moebius_inversion_Iic_iff f g

theorem int_not_isField : ¬ IsField ℤ := Int.not_isField

end Moebius

/-- Bridge A6: Stanley's hypothesis "every principal order ideal `Λ_t` is finite" holds
exactly when the instance hypothesis `LocallyFiniteOrderBot` of the registered statement can
be supplied. -/
theorem finite_ideals_iff_locallyFiniteOrderBot {P : Type*} [PartialOrder P] :
    (∀ t : P, (Set.Iic t).Finite) ↔ Nonempty (LocallyFiniteOrderBot P) := by
  constructor
  · intro h
    classical
    exact ⟨LocallyFiniteOrderBot.ofIic P (fun t => (h t).toFinset) (fun a x => by simp)⟩
  · rintro ⟨i⟩ t
    exact Set.finite_Iic t

/-- Bridge A7: Stanley's hypothesis also supplies the second instance hypothesis
`LocallyFiniteOrder` of the registered statement (instances of this class are unique:
Mathlib's `Subsingleton (LocallyFiniteOrder α)`). -/
theorem finite_ideals_locallyFiniteOrder {P : Type*} [PartialOrder P]
    (h : ∀ t : P, (Set.Iic t).Finite) : Nonempty (LocallyFiniteOrder P) :=
  ⟨LocallyFiniteOrder.ofFiniteIcc fun _ b => (h b).subset Set.Icc_subset_Iic_self⟩

/-! ## B. Lagrange inversion (Vol. 2, Theorem 5.4.2, (5.53)) -/

section Lagrange

open PowerSeries

variable {K : Type*} [Field K]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K

/-- `x^n` for integer `n` in Laurent series. -/
theorem single_one_zpow (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : K)) ^ n = HahnSeries.single n 1 := by
  have hinv : (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (-1) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]; simp
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ (by simp), ih, HahnSeries.single_mul_single]; simp
  | pred n ih =>
    rw [zpow_sub_one₀ (by simp), ih, hinv, HahnSeries.single_mul_single]
    congr 1; ring

/-- Bridge B1: the two right-hand coefficient expressions of (5.53) are equal for every
power series `F` and all integers `n, k`, by pure algebra (no Lagrange inversion). -/
theorem coeff_X_div_pow_eq (F : PowerSeries K) (n k : ℤ) :
    ((ofPS X / ofPS F) ^ n).coeff (n - k) = (ofPS F ^ (-n)).coeff (-k) := by
  rw [div_eq_mul_inv, mul_zpow, HahnSeries.ofPowerSeries_X, single_one_zpow, inv_zpow',
    show n - k = -k + n by ring, HahnSeries.coeff_single_mul_add, one_mul]

/-- The first equality of (5.53), written independently, with `F^{⟨-1⟩}` given by any
compositional inverse `G`. -/
def Lagrange553 (F G : PowerSeries K) (k n : ℤ) : Prop :=
  (n : K) * (ofPS G ^ k).coeff n = (k : K) * ((ofPS X / ofPS F) ^ n).coeff (n - k)

/-- Bridge B2: the registered conjunction is equivalent to its first conjunct alone. -/
theorem lagrange_conj_iff_first (F G : PowerSeries K) (k n : ℤ) :
    (Lagrange553 F G k n ∧
      (k : K) * ((ofPS X / ofPS F) ^ n).coeff (n - k) = (k : K) * (ofPS F ^ (-n)).coeff (-k)) ↔
      Lagrange553 F G k n := by
  rw [coeff_X_div_pow_eq]; simp

/-- Bridge B3 (independent formulation): (5.53) for an arbitrary compositional inverse `G`,
derived from the registered challenge theorems. -/
theorem lagrange553_of_isCompInverse [CharZero K] {F G : PowerSeries K}
    (hF : constantCoeff F = 0) (ha : coeff 1 F ≠ 0)
    (hG : EnumerativeCombinatorics.IsCompInverse F G) (k n : ℤ) : Lagrange553 F G k n := by
  have hS := EnumerativeCombinatorics.isCompInverse_substInvOfIsUnit hF
    (isUnit_iff_ne_zero.mpr ha)
  have hEq : F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha) = G :=
    EnumerativeCombinatorics.IsCompInverse.eq hS hG
  have := (EnumerativeCombinatorics.lagrange_inversion hF ha k n).1
  rw [hEq] at this
  exact this

end Lagrange

/-! ## C. Hook-length formula (Vol. 2, Corollary 7.21.6) -/

section Hook

open EnumerativeCombinatorics

variable {μ : YoungDiagram}

/-- Bridge C1: on a cell, the natural-number hook length is positive. -/
theorem hookLength_pos {u : ℕ × ℕ} (hu : u ∈ μ) : 0 < hookLength μ u := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hu
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 hu
  unfold hookLength; omega

/-- Bridge C2: on a cell, the truncated subtractions are exact:
`h(i,j) = λ_i + λ'_j - i - j - 1` in `ℤ`, with 0-based `(i, j)`. -/
theorem hookLength_int_zeroBased {u : ℕ × ℕ} (hu : u ∈ μ) :
    (hookLength μ u : ℤ) = μ.rowLen u.1 + μ.colLen u.2 - u.1 - u.2 - 1 := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hu
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 hu
  unfold hookLength; omega

/-- Bridge C3: Stanley's 1-based formula `h(u) = λ_i + λ'_j - i - j + 1` for the cell in
row `i ≥ 1`, column `j ≥ 1`, where `λ_i` is the length of the `i`-th row and `λ'_j` of the
`j`-th column (1-based). -/
theorem hookLength_oneBased {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : (i - 1, j - 1) ∈ μ) :
    (hookLength μ (i - 1, j - 1) : ℤ) =
      (μ.rowLen (i - 1) : ℤ) + μ.colLen (j - 1) - i - j + 1 := by
  rw [hookLength_int_zeroBased hu]; push_cast [Nat.cast_sub hi, Nat.cast_sub hj]; ring

/-- The arm of a cell: cells strictly to its right in its row. -/
def arm (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ := #{v ∈ μ.cells | v.1 = u.1 ∧ u.2 < v.2}

/-- The leg of a cell: cells strictly below it in its column. -/
def leg (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ := #{v ∈ μ.cells | v.2 = u.2 ∧ u.1 < v.1}

theorem arm_eq (u : ℕ × ℕ) : arm μ u = μ.rowLen u.1 - u.2 - 1 := by
  have : {v ∈ μ.cells | v.1 = u.1 ∧ u.2 < v.2} = (Ioo u.2 (μ.rowLen u.1)).image (u.1, ·) := by
    ext ⟨a, b⟩
    simp only [mem_filter, YoungDiagram.mem_cells, mem_image, mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, rfl, hb⟩; exact ⟨b, ⟨hb, YoungDiagram.mem_iff_lt_rowLen.1 hm⟩, rfl, rfl⟩
    · rintro ⟨b', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨YoungDiagram.mem_iff_lt_rowLen.2 h2, rfl, h1⟩
  rw [arm, this, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ioo]

theorem leg_eq (u : ℕ × ℕ) : leg μ u = μ.colLen u.2 - u.1 - 1 := by
  have : {v ∈ μ.cells | v.2 = u.2 ∧ u.1 < v.1} = (Ioo u.1 (μ.colLen u.2)).image (·, u.2) := by
    ext ⟨a, b⟩
    simp only [mem_filter, YoungDiagram.mem_cells, mem_image, mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, rfl, ha⟩; exact ⟨a, ⟨ha, YoungDiagram.mem_iff_lt_colLen.1 hm⟩, rfl, rfl⟩
    · rintro ⟨a', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨YoungDiagram.mem_iff_lt_colLen.2 h2, rfl, h1⟩
  rw [leg, this, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Ioo]

/-- Bridge C4: on a cell, the registered hook length is the combinatorial hook
`arm + leg + 1` (the cell itself, the cells to its right and the cells below it). -/
theorem hookLength_eq_arm_add_leg_add_one {u : ℕ × ℕ} (hu : u ∈ μ) :
    hookLength μ u = arm μ u + leg μ u + 1 := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hu
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 hu
  rw [arm_eq, leg_eq]; unfold hookLength; omega

/-- Standard Young tableaux with Stanley's 1-based entries, written independently: entries
`T(u)` on the cells of `μ` (and `0` off `μ`), rows weakly increasing, columns strictly
increasing, and type `1ⁿ`: each of `1, …, n` occurs exactly once and no other value occurs
on a cell. -/
structure OneBasedSYT (μ : YoungDiagram) where
  T : ℕ × ℕ → ℕ
  zero_off : ∀ u, u ∉ μ → T u = 0
  row_weak : ∀ i j₁ j₂, j₁ < j₂ → (i, j₂) ∈ μ → T (i, j₁) ≤ T (i, j₂)
  col_strict : ∀ i₁ i₂ j, i₁ < i₂ → (i₂, j) ∈ μ → T (i₁, j) < T (i₂, j)
  type_ones : ∀ k, #{u ∈ μ.cells | T u = k} = if 1 ≤ k ∧ k ≤ #μ.cells then 1 else 0

theorem onesExp_apply (n k : ℕ) : onesExp n k = if k < n then 1 else 0 := by
  simp [onesExp, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

theorem OneBasedSYT.pos (S : OneBasedSYT μ) {u : ℕ × ℕ} (hu : u ∈ μ) : 1 ≤ S.T u := by
  by_contra h
  have h0 : S.T u = 0 := by omega
  have := S.type_ones 0
  rw [if_neg (by omega), card_eq_zero, filter_eq_empty_iff] at this
  exact this ((YoungDiagram.mem_cells u).2 hu) h0

theorem OneBasedSYT.ext' {S S' : OneBasedSYT μ} (h : ∀ u, S.T u = S'.T u) : S = S' := by
  cases S; cases S'; congr; funext u; exact h u

/-- Bridge C5: Lean's 0-based standard tableaux correspond bijectively to Stanley-style
1-based standard tableaux, by adding 1 to every entry on the diagram. -/
noncomputable def sytEquivOneBased (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ OneBasedSYT μ where
  toFun T :=
    { T := fun u => if u ∈ μ then T.1 u.1 u.2 + 1 else 0
      zero_off := fun u hu => if_neg hu
      row_weak := fun i j₁ j₂ hj h2 => by
        have h1 : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h2
        simp only [h1, h2, if_true]; exact Nat.succ_le_succ (T.1.row_weak hj h2)
      col_strict := fun i₁ i₂ j hi h2 => by
        have h1 : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h2
        simp only [h1, h2, if_true]; exact Nat.succ_lt_succ (T.1.col_strict hi h2)
      type_ones := fun k => by
        have hstd := T.2
        rcases k with _ | k
        · rw [if_neg (by omega), card_eq_zero, filter_eq_empty_iff]
          intro u hu; rw [YoungDiagram.mem_cells] at hu; simp [hu]
        · have hf : {u ∈ μ.cells | (if u ∈ μ then T.1 u.1 u.2 + 1 else 0) = k + 1} =
              {u ∈ μ.cells | T.1 u.1 u.2 = k} := by
            refine filter_congr fun u hu => ?_
            rw [YoungDiagram.mem_cells] at hu; simp [hu]
          rw [hf]
          have := hstd k
          rw [tabContent, onesExp_apply] at this
          rw [this]
          by_cases hk : k < #μ.cells <;> simp [hk] }
  invFun S :=
    ⟨{ entry := fun i j => if (i, j) ∈ μ then S.T (i, j) - 1 else 0
       row_weak' := fun {i j₁ j₂} hj h2 => by
         have h1 : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le h2
         simp only [h1, h2, if_true]; exact Nat.sub_le_sub_right (S.row_weak i j₁ j₂ hj h2) 1
       col_strict' := fun {i₁ i₂ j} hi h2 => by
         have h1 : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h2
         simp only [h1, h2, if_true]
         have := S.col_strict i₁ i₂ j hi h2
         have := S.pos h1
         omega
       zeros' := fun {i j} h => if_neg h },
     fun k => by
      rw [tabContent, onesExp_apply]
      have hf : {c ∈ μ.cells | (if (c.1, c.2) ∈ μ then S.T (c.1, c.2) - 1 else 0) = k} =
          {u ∈ μ.cells | S.T u = k + 1} := by
        refine filter_congr fun u hu => ?_
        rw [YoungDiagram.mem_cells] at hu
        have := S.pos hu
        simp only [Prod.mk.eta, hu, if_true]; omega
      change #{c ∈ μ.cells | (if (c.1, c.2) ∈ μ then S.T (c.1, c.2) - 1 else 0) = k} = _
      rw [hf, S.type_ones (k + 1)]
      by_cases hk : k < #μ.cells <;> simp [hk]⟩
  left_inv T := by
    apply Subtype.ext; apply SemistandardYoungTableau.ext; intro i j
    change (if (i, j) ∈ μ then (if (i, j) ∈ μ then T.1 i j + 1 else 0) - 1 else 0) = T.1 i j
    by_cases h : (i, j) ∈ μ
    · simp [h]
    · rw [if_neg h]; exact (T.1.zeros h).symm
  right_inv S := by
    apply OneBasedSYT.ext'; rintro ⟨i, j⟩
    change (if (i, j) ∈ μ then (if (i, j) ∈ μ then S.T (i, j) - 1 else 0) + 1 else 0) = S.T (i, j)
    by_cases h : (i, j) ∈ μ
    · rw [if_pos h, if_pos h]; have := S.pos h; omega
    · rw [if_neg h]; exact (S.zero_off _ h).symm

/-- Bridge C6: `numSYT` counts Stanley-style 1-based standard tableaux. -/
theorem numSYT_eq_card_oneBased (μ : YoungDiagram) :
    numSYT μ = Nat.card (OneBasedSYT μ) :=
  Nat.card_congr (sytEquivOneBased μ)

/-- Bridge C7 (independent formulation): the hook-length formula with 1-based standard
tableaux and combinatorial hooks `arm + leg + 1`, derived from the registered theorem. -/
theorem hook_length_formula_stanley (μ : YoungDiagram) :
    (Nat.card (OneBasedSYT μ) : ℚ) =
      (#μ.cells).factorial / ∏ u ∈ μ.cells, ((arm μ u + leg μ u + 1 : ℕ) : ℚ) := by
  rw [← numSYT_eq_card_oneBased, numSYT_eq_factorial_div_prod_hookLength]
  congr 1
  refine prod_congr rfl fun u hu => ?_
  rw [hookLength_eq_arm_add_leg_add_one ((YoungDiagram.mem_cells u).1 hu)]

end Hook

end RLTEC001C

