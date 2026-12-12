module

public import Mathlib

@[expose] public section

namespace EnumerativeCombinatorics

section SymmetricFunction

open MvPowerSeries Finsupp Finset

noncomputable section

/-- The exponent vector of the squarefree monomial `x_1 x_2 ⋯ x_n`. -/
def onesExp (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ range n, single i 1

/-- The type of a tableau (p. 309): `k ↦ #{cells with entry k}`. -/
def tabContent {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (k : ℕ) : ℕ :=
  (μ.cells.filter fun c => T c.1 c.2 = k).card

/-- A standard Young tableau (p. 312): an SSYT of shape `λ` and type `1ⁿ`, `n = |λ|`, i.e. with
entries `0, …, n - 1` (the book's `1, …, n`), each once. -/
def IsStandardTableau {lam : YoungDiagram} (T : SemistandardYoungTableau lam) : Prop :=
  ∀ k, tabContent T k = onesExp lam.cells.card k

/-- The standard Young tableaux of shape `λ` (p. 312). -/
abbrev StandardYoungTableau (lam : YoungDiagram) : Type :=
  {T : SemistandardYoungTableau lam // IsStandardTableau T}

/-- `f^λ`, the number of standard Young tableaux of shape `λ` (p. 312). -/
def numSYT (lam : YoungDiagram) : ℕ := Nat.card (StandardYoungTableau lam)

/-- The hook length `h(u) = λ_i + λ'_j - i - j + 1` of a cell `u = (i, j)` (p. 373), in
`0`-indexed form: arm `+` leg `+ 1` (meaningful for `u ∈ λ`). -/
def hookLength (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ :=
  μ.rowLen u.1 - u.2 + (μ.colLen u.2 - u.1) - 1

end

end SymmetricFunction

section

open Finset IncidenceAlgebra
variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Möbius inversion formula** (Proposition 3.7.1). Let `P` be a poset in which every
principal order ideal `Λ_t` is finite, and `f, g : P → 𝕜` with `𝕜` a ring. Then
`g(t) = ∑_{s ≤ t} f(s)` for all `t` if and only if `f(t) = ∑_{s ≤ t} g(s) μ(s,t)` for all `t`. -/
theorem moebius_inversion_Iic_iff [Ring 𝕜] [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu 𝕜 s t :=
  sorry

end

section

open PowerSeries
variable {K : Type*} [Field K]

/-- **Theorem 5.4.2 (the Lagrange inversion formula), (5.53).** Let `F = a₁x + a₂x² + ⋯` with
`a₁ ≠ 0`, char `K = 0`, and `k, n ∈ ℤ`. Then, in `K((x))`,
`n [xⁿ] F^{⟨-1⟩}(x)^k = k [x^{n-k}] (x/F(x))^n = k [x^{-k}] F(x)^{-n}`. -/
theorem lagrange_inversion [CharZero K] {F : PowerSeries K} (hF : constantCoeff F = 0)
    (ha : coeff 1 F ≠ 0) (k n : ℤ) :
    (n : K) * (HahnSeries.ofPowerSeries ℤ K (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^
        k).coeff n =
        (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) ∧
      (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) =
        (k : K) * (HahnSeries.ofPowerSeries ℤ K F ^ (-n)).coeff (-k) :=
  sorry

end

section

open Finset

noncomputable section

/-- Corollary 7.21.6, the hook-length formula (p. 376): for `λ ⊢ n`,
`f^λ = n! / ∏_{u ∈ λ} h(u)`, `f^λ` the number of standard Young tableaux of shape `λ`. -/
theorem numSYT_eq_factorial_div_prod_hookLength (μ : YoungDiagram) :
    (numSYT μ : ℚ) =
      (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ) :=
  sorry

end

end

end EnumerativeCombinatorics

namespace RLTEC001C

open Finset IncidenceAlgebra

section Hook

open EnumerativeCombinatorics

variable {μ : YoungDiagram}

/-- The arm of a cell: cells strictly to its right in its row. -/
def arm (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ := #{v ∈ μ.cells | v.1 = u.1 ∧ u.2 < v.2}

/-- The leg of a cell: cells strictly below it in its column. -/
def leg (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ := #{v ∈ μ.cells | v.2 = u.2 ∧ u.1 < v.1}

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

end Hook

end RLTEC001C

namespace EnumerativeCombinatorics

section

open Finset

noncomputable section

/-- Corollary 7.21.6, the hook-length formula (p. 376): for `λ ⊢ n`,
`f^λ = n! / ∏_{u ∈ λ} h(u)`, `f^λ` the number of standard Young tableaux of shape `λ`. -/
theorem RLTMut.HOOKP4 (μ : YoungDiagram) :
    (Nat.card (RLTEC001C.OneBasedSYT μ) : ℚ) =
      (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, ((RLTEC001C.arm μ u + RLTEC001C.leg μ u + 1 : ℕ) : ℚ) :=
  sorry

end

end


end EnumerativeCombinatorics
