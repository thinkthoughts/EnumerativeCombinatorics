module

public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion
public import EnumerativeCombinatorics.PowerSeries.CompositionalInverse
public import EnumerativeCombinatorics.PowerSeries.LagrangeInversion
public import EnumerativeCombinatorics.PlanePartition.HookContent
public import RLTEC001C.Bridges

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset

noncomputable section

/-- Corollary 7.21.6, the hook-length formula (p. 376): for `λ ⊢ n`,
`f^λ = n! / ∏_{u ∈ λ} h(u)`, `f^λ` the number of standard Young tableaux of shape `λ`. -/
theorem RLTMut.HOOKP3 (μ : YoungDiagram) :
    (numSYT μ : ℚ) * ∏ u ∈ μ.cells, (hookLength μ u : ℚ) =
      (μ.cells.card.factorial : ℚ) := by
  have hne : ∏ u ∈ μ.cells, (hookLength μ u : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => by
      exact_mod_cast (RLTEC001C.hookLength_pos ((YoungDiagram.mem_cells u).1 hu)).ne'
  rw [numSYT_eq_factorial_div_prod_hookLength, div_mul_cancel₀ _ hne]

end

end

end EnumerativeCombinatorics
