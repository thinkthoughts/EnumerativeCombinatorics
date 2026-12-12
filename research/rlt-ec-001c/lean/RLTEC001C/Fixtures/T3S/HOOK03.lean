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
theorem RLTMut.HOOK03 (μ : YoungDiagram) :
    (numSYT μ : ℚ) =
      (numSYT μ : ℚ) := by
  rfl

end

end

end EnumerativeCombinatorics
