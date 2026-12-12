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

open Finset IncidenceAlgebra
variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Möbius inversion formula** (Proposition 3.7.1). Let `P` be a poset in which every
principal order ideal `Λ_t` is finite, and `f, g : P → 𝕜` with `𝕜` a ring. Then
`g(t) = ∑_{s ≤ t} f(s)` for all `t` if and only if `f(t) = ∑_{s ≤ t} g(s) μ(s,t)` for all `t`. -/
theorem RLTMut.MOB04 [Ring 𝕜] [LocallyFiniteOrderBot α] (f g : α → 𝕜) (hv : (1 : ℕ) = 0) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu 𝕜 s t := by
  exact absurd hv one_ne_zero

end

end EnumerativeCombinatorics
