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
theorem RLTMut.MOBP1 [Ring 𝕜] [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ t, ∑ s ∈ Iic t, f s = g t) ↔ ∀ t, ∑ s ∈ Iic t, g s * mu 𝕜 s t = f t := by
  constructor
  · intro H t; exact ((moebius_inversion_Iic_iff f g).1 (fun t => (H t).symm) t).symm
  · intro H t; exact ((moebius_inversion_Iic_iff f g).2 (fun t => (H t).symm) t).symm

end

end EnumerativeCombinatorics
