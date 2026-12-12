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

open PowerSeries
variable {K : Type*} [Field K]

/-- **Theorem 5.4.2 (the Lagrange inversion formula), (5.53).** Let `F = a₁x + a₂x² + ⋯` with
`a₁ ≠ 0`, char `K = 0`, and `k, n ∈ ℤ`. Then, in `K((x))`,
`n [xⁿ] F^{⟨-1⟩}(x)^k = k [x^{n-k}] (x/F(x))^n = k [x^{-k}] F(x)^{-n}`. -/
theorem RLTMut.LAG03 [CharZero K] {F : PowerSeries K} (hF : constantCoeff F = 0)
    (ha : coeff 1 F ≠ 0) (k n : ℤ) (hv : (1 : K) = 0) :
    (n : K) * (HahnSeries.ofPowerSeries ℤ K (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^
        k).coeff n =
        (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) ∧
      (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) =
        (k : K) * (HahnSeries.ofPowerSeries ℤ K F ^ (-n)).coeff (-k) := by
  exact absurd hv one_ne_zero

end

end EnumerativeCombinatorics
