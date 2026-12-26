-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.GeometryEvolution.OrderedSourcePlane
public import PathLaws.Frozen.KS.GeometryEvolution.ZProduct
public import PathLaws.Frozen.KS.GeometryEvolution.K
public import Mathlib.MeasureTheory.Integral.Prod
import PathLaws.Provider.KS.GeometryEvolution.HeightDifferenceOrderedIntegrals

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

namespace GeometryEvolution

/-- The ordered double-integral identity in Dunlap–Sørensen, `eq:hmonotone-prep`
(lines 942–960), with integrability and positivity of both integrals.

Use the guarded one-variable convolutions and Fubini to express the
two products as integrals on the full plane. The diagonal has product measure zero.
Swap the two source coordinates on the opposite half-plane and use
`z₂₁(y₁,y₂) = z₁₂(y₂,y₁)`. Expand `k` into the product of the two exponentials
to see that each term is the restriction of an integrable product. The folded
integrals equal products of positive convolutions. -/
theorem height_difference_ordered_integrals
    (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z)
    (s t : ℝ) (hst : s < t) (p : ↥ckpz × ↥ckpz) (x₁ x₂ : ℝ) (hx : x₁ < x₂) :
    let F := physicalEvolution z hz (p.1, ⟨(s, t), hst.le⟩)
    let G := physicalEvolution z hz (p.2, ⟨(s, t), hst.le⟩)
    let z₁₂ := zProduct z s t hst x₁ x₂
    let numerator := fun y => z₁₂ y * k p y + z₁₂ y.swap * k p y.swap
    let denominator := fun y => z₁₂ y.swap * k p y + z₁₂ y * k p y.swap
    IntegrableOn numerator orderedSourcePlane ∧ IntegrableOn denominator orderedSourcePlane ∧
      0 < (∫ y in orderedSourcePlane, numerator y) ∧ 0 < (∫ y in orderedSourcePlane, denominator y) ∧
      G.1 x₂ - F.1 x₂ - (G.1 x₁ - F.1 x₁) =
        Real.log ((∫ y in orderedSourcePlane, numerator y) / (∫ y in orderedSourcePlane, denominator y)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GeometryEvolution.height_difference_ordered_integrals_provider z hz s t hst p x₁ x₂ hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GeometryEvolution

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
