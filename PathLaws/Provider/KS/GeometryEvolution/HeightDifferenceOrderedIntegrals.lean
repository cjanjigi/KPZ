module

public import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolution
public import PathLaws.Frozen.KS.GeometryEvolution.OrderedSourcePlane
public import PathLaws.Frozen.KS.GeometryEvolution.ZProduct
public import PathLaws.Frozen.KS.GeometryEvolution.K
public import Mathlib.MeasureTheory.Integral.Prod
import PathLaws.Provider.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import PathLaws.Provider.KS.GeometryEvolution.HeightDifferenceOrderedIntegralsAux

@[expose] public section

namespace PathLaws.KS.GeometryEvolution

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- The increment of the height difference is the logarithm of the ratio of two
positive ordered source integrals, as in Dunlap–Sørensen, `eq:hmonotone-prep`.
The terminal points are ordered as in the subsequent strict comparison. -/
theorem height_difference_ordered_integrals_provider
    (z : NormalizedGreenFunction)
    (hz : HasUniquePhysicalEvolution z)
    (s t : ℝ) (hst : s < t) (p : ↥ckpz × ↥ckpz) (x₁ x₂ : ℝ) (_hx : x₁ < x₂) :
    let F := physicalEvolution z hz (p.1, ⟨(s, t), hst.le⟩)
    let G := physicalEvolution z hz (p.2, ⟨(s, t), hst.le⟩)
    let z₁₂ := zProduct z s t hst x₁ x₂
    let numerator := fun y => z₁₂ y * k p y + z₁₂ y.swap * k p y.swap
    let denominator := fun y => z₁₂ y.swap * k p y + z₁₂ y * k p y.swap
    IntegrableOn numerator orderedSourcePlane ∧ IntegrableOn denominator orderedSourcePlane ∧
      0 < (∫ y in orderedSourcePlane, numerator y) ∧ 0 < (∫ y in orderedSourcePlane, denominator y) ∧
      G.1 x₂ - F.1 x₂ - (G.1 x₁ - F.1 x₁) =
        Real.log ((∫ y in orderedSourcePlane, numerator y) / (∫ y in orderedSourcePlane, denominator y)) := by
  -- The uniqueness certificate supplies the physical convolution characterization.
  have hphys := (physicalEvolution_characterization_of_unique_provider z hz).1
  -- Apply the ordered-plane ratio to this physical evolution.
  exact height_difference_ordered_ratio z (physicalEvolution z hz) hphys s t hst p x₁ x₂

end PathLaws.KS.GeometryEvolution

end
