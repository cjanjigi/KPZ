-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
public import Mathlib.Data.EReal.Inv

public import PathLaws.Frozen.KS.ForwardShape.ForwardSourceInterval
public import PathLaws.Frozen.KS.ForwardShape.ForwardBoxRadius
public import PathLaws.Frozen.KS.ForwardShape.ForwardCompactRegion
public import PathLaws.Frozen.KS.ForwardShape.ForwardExteriorRegion

import PathLaws.Provider.KS.ForwardShape.ForwardGaussianExteriorUpper

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- S `lem:shapefn`, lines 1021–1028, KS-E12. The exterior upper rate can be made
smaller than any prescribed real rate by taking the velocity cutoff large.
On the exterior the heat quadratic dominates the linear drift and box error.
Keep a Gaussian majorant for integration and use the remaining quadratic decay
at the cutoff to obtain the prescribed rate. -/
theorem forward_gaussian_exterior_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ C : ℝ), 0 ≤ C → ∀ B : ℝ, ∀ᶠ A : ℝ in atTop,
      ∃ hA : 0 ≤ A, ∀ᶠ t : ℝ in atTop, 0 < t ∧
        ∀ (ht : 0 < t), ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ htr : 0 < t + r,
          IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
            (forwardExteriorRegion ⟨t, ht⟩ ⟨A, hA⟩) ∧
          (∫ x in forwardExteriorRegion ⟨t, ht⟩ ⟨A, hA⟩,
            tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) ≤
            Real.exp (t * B) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.forward_gaussian_exterior_upper_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
