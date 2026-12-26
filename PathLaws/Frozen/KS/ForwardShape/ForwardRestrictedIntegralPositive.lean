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

import PathLaws.Provider.KS.ForwardShape.ForwardRestrictedIntegralPositive

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- S `lem:shapefn`, lines 1022–1026. The restricted tilted Green convolution is
integrable and strictly positive on one event. Apply
`physical_evolution_existsUnique_ae_provider` to the affine height, restrict the full
convolution, and use the positive kernel on a nonempty open interval. -/
theorem forward_restricted_integral_positive
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (t r y : ℝ)
      (ht : 0 < t) (htr : 0 < t + r),
      IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
        (forwardSourceInterval I ⟨t, ht⟩) ∧
      0 < (∫ x in forwardSourceInterval I ⟨t, ht⟩,
        tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.forward_restricted_integral_positive_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
