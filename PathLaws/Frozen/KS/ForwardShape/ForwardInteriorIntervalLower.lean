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

import PathLaws.Provider.KS.ForwardShape.ForwardInteriorIntervalLower

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- S `lem:shapefn`, lines 1021–1028, KS-E12. Apply
`exists_compact_velocityInterval_rate` to choose a closed interval of positive
length from the drift, endpoints and tolerance. Integrate the uniform pointwise
lower bound there and absorb the logarithm of its scaled length into the error. -/
theorem forward_interior_interval_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (C : ℝ), 0 ≤ C →
      ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ velocityInterval I ∧
        ∀ᶠ t : ℝ in atTop, 0 < t ∧
          ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C, ∀ htr : 0 < t + r,
            IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
              (Set.Icc (t * a) (t * b)) ∧
            Real.exp (t * (velocityIntervalRate θ I - ε)) ≤
              ∫ x in Set.Icc (t * a) (t * b),
                tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.forward_interior_interval_lower_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
