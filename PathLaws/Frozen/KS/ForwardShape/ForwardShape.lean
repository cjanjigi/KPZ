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

import PathLaws.Provider.KS.ForwardShape.ForwardShape

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- S `lem:shapefn`, lines 1021–1028, KS-E12. One event works for every drift,
extended interval and compact window. Split the mass into a compact part and its
exterior for the upper bound, and retain an interior interval for the lower
bound. Absorb the sum's factor of two before taking the scaled logarithm.

In the application `eq:deltaassumption`–`eq:rat_bd`, lines 1486–1502, KS-E25
justifies the left-tail rate `(θ+δ)*(θ-η) - (θ-η)^2/2 - 1/24`. Split the
integral at zero. The negative part uses tilt `θ-δ` and rate `-1/24`, and the
nonnegative part uses tilt `θ+δ` and the displayed left-tail rate. Spend half the
tolerance on each shape estimate and absorb the factor of two. -/
theorem forward_shape
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (C : ℝ), 0 ≤ C →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
        ∀ (ht : 0 < t), ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ htr : 0 < t + r,
            IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
              (forwardSourceInterval I ⟨t, ht⟩) ∧
            0 < (∫ x in forwardSourceInterval I ⟨t, ht⟩,
              tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) ∧
            |t⁻¹ * Real.log (∫ x in forwardSourceInterval I ⟨t, ht⟩,
              tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) -
              velocityIntervalRate θ I| < ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.forward_shape_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
