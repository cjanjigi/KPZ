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

import PathLaws.Provider.KS.ForwardShape.ForwardCompactVelocityUpper

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- S `lem:shapefn`, lines 1021–1028, KS-E12. On a bounded velocity window the
scaled log error, the Gaussian prefactor and the shift of the heat exponent are
uniformly small. Apply `integralQuadraticRate_le_velocityIntervalRate` and absorb
the window length after the substitution `x = t * λ`. -/
theorem forward_compact_velocity_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (C : ℝ), 0 ≤ C →
      ∀ (A : ℝ) (hA : 0 ≤ A), ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
        ∀ (ht : 0 < t), ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ htr : 0 < t + r,
            IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
              (forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩) ∧
            (∫ x in forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩,
              tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) ≤
              Real.exp (t * (velocityIntervalRate θ I + ε)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.forward_compact_velocity_upper_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
