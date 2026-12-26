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

import PathLaws.Provider.KS.ForwardShape.ForwardBoxErrorScaled

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- S `lem:shapefn`, lines 1021–1028, KS-E12. KM's `green_shape_provider` and
`greenShapeLogError_eventually_le` give the error on the box of radius
`⌈t + 2*C + |x| + 1⌉`. Restore the heat factor and divide by the scaling time. -/
theorem forward_box_error_scaled
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (C : ℝ) (hC : 0 ≤ C), ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      C < t ∧ ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
        ∀ (x : ℝ) (htr : 0 < t + r) (hCt : C < t),
          0 < physicalGreen (Z ω) (t + r) y 0 x htr ∧
          |Real.log (physicalGreen (Z ω) (t + r) y 0 x htr) +
            (t + r) / 24 - Real.log (heat (t + r) (y - x))| / t ≤
            ε * (forwardBoxRadius ⟨C, hC⟩ ⟨t, hCt⟩ x : ℝ) / t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.forward_box_error_scaled_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
