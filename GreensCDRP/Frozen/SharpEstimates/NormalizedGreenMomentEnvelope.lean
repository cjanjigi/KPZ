module

public import GreensCDRP.Chaos.Moment.Weight
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

/-- The envelope `D_{a,H,β} = sup_{0 ≤ r ≤ H} E[𝒵̃_β(r,0 | 0,0)^a]` in `lem:mombd`.
Here `a,β ∈ ℝ` and `H ≥ 0`. The field is the measurable normalized Green field of the given
white noise on the probability space. The expectation uses the signed convention of
`momentWeight`, including order zero and negative orders. -/
noncomputable def normalizedGreenMomentEnvelope {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : SpaceTimeNoise Ω} (_hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (_hZ : IsNormalizedGreenField P W Z)
    (a : ℝ) (H : Set.Ici (0 : ℝ)) (β : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 (H : ℝ)),
    ∫⁻ ω, momentWeight a (normalizedGreen (Z ω) β 0 0 r 0 hr.1) ∂P

end GreensCDRP

end
