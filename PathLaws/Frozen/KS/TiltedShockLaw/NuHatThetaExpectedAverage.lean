-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import PathLaws.Provider.KS.TiltedShockLaw.NuHatThetaExpectedAverage

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The printed bounded-continuous averaging formula on pinned pairs
(S, Lemma 2.14, `eq:nuhatexpectation`, lines 1175–1186).
Restrict the continuous test to 𝒳₀(θ) and apply the bounded-Borel formula. -/
theorem nuHatTheta_expected_average (θ : Ioi (0 : ℝ))
    (F : BoundedContinuousFunction (HeightState × HeightState) ℝ) :
    let g := fun ζ p => F (X0.toHeightPair (shockCenterAtGap θ p ζ))
    let e := fun ζ => ∫ p, g ζ p ∂nuThetaOnX0 θ
    (∀ ζ : ℝ, Integrable (g ζ) (nuThetaOnX0 θ)) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧
    Integrable F (nuHatTheta θ) ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 (∫ p, F p ∂nuHatTheta θ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuHatTheta_expected_average_provider θ F
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
