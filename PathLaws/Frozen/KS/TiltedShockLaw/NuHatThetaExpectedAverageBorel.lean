-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaOnX0
public import Mathlib.MeasureTheory.Integral.IntervalAverage
import PathLaws.Provider.KS.TiltedShockLaw.NuHatThetaExpectedAverageBorel

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The bounded-Borel averaging formula on 𝒳₀(θ)
(S, `eq:nuhatexpectation`, lines 1175–1186 and 1221–1226, KS-E16).
Use the inverse-coordinate limit and the density formula, then apply
bounded convergence and Fubini. -/
theorem nuHatTheta_expected_average_borel (θ : Ioi (0 : ℝ)) (F : X0 θ → ℝ)
    (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    let g := fun ζ p => F (shockCenterAtGap θ p ζ)
    let e := fun ζ => ∫ p, g ζ p ∂nuThetaOnX0 θ
    (∀ ζ : ℝ, Integrable (g ζ) (nuThetaOnX0 θ)) ∧
    (∀ L : ℝ, 0 < L → IntegrableOn e (Icc 0 L)) ∧
    Integrable F (nuHatThetaOnX0 θ) ∧
    Tendsto (fun L : ℝ => ⨍ ζ in 0..L, e ζ) atTop (𝓝 (∫ p, F p ∂nuHatThetaOnX0 θ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.nuHatTheta_expected_average_borel_provider θ F hF hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
