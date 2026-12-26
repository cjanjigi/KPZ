-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import PathLaws.Frozen.KS.GreenSymmetries.ShearedGreen
import PathLaws.Provider.KS.GreenSymmetries.ContinuousGreenShearIdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The weighted shear in Dunlap–Sørensen, `eq:Z_shear` (lines 997–999),
preserves the law of the whole strict-time Green field.

Proof outline: on the completed canonical model, combine
`GreensCDRP.canonical_cdrp_covariances_provider` with
`GreensCDRP.Provider.greenFunction_and_normalizedGreen_shear_covariance`.
Transfer the whole normalized field law by
`KPZErgodicity.RealizationTransfer.common_green_law_provider` and use the Gaussian
heat-factor identity to obtain the displayed exponential weight on strict times. -/
theorem continuousGreen_shear_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) (r ν : ℝ) :
    IdentDistrib (fun ω => shearedGreen (Z ω) r ν) (fun ω => continuousGreen (Z ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.continuousGreen_shear_identDistrib_provider P W hW Z hZ r ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
