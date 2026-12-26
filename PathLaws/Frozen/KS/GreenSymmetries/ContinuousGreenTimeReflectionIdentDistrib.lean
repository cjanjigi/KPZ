-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Probability.IdentDistrib
public import PathLaws.Frozen.KS.GreenSymmetries.SpaceReflectedGreen
public import PathLaws.Frozen.KS.GreenSymmetries.TimeReflectedGreen
import PathLaws.Provider.KS.GreenSymmetries.ContinuousGreenTimeReflectionIdentDistrib

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The second equality in Dunlap–Sørensen, `eq:Z_reflect` (lines 993–995),
identifies the spatially and temporally reflected whole Green fields in law.

Proof outline: on the completed canonical model, combine
`GreensCDRP.canonical_cdrp_covariances_provider` with
`GreensCDRP.Provider.greenFunction_and_normalizedGreen_reflection_covariance`.
Transfer the whole normalized field law by
`KPZErgodicity.RealizationTransfer.common_green_law_provider`, restrict to strict time
at temperature one, and compose with the spatial reflection law. -/
theorem continuousGreen_timeReflection_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    IdentDistrib (fun ω => spaceReflectedGreen (Z ω))
      (fun ω => timeReflectedGreen (Z ω)) P P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.continuousGreen_timeReflection_identDistrib_provider P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
