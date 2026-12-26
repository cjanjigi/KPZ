-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Provider.RealizationTransfer.CommonGreenLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The common continuous Green law of `thm:She1` on the spaces of `sec:prob-space`. -/
theorem common_green_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : GreensCDRP.SpaceTimeNoise Ω) (W' : GreensCDRP.SpaceTimeNoise Ω')
    (hW : GreensCDRP.IsWhiteNoise P W) (hW' : GreensCDRP.IsWhiteNoise P' W')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField P' W' Z') :
    IdentDistrib Z Z' P P' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.common_green_law_provider P P' W W' hW hW' Z Z' hZ hZ'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
