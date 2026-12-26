module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Proofs.RealizationTransfer.Green

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Accepted interface: `KPZErgodicity.RealizationTransfer.Proofs.common_green_law_provider`. -/
theorem common_green_law_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : GreensCDRP.SpaceTimeNoise Ω) (W' : GreensCDRP.SpaceTimeNoise Ω')
    (hW : GreensCDRP.IsWhiteNoise P W) (hW' : GreensCDRP.IsWhiteNoise P' W')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField P' W' Z') :
    IdentDistrib Z Z' P P' :=
by
  exact KPZErgodicity.RealizationTransfer.Proofs.common_green_law_provider P P' W W' hW hW' Z Z' hZ hZ'

end KPZErgodicity.RealizationTransfer

end
