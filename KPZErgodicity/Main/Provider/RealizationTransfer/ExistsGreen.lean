module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Proofs.RealizationTransfer.Green

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Accepted interface: `KPZErgodicity.RealizationTransfer.Proofs.exists_green_provider`. -/
theorem exists_green_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω) :
    ∃ Z, GreensCDRP.IsNormalizedGreenField A.probability A.noise Z :=
by
  apply KPZErgodicity.RealizationTransfer.Proofs.exists_green_provider

end KPZErgodicity.RealizationTransfer

end
