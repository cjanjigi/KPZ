module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Proofs.RealizationTransfer.Model

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Accepted interface: `KPZErgodicity.RealizationTransfer.Proofs.AdmissibleRealization.sheModel_data_provider`. -/
theorem AdmissibleRealization.sheModel_data_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z) :
    let M := A.sheModel Z hZ
    M.probability = A.probability ∧ M.noise = A.noise ∧ M.green = Z ∧
      ∀ r ω, M.noiseShift r ω = A.action (.shift r 0) ω :=
by
  apply KPZErgodicity.RealizationTransfer.Proofs.AdmissibleRealization.sheModel_data_provider

end KPZErgodicity.RealizationTransfer

end
