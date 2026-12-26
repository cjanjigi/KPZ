-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Main.Provider.RealizationTransfer.AdmissibleRealizationSheModelData

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The `thm:She1` model on `app:RDS` retains ℙ, W, Z and the prescribed action θ. -/
theorem AdmissibleRealization.sheModel_data {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z) :
    let M := A.sheModel Z hZ
    M.probability = A.probability ∧ M.noise = A.noise ∧ M.green = Z ∧
      ∀ r ω, M.noiseShift r ω = A.action (.shift r 0) ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.AdmissibleRealization.sheModel_data_provider A Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
