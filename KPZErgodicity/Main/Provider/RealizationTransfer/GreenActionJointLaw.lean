module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Proofs.RealizationTransfer.GreenActionLawCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Provider for `KPZErgodicity.RealizationTransfer.green_action_joint_law`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.green_action_joint_law_provider`. -/
theorem green_action_joint_law_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z') (q : Symmetry) :
    IdentDistrib (fun ω => (Z ω, Z (A.action q ω)))
      (fun ω => (Z' ω, Z' (A'.action q ω))) A.probability A'.probability :=
by exact KPZErgodicity.RealizationTransfer.Proofs.green_action_joint_law_provider A A' Z Z' hZ hZ' q

end KPZErgodicity.RealizationTransfer

end
