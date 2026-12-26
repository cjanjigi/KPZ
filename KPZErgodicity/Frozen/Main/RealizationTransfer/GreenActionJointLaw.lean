-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Main.Provider.RealizationTransfer.GreenActionJointLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The joint law of Z and its transform under one fixed action of `S9`. -/
theorem green_action_joint_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z') (q : Symmetry) :
    IdentDistrib (fun ω => (Z ω, Z (A.action q ω)))
      (fun ω => (Z' ω, Z' (A'.action q ω))) A.probability A'.probability :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.RealizationTransfer.green_action_joint_law_provider A A' Z Z' hZ hZ' q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.RealizationTransfer

end
-- FROZEN_ANCHOR_SUFFIX_END
