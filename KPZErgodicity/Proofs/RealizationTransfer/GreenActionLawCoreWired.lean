module

public import KPZErgodicity.Proofs.RealizationTransfer.GreenActionLawCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalFactorCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal

/-- The canonical model is described in `sec:WNsetting`, and S9 gives the
symmetry hypotheses. Comparing both pairs through the same canonical Green
field yields the joint-law equality by realization transfer. -/
theorem green_action_joint_law_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (A : AdmissibleRealization Ω) (A' : AdmissibleRealization Ω')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField A'.probability A'.noise Z') (q : Symmetry) :
    IdentDistrib (fun ω => (Z ω, Z (A.action q ω)))
      (fun ω => (Z' ω, Z' (A'.action q ω))) A.probability A'.probability := by
  exact green_action_joint_law_provider_of_deps exists_canonical_noise_factor_provider
    A A' Z Z' hZ hZ' q

end KPZErgodicity.RealizationTransfer.Proofs

end
