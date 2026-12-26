module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncFamilyCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The measurable past attractor family in `f-la6` and `thm:1f1s`, using
`canonical_pair_ae` from KM-PROVE-RT-PAIR-WIRE and `reconstructs_on_provider`
from KM-PROVE-RT-REBASE-WIRE. -/
theorem exists_past_attractor_family {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B) :
    ∃ A : Ω → AttractorFamily,
      @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
      (∀ lam sig, Measurable (fun ω => A ω lam sig)) ∧
      ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig) := by
  exact exists_past_attractor_family_of_deps canonical_pair_ae reconstructs_on_provider M B hB

end KPZErgodicity.RealizationTransfer.Proofs

end
