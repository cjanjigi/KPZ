module

public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCore
public import KPZErgodicity.Proofs.RealizationTransfer.ReconstructsOnCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Transfer `cor:what→w` to an admissible realization using the merged noise
factor and reconstruction providers (KM-PROVE-RT-PAIR-WIRE). -/
theorem canonical_pair_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
    (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀) :
    ∃ π : Ω → HDual,
      @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
      (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
      (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)) := by
  exact canonical_pair_ae_of_deps raw_noise_factor reconstructs_pullback
    original_noise_busemann_ae_eq_comp_provider reconstructs_on_provider
    μ W hW Z hZ B hB ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀

end KPZErgodicity.RealizationTransfer.Proofs

end
