module
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannFactorCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalFactorCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.ReconstructsOnCoreWired

@[expose] public section
namespace KPZErgodicity.RealizationTransfer.Proofs
open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Transfer the reconstruction of `cor:what->w` along one completed canonical projection, retaining the fixed-action identities derived from `S9`. -/
theorem exists_busemann_noise_factor_provider {Ω : Type*} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W₀ : GreensCDRP.SpaceTimeNoise HDual)
    (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
    (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
    (Z₀ : GreensCDRP.NormalizedGreenField HDual)
    (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀) :
    ∃ π : Ω → HDual,
      @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
        A.probability (completedMeasure P.1) ∧
      (∀ f, A.noise f =ᵐ[A.probability] W₀ f ∘ π) ∧
      Z =ᵐ[A.probability] Z₀ ∘ π ∧
      (∀ (R : TestActions ι A.U) (q : Symmetry),
        π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π) ∧
      ∀ (D : Set ℝ) (B₀ : HDual → SignedCocycle),
        @is_original_noise_busemann_v3 HDual (completedSigma P.1) D (completedMeasure P.1) W₀ Z₀ B₀ →
        ∀ B : Ω → SignedCocycle,
          (∃ E, Reconstructs E A.probability Z B) ↔ B =ᵐ[A.probability] B₀ ∘ π

  := exists_busemann_noise_factor_provider_of_deps
    exists_canonical_noise_factor_provider reconstructs_on_provider
    reconstructs_iff_ae_eq_canonical_provider A Z hZ ι P W₀ hW₀ hrecall Z₀ hZ₀

end KPZErgodicity.RealizationTransfer.Proofs
end
