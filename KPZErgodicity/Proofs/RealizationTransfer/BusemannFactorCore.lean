module
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3

@[expose] public section
namespace KPZErgodicity.RealizationTransfer.Proofs
open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle
open AppendixCExtension
universe u
set_option linter.unusedVariables false in
/-- Transfers the reconstruction of `cor:what->w` along the canonical projection carrying the `S9` action identities, assuming canonical factor (KM-PROVE-RT-FACTOR-WIRE), dense-set rebasing (KM-PROVE-RT-REBASE-WIRE), and reconstruction equivalence (KM-PROVE-RT-RECON). -/
theorem exists_busemann_noise_factor_provider_of_deps
    (h_exists_canonical_noise_factor_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (ι : Inclusion) (P : CanonicalMeasure ι) (W₀ : GreensCDRP.SpaceTimeNoise HDual)
          (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving Ω HDual inferInstance (completedSigma P.1) π
              A.probability (completedMeasure P.1) ∧
            (∀ f, A.noise f =ᵐ[A.probability] W₀ f ∘ π) ∧
            Z =ᵐ[A.probability] Z₀ ∘ π ∧
            ∀ (R : TestActions ι A.U) (q : Symmetry),
              π ∘ A.action q =ᵐ[A.probability] dualSymmetry R q ∘ π)
    (h_reconstructs_on_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B)
          (D : Set ℝ) (hc : D.Countable) (hd : Dense D),
      Reconstructs D P Z B)
    (h_reconstructs_iff_ae_eq_canonical_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] {D : Set ℝ}
          {P : Measure HDual} {W : GreensCDRP.SpaceTimeNoise HDual}
          {Z₀ : GreensCDRP.NormalizedGreenField HDual} {B₀ : HDual → SignedCocycle}
          (h₀ : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z₀ B₀)
          {μ : Measure Ω} {π : Ω → HDual}
          (hπ : @MeasurePreserving _ _ _ (completedSigma P) π μ (completedMeasure P))
          {Z : GreensCDRP.NormalizedGreenField Ω} (hZ : Z =ᵐ[μ] Z₀ ∘ π)
          (B : Ω → SignedCocycle),
      Reconstructs D μ Z B ↔ B =ᵐ[μ] B₀ ∘ π) {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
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
 := by
  -- Choose the canonical factor once, including its symmetry properties.
  obtain ⟨π, hπ, hW, hZπ, hact⟩ :=
    h_exists_canonical_noise_factor_provider A Z hZ ι P W₀ hW₀ hrecall Z₀ hZ₀
  refine ⟨π, hπ, hW, hZπ, hact, ?_⟩
  intro D B₀ h₀ B
  -- Rebase reconstruction to the canonical dense set, then use the equivalence.
  have hequiv := h_reconstructs_iff_ae_eq_canonical_provider h₀ hπ hZπ B
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  constructor
  · intro hB
    exact hequiv.mp (h_reconstructs_on_provider A.probability A.noise A.hypotheses.2.2.2.2.1 Z hZ B hB D h₀.2.2.1 h₀.2.2.2.1)
  · intro hB
    exact ⟨D, hequiv.mpr hB⟩

end KPZErgodicity.RealizationTransfer.Proofs
end
