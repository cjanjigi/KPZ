module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsOriginalNoiseBusemannV3
public import GreensCDRP.Noise.SigmaBasic
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- Measurability from `cor:what->w`, assuming existence (KM-PROVE-RT-B-EXISTS-WIRE) and uniqueness (KM-PROVE-RT-RECON). -/
theorem busemann_version_measurable_provider_of_deps
    (h_exists_original_noise_busemann_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (D : Set ℝ) (hc : D.Countable) (hd : Dense D)
          (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z),
      ∃ B : Ω → SignedCocycle,
            is_original_noise_busemann_v3 D P W Z B)
    (h_original_noise_busemann_ae_eq_comp_provider :
      ∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B'),
      B =ᵐ[P] B' ∘ π) {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    Measurable B ∧
      @Measurable _ _ (GreensCDRP.noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top)
        signedCocycleSigma B := by
  -- Use the realization’s probability and completeness.
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  obtain ⟨D, hD⟩ := hB
  -- Choose the original-noise version on the same dense set.
  obtain ⟨B₀, hB₀⟩ := h_exists_original_noise_busemann_provider D hD.2.1 hD.2.2.1 A.probability A.noise ((GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider _ _).mp A.hypotheses.2.2.2.2.1) Z hZ
  -- Reconstruction uniqueness identifies the two versions almost everywhere.
  have heq : B =ᵐ[A.probability] B₀ := by
    simpa using h_original_noise_busemann_ae_eq_comp_provider (MeasurePreserving.id A.probability) (Filter.EventuallyEq.rfl) hD hB₀.2
  -- Completeness and the augmented noise field transfer measurability.
  have hm : Measurable B := (aemeasurable_iff_measurable).1 (hB₀.1.1.aemeasurable.congr heq.symm)
  exact ⟨hm, GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le A.probability (GreensCDRP.nullSigmaAlgebra_le_noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top) hB₀.1.2.1 hm heq⟩

set_option linter.unusedVariables false in
/-- Event measurability in `thm:tot-erg`, assuming existence (KM-PROVE-RT-B-EXISTS-WIRE) and uniqueness (KM-PROVE-RT-RECON). -/
theorem busemann_field_event_measurable_provider_of_deps
    (h_exists_original_noise_busemann_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (D : Set ℝ) (hc : D.Countable) (hd : Dense D)
          (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z),
      ∃ B : Ω → SignedCocycle,
            is_original_noise_busemann_v3 D P W Z B)
    (h_original_noise_busemann_ae_eq_comp_provider :
      ∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B'),
      B =ᵐ[P] B' ∘ π) {Ω : Type u} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B)
    (A : Set SignedCocycle) (hA : @MeasurableSet _ signedCocycleSigma A) :
    @MeasurableSet _ (GreensCDRP.noiseSigma R.probability R.noise ⊥ ⊤ bot_lt_top) (B ⁻¹' A) := by
  -- Apply noise-field measurability to the supplied event.
  exact (busemann_version_measurable_provider_of_deps h_exists_original_noise_busemann_provider h_original_noise_busemann_ae_eq_comp_provider R Z hZ B hB).2 hA
end KPZErgodicity.RealizationTransfer.Proofs
end
