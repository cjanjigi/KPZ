module

public import KPZErgodicity.Proofs.RealizationTransfer.Compat
public import KPZErgodicity.Proofs.RealizationTransfer.GreenComp
public import GreensCDRP.CanonicalNoise.Identification
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsGreenFactor
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Green.StationaryBusemannRationalLaw
public import KPZErgodicity.Main.Provider.BusemannDense.R7.ExistsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R9.IsOriginalNoiseBusemannOfV2
public import KPZErgodicity.Main.Provider.GreenReconstruction.OriginalNoiseBusemannAeUnique

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- The limits `eq:buslimhat` and `Busconthat` of `cor:what->w` reconstruct the field.
Rational comparison and completed pullback change the dense set. The core uses `raw_noise_factor`
(KM-PROVE-RT-DUAL), `green_eq_of_noise_factor` (KM-PROVE-RT-GREEN-COMP),
`reconstructs_pullback` and `original_noise_busemann_ae_eq_comp_provider`
(KM-PROVE-RT-RECON), and `canonical_reconstruction_iff_provider`
(KM-PROVE-RT-COMPAT). -/
theorem reconstructs_on_provider_of_deps
    (h_raw_noise_factor :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω),
      ∃ π : Ω → HDual, MeasurePreserving π μ P.1 ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π))
      (h_reconstructs_pullback :
      ∀ {Ω : Type u} {Ω' : Type}
          [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {μ : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'}
          (hπ : MeasurePreserving π μ ν)
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[μ] Z' ∘ π)
          {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB' : Reconstructs D ν Z' B') (hB : B =ᵐ[μ] B' ∘ π),
      Reconstructs D μ Z B)
    (h_original_noise_busemann_ae_eq_comp_provider :
      ∀ {Ω : Type u} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
          {P : Measure Ω} {P' : Measure Ω'} {π : Ω → Ω'} (hπ : MeasurePreserving π P P')
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : Z =ᵐ[P] Z' ∘ π) {B : Ω → SignedCocycle} {B' : Ω' → SignedCocycle}
          (hB : Reconstructs D P Z B) (hB' : Reconstructs D P' Z' B'),
      B =ᵐ[P] B' ∘ π)
      {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B)
    (D : Set ℝ) (hc : D.Countable) (hd : Dense D) : Reconstructs D P Z B := by
  obtain ⟨E, hE⟩ := hB
  let : Countable E := hE.2.1.to_subtype
  let : Countable D := hc.to_subtype
  -- Choose one canonical white noise and its normalized Green field.
  obtain ⟨ι, _U, _R, P₀, W₀, _G, hW₀', hrecall, _⟩ :=
    exists_probability_space_model_provider
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P₀.1 W₀).mp hW₀'
  let : IsProbabilityMeasure P₀.1 := P₀.2.1
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P₀.1 W₀ hW₀
  -- The noise projection identifies the two Green fields on the original measures.
  obtain ⟨π, hπ, hnoise⟩ := h_raw_noise_factor P W hW ι P₀ W₀ hW₀ hrecall
  have hZπ := green_eq_of_noise_factor hπ hW hnoise hZ hZ₀
  -- Compare both canonical dense-set reconstructions with the same rational field.
  obtain ⟨B_E, hB_E⟩ :=
    exists_original_noise_busemann_v2_provider E hE.2.2.1 ι P₀ W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨B_D, hB_D⟩ :=
    exists_original_noise_busemann_v2_provider D hd ι P₀ W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P₀ W₀ hW₀ hrecall Z₀ hZ₀
  have hlegacy_E :=
    is_original_noise_busemann_of_v2_provider E ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B_E hB_E
  have hlegacy_D :=
    is_original_noise_busemann_of_v2_provider D ι P₀ W₀ hW₀ hrecall Z₀ hZ₀ B_D hB_D
  have hcanon_E := original_noise_busemann_ae_unique_provider P₀.1 W₀ Z₀ B_E B₀ hlegacy_E hB₀
  have hcanon_D := original_noise_busemann_ae_unique_provider P₀.1 W₀ Z₀ B₀ B_D hB₀ hlegacy_D
  have hcanon : B_E =ᵐ[completedMeasure P₀.1] B_D :=
    Filter.EventuallyEq.trans hcanon_E hcanon_D
  have hrec_E := ((canonical_reconstruction_iff_provider E P₀.1 W₀ Z₀ B_E).mp hB_E).2
  have hrec_D := ((canonical_reconstruction_iff_provider D P₀.1 W₀ Z₀ B_D).mp hB_D).2
  -- Complete both measures for this same projection and retain the ambient reconstruction.
  let mΩ : MeasurableSpace Ω := inferInstance
  let mΩc : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω P))
  have hπc : @MeasurePreserving Ω HDual mΩc (completedSigma P₀.1)
      π P.completion (completedMeasure P₀.1) :=
    @measure_preserving_completion Ω HDual mΩ HermiteSobolev.instMeasurableSpaceHDual P P₀.1 π hπ
  have hEc : @Reconstructs Ω mΩc E P.completion Z B := hE
  have hZπc : Z =ᵐ[P.completion] Z₀ ∘ π := hZπ
  -- On E, same-dense-set uniqueness identifies the supplied field with the pullback.
  let : MeasurableSpace Ω := mΩc
  let : MeasurableSpace HDual := completedSigma P₀.1
  have hBπ : B =ᵐ[P.completion] B_E ∘ π :=
    h_original_noise_busemann_ae_eq_comp_provider hπc hZπc hEc hrec_E
  have hBDπ : B =ᵐ[P.completion] B_D ∘ π :=
    hBπ.trans (hπc.quasiMeasurePreserving.ae_eq_comp hcanon)
  -- Pull back the reconstruction on D and read the same event on the original measure.
  have hDc := h_reconstructs_pullback hπc hZπc hrec_D hBDπ
  exact hDc

end KPZErgodicity.RealizationTransfer.Proofs

end
