module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealization
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Proofs.RealizationTransfer.DensityLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityProfilePathLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.StationaryTotallyErgodic
public import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
public import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess
public import HermiteSobolev.Space.ProbabilitySpaceModel

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- Transfer `thm:inv-n.i`, assuming the coupled field from KM-PROVE-RT-PAIR-WIRE,
the measurable version from KM-PROVE-RT-B-MEAS-WIRE. -/

theorem busemann_tuple_stationary_totally_ergodic_provider_of_deps
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)))
    (h_busemann_version_measurable_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (A : AdmissibleRealization Ω)
          (Z : GreensCDRP.NormalizedGreenField Ω)
          (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B),
      Measurable B ∧
            @Measurable _ _ (GreensCDRP.noiseSigma A.probability A.noise ⊥ ⊤ bot_lt_top)
              signedCocycleSigma B)
    {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let Q := densityPathLaw A.probability B lam hm hdom
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (tupleSampleMeasure A.probability B lam hdom) ∧
    IsProbabilityMeasure Q ∧ IsProbabilityMeasure (densityProfilePathLaw Q) ∧
    StationaryTotallyErgodic Q ∧
    StationaryTotallyErgodic (densityProfilePathLaw Q)
 := by
  classical
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  -- Choose one canonical noise, Green field and original Busemann field.
  obtain ⟨ι₀, hι, _⟩ := Inclusion.exists_unique
  let ι : Inclusion := ⟨ι₀, hι⟩
  obtain ⟨P₀, hP, _⟩ := CanonicalMeasure.exists_unique ι
  let P : CanonicalMeasure ι := ⟨P₀, hP⟩
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀, _⟩ := exists_busemann_process_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨π, hπ, _, hpair⟩ := h_canonical_pair_ae A.probability A.noise
    ((GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider A.probability A.noise).mp A.hypotheses.2.2.2.2.1) Z hZ B hB ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  have hBπ : B =ᵐ[A.probability] B₀ ∘ π := hpair.mono fun _ h => h.2
  let : MeasurableSpace HDual := completedSigma P.1
  have hm₀ : Measurable B₀ := hB₀.1
  have hm : Measurable B := (h_busemann_version_measurable_provider A Z hZ B hB).1
  obtain ⟨hd₀, hfull₀, _, hprob₀, hprof₀, hpres₀, herg₀, hppres₀, hperg₀⟩ :=
    KPZErgodicity.busemann_tuple_stationary_totally_ergodic_provider
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ n lam
  -- Transfer the full joint tuple domain along the canonical coupling.
  have hfull : ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hfull₀, hBπ] with ω hd he
    simpa only [Function.comp_apply, he] using hd
  have hd : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam} := by
    have heq : {ω | B ω ∈ busemannTupleDomain lam} =ᵐ[A.probability]
        π ⁻¹' {ω | B₀ ω ∈ busemannTupleDomain lam} := by
      filter_upwards [hBπ] with ω he
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply] at *
      rw [he]
    have hp : MeasurableSet (π ⁻¹' {ω | B₀ ω ∈ busemannTupleDomain lam}) := hπ.measurable hd₀
    exact (hp.nullMeasurableSet.congr heq.symm).measurable_of_complete
  -- Construct the actual restricted sample probability measure.
  refine ⟨hm, hd, hfull, ?_, ?_, ?_, ?_, ?_⟩
  · exact (MeasurableEmbedding.subtype_coe hd).isProbabilityMeasure_comap (by
      filter_upwards [hfull] with ω hω
      exact ⟨⟨ω, hω⟩, rfl⟩)
  -- Rewrite the density law and its projected profile law.
  · have heq := density_path_law_eq_of_comp hπ hBπ lam hm hm₀ hd hd₀
    rw [heq]
    exact hprob₀
  · have heq := density_path_law_eq_of_comp hπ hBπ lam hm hm₀ hd hd₀
    rw [heq]
    exact hprof₀
  · have heq := density_path_law_eq_of_comp hπ hBπ lam hm hm₀ hd hd₀
    rw [heq]
    exact ⟨hprob₀, hpres₀, herg₀⟩
  · have heq := density_path_law_eq_of_comp hπ hBπ lam hm hm₀ hd hd₀
    rw [heq]
    exact ⟨hprof₀, hppres₀, hperg₀⟩

end KPZErgodicity.RealizationTransfer.Proofs
end
