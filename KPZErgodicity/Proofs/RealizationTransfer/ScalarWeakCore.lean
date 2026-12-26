module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasRatioWindowLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsCutProductLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

private theorem measurable_busemannRatioWindow (lam m : ℝ) :
    @Measurable _ _ signedCocycleSigma _
      (fun b : SignedCocycle => busemannRatioWindow b lam m) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  -- The signed sigma algebra contains the fixed-slope minus cocycle coordinate.
  have hcoordinate : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam .minus) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le BusemannSign.minus le_rfl))
  exact ((ContinuousMap.measurable_eval q.1).comp hcoordinate).exp

set_option linter.unusedVariables false in
/-- Transport the canonical scalar weak limit in `bb409`, using
`KPZErgodicity.stationary_scalar_extension_ratio_weak_limit_provider`.
The transfer uses `canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE),
`tuple_path_law_eq_of_green_law` (KM-PROVE-RT-TUPLE-EVOL), and
`scalar_model_law_iff` (KM-PROVE-RT-HEIGHT-EVOL). -/
theorem stationary_scalar_extension_ratio_weak_limit_provider_of_deps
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
    (h_tuple_path_law_eq_of_green_law :
      ∀ {Ω : Type u} {Ω' : Type}
          [MeasurableSpace Ω] [MeasurableSpace Ω']
          (μ : Measure Ω) (μ' : Measure Ω') {n : ℕ}
          (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν]
          {Z : GreensCDRP.NormalizedGreenField Ω} {Z' : GreensCDRP.NormalizedGreenField Ω'}
          (hZ : IdentDistrib Z Z' μ μ')
          {S : QuotientEvolution Ω} {S' : QuotientEvolution Ω'}
          (hS : IsSols Z S) (hS' : IsSols Z' S'),
      tuplePathLaw μ ν S = tuplePathLaw μ' ν S')
    (h_scalar_model_law_iff :
      ∀ {Ω : Type u} {Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
          (M : SHEModel Ω) (M' : SHEModel Ω')
          (hZ : IdentDistrib M.green M'.green M.probability M'.probability)
          (μ : ProbabilityMeasure State) (η : ProbabilityMeasure Gamma),
      (is_ergodic_initial M μ ↔ is_ergodic_initial M' μ) ∧
          (IsExtension M μ η ↔ IsExtension M' μ η) ∧
          (IsCutProductLaw M μ η ↔ IsCutProductLaw M' μ η)) {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    let M := A.sheModel Z hZ
    ∃ S : QuotientEvolution Ω,
      IsSols Z S ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial A.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ∃ (μ : Measure State) (hμ : IsProbabilityMeasure μ),
          Measure.map continuousStateClass μ = ν ∧
          AppendixCExtension.is_ergodic_initial M μ ∧
          ∃ (η : Measure AppendixCExtension.Gamma) (hη : AppendixCExtension.IsExtension M μ η),
          IsCutProductLaw M ⟨μ, hμ⟩ ⟨η, hη.1⟩ ∧
          ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ m : Set.Ioi (0 : ℝ),
                ∃ L : ProbabilityMeasure C(ScalarRatioWindow m, ℝ),
                  (L : Measure C(ScalarRatioWindow m, ℝ)) =
                    Measure.map
                      (fun ω => busemannRatioWindow (B ω) lam m)
                      A.probability ∧
                  HasRatioWindowLimit η m L) := by
  let M := A.sheModel Z hZ
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  obtain ⟨S, hSgraph, hSmeas, _, _, _⟩ := exists_measurable_quotient_evolution_provider M
  have hS : IsSols Z S := ⟨hSgraph, hSmeas⟩
  -- Choose the canonical Green and Busemann fields and their common projection.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨p, hp, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨p, hp⟩
  let : IsProbabilityMeasure P.1 := hp.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  have hwhite₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).1 hW₀
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hwhite₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hwhite₀ hrecall Z₀ hZ₀
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae M.probability M.noise M.whiteNoise Z hZ B hB
      ι P W₀ hwhite₀ hrecall Z₀ hZ₀ B₀ hB₀
  obtain ⟨M₀, hM₀P, hM₀Z, S₀, hS₀graph, hS₀meas, hweak⟩ :=
    KPZErgodicity.stationary_scalar_extension_ratio_weak_limit_provider
      ι P W₀ hwhite₀ hrecall Z₀ hZ₀ B₀ hB₀
  let : IsProbabilityMeasure M₀.probability := M₀.isProbability
  have hS₀ : IsSols M₀.green S₀ := hM₀Z.symm ▸ ⟨hS₀graph, hS₀meas⟩
  have hgreen : IdentDistrib M.green M₀.green M.probability M₀.probability :=
    normalizedGreenField_identDistrib_of_whiteNoise M.probability M₀.probability
      M.noise M₀.noise M.whiteNoise M₀.whiteNoise M.green M₀.green M.rnField M₀.rnField
  refine ⟨S, hS, ?_⟩
  intro ν hν herg hne
  -- Keep the stationary two-sided singleton path witness across the forward-law identity.
  let : IsProbabilityMeasure (singletonClassLaw ν) :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun _ => measurable_id).aemeasurable).mpr hν
  have hforward := h_tuple_path_law_eq_of_green_law M.probability M₀.probability
    (singletonClassLaw ν) hgreen hS hS₀
  obtain ⟨Q, hQ, hshift, hpath, hQerg⟩ := herg
  have herg₀ : is_ergodic_tuple_initial M₀.probability S₀ (singletonClassLaw ν) :=
    ⟨Q, hQ, hshift, hpath.trans hforward, hQerg⟩
  -- Retain the canonical state law and extension at the same initial class law.
  obtain ⟨μ, hμ, hclass, hμerg, η, hη, hcuts, am, ap, hamap, hslopes, hbranch⟩ :=
    hweak ν hν (hM₀P ▸ herg₀) hne
  obtain ⟨hergIff, hextIff, hcutIff⟩ :=
    h_scalar_model_law_iff M M₀ hgreen ⟨μ, hμ⟩ ⟨η, hη.1⟩
  have hηM : IsExtension M μ η := hextIff.mpr hη
  refine ⟨μ, hμ, hclass, hergIff.mpr hμerg, η, hηM, hcutIff.mpr hcuts,
    am, ap, hamap, hslopes, ?_⟩
  intro hnondegenerate
  obtain ⟨lam, hlam, hwindows⟩ := hbranch hnondegenerate
  refine ⟨lam, hlam, ?_⟩
  intro m
  obtain ⟨L, hL, hlimit⟩ := hwindows m.1 m.2
  -- The common projection preserves the law of the limiting Busemann window.
  let : MeasurableSpace HDual := completedSigma P.1
  have hreadout : Measurable
      (fun ω => busemannRatioWindow (B₀ ω) lam m) :=
    (measurable_busemannRatioWindow lam m.1).comp hB₀.1
  have hwindow_eq : (fun ω => busemannRatioWindow (B ω) lam m) =ᵐ[A.probability]
      (fun ω => busemannRatioWindow (B₀ ω) lam m) ∘ π :=
    hpair.mono fun ω hω => congrArg (fun b => busemannRatioWindow b lam m.1) hω.2
  have hwindow_law : Measure.map (fun ω => busemannRatioWindow (B ω) lam m) A.probability =
      Measure.map (fun ω => busemannRatioWindow (B₀ ω) lam m) (completedMeasure P.1) :=
    (Measure.map_congr hwindow_eq).trans
      ((Measure.map_map hreadout hπ.measurable).symm.trans
        (congrArg (Measure.map (fun ω => busemannRatioWindow (B₀ ω) lam m)) hπ.map_eq))
  -- On the same extension, keep the restart readouts, their laws and their limit.
  exact ⟨L, hL.trans hwindow_law.symm, hlimit⟩

end KPZErgodicity.RealizationTransfer.Proofs

end
