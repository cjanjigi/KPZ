module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarStaticRatioLimit
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevIsWhiteNoiseIff
import GreensCDRP.Setting.Provider.RnFieldRegular
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import HermiteSobolev.Gaussian.WhiteNoiseExtension

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- The static ratio limit of `bb407` holds on the ambient product law, jointly
for every representative of the sampled quotient class. The proof uses
`canonical_pair_ae` (KM-PROVE-RT-PAIR-WIRE) and
`tuple_path_law_eq_of_green_law` (KM-PROVE-RT-TUPLE-EVOL). -/
theorem stationary_scalar_static_ratio_limit_provider_of_deps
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
      tuplePathLaw μ ν S = tuplePathLaw μ' ν S') {Ω : Type u} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) :
    ∃ S : QuotientEvolution Ω,
      IsSols Z S ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial A.probability S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
          (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ᵐ p : Ω × AppendixD.RadonQuotient
                ∂(A.probability.prod ν),
                ∃ hlam : lam ∈ equalSignDomain (B p.1),
                  ∀ f : AppendixCExtension.Profile,
                    continuousStateClass (AppendixCExtension.normalize f) = p.2 →
                    is_line_busemann_limit (Z p.1) (B p.1) ⟨lam,hlam⟩
                      (AppendixC.stationaryDatum (positiveStaticProfile f))) := by
  -- Realize the quotient evolution of the supplied Green field at every sample.
  let M := A.sheModel Z hZ
  let : IsProbabilityMeasure A.probability := M.isProbability
  let : A.probability.IsComplete := M.complete
  obtain ⟨S, hSgraph, hSmeas, _⟩ := exists_measurable_quotient_evolution_provider M
  have hS : IsSols Z S := ⟨hSgraph, hSmeas⟩
  -- Choose the reference noise, Green field and its original-noise Busemann field together.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨p, hp, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨p, hp⟩
  let : IsProbabilityMeasure P.1 := hp.1
  obtain ⟨W₀, hwhite₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_provider P.1 W₀).1 hwhite₀
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  -- Use the same reference fields for the paired projection and the canonical static limit.
  obtain ⟨π, hπ, _, hpair⟩ :=
    h_canonical_pair_ae A.probability A.noise M.whiteNoise Z hZ B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  obtain ⟨S₀, hS₀graph, hS₀meas, hstatic₀⟩ :=
    KPZErgodicity.stationary_scalar_static_ratio_limit_provider
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  have hS₀ : IsSols (Ω := NullMeasurableSpace HDual P.1) Z₀ S₀ := ⟨hS₀graph, hS₀meas⟩
  -- Push the Green law through the projection into the canonical completion.
  let P₀ := completedMeasure P.1
  have hZ₀m := (GreensCDRP.isNormalizedGreenField_completion hZ₀).1
  let : MeasurableSpace HDual := completedSigma P.1
  have hGreenEq : Z =ᵐ[A.probability] Z₀ ∘ π :=
    hpair.mono fun _ h => h.1
  have hGreenLaw : IdentDistrib Z Z₀ A.probability P₀ := by
    have hZ₀law : HasLaw Z₀ (Measure.map Z₀ P₀) P₀ := ⟨hZ₀m.aemeasurable, rfl⟩
    exact (IdentDistrib.of_ae_eq hZ.1.aemeasurable hGreenEq).trans
      ((hZ₀law.comp hπ.hasLaw).identDistrib hZ₀law)
  refine ⟨S, hS, ?_⟩
  intro ν hν hErgodic hNotCemetery
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure (singletonClassLaw ν) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.map (fun q => fun _ : Fin 1 => q) ν))
  -- The same stationary ergodic path measure extends the common singleton forward law.
  have hPath := h_tuple_path_law_eq_of_green_law
    A.probability P₀ (singletonClassLaw ν) hGreenLaw hS hS₀
  obtain ⟨Q, hQprob, hQshift, hQforward, hQergodic⟩ := hErgodic
  have hErgodic₀ : is_ergodic_tuple_initial P₀ S₀ (singletonClassLaw ν) :=
    ⟨Q, hQprob, hQshift, hQforward.trans hPath, hQergodic⟩
  -- The canonical result supplies the slopes for this very same initial law.
  obtain ⟨hContinuous, am, ap, hOrder, hSlopes, hLimit₀⟩ :=
    hstatic₀ ν hν hErgodic₀ hNotCemetery
  refine ⟨hContinuous, am, ap, hOrder, hSlopes, ?_⟩
  intro hClassification
  obtain ⟨lam, hLam, hLimit⟩ := hLimit₀ hClassification
  refine ⟨lam, hLam, ?_⟩
  -- Pull back the whole product event, then identify both fields on that event.
  have hProduct := hπ.prod (MeasurePreserving.id ν)
  filter_upwards [hProduct.quasiMeasurePreserving.ae hLimit,
    (Measure.quasiMeasurePreserving_fst (ν := ν)).ae hpair] with p hp hFields
  obtain ⟨hGreen, hBusemann⟩ := hFields
  rw [hGreen, hBusemann]
  exact hp

end KPZErgodicity.RealizationTransfer.Proofs

end
