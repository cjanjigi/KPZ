module

public import KPZErgodicity.Proofs.RealizationTransfer.DensityLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityClassLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.ForwardDensityClassLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.ForwardStationaryTotallyErgodic
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Main.Provider.TupleClassification.BusemannTupleInitialStationaryTotallyErgodic
import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import GreensCDRP.CanonicalNoise.Identification
import HermiteSobolev.Space.ProbabilitySpaceModel

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

set_option linter.unusedVariables false in
/-- Transfer the joint initial law and forward evolution for `thm:inv-n.i` and
`Sols-n` from `KPZErgodicity.busemann_tuple_initial_stationary_totally_ergodic_provider`.
This uses `canonical_pair_ae` from KM-PROVE-RT-PAIR-WIRE,
`busemann_version_measurable_provider` from KM-PROVE-RT-B-MEAS-WIRE, and
`tuple_path_law_eq_of_green_law` from KM-PROVE-RT-TUPLE-EVOL. -/
theorem busemann_tuple_initial_stationary_totally_ergodic_provider_of_deps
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
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let Q := densityPathLaw A.probability B lam hm hdom
    let ν := densityClassLaw Q 0
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure ν ∧ ν (continuousTupleClasses n) = 1 ∧
    ∃ S : QuotientEvolution Ω, IsSols Z S ∧
      forwardDensityClassLaw Q = tuplePathLaw A.probability ν S ∧
      ForwardStationaryTotallyErgodic (tuplePathLaw A.probability ν S) := by
  let : IsProbabilityMeasure A.probability := A.hypotheses.2.2.2.1
  let : A.probability.IsComplete := A.hypotheses.2.2.1
  -- Choose the canonical noise, normalized Green field, and signed cocycle.
  obtain ⟨ι, _, _, P, W₀, _, hW₀raw, hrecall, _, _, _⟩ :=
    exists_probability_space_model_provider
  let : IsProbabilityMeasure P.1 := P.property.1
  have hW₀ := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P.1 W₀).mp hW₀raw
  obtain ⟨Z₀, hZ₀, _⟩ :=
    GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  let μ₀ : Measure (NullMeasurableSpace HDual P.1) := completedMeasure P.1
  -- Pull the full domain for this slope tuple back along the paired factor.
  obtain ⟨πraw, hπcompleted, _, hpair⟩ :=
    h_canonical_pair_ae A.probability A.noise A.hypotheses.2.2.2.2.1 Z hZ B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  let π : Ω → NullMeasurableSpace HDual P.1 := πraw
  have hπ : MeasurePreserving π A.probability μ₀ := hπcompleted
  obtain ⟨hdom₀, hfull₀⟩ :=
    original_busemann_tuple_domain_event ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ lam
  have hfull : ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam := by
    have hfull₀' : ∀ᵐ ω ∂μ₀, B₀ ω ∈ busemannTupleDomain lam := hfull₀
    filter_upwards [hpair, hπ.quasiMeasurePreserving.ae hfull₀'] with ω hω hmem
    exact hω.2 ▸ hmem
  have hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam} := by
    simpa only [Set.compl_ofPred, not_not] using
      (measurableSet_of_null (ae_iff.mp hfull)).compl
  have hm := (h_busemann_version_measurable_provider A Z hZ B hB).1
  -- Both canonical definitions use the same completed sample subtype and readout.
  have hQ₀ : densityPathLaw (Ω := NullMeasurableSpace HDual P.1) μ₀ B₀ lam hB₀.1 hdom₀ =
      busemannTuplePathLaw P.1 B₀ lam := rfl
  -- Transfer the restricted path law using the almost-sure cocycle identity.
  let Q := densityPathLaw A.probability B lam hm hdom
  have hQ : Q = busemannTuplePathLaw P.1 B₀ lam := by
    have hBπ : B =ᵐ[A.probability] B₀ ∘ π := hpair.mono (fun _ h => h.2)
    exact (density_path_law_eq_of_comp (Ω' := NullMeasurableSpace HDual P.1)
      hπ hBπ lam hm hB₀.1 hdom hdom₀).trans hQ₀
  -- Apply the canonical initial-law theorem with the same field and slope tuple.
  obtain ⟨hprob₀, hsupport₀, S₀, hgraph₀, hmeas₀, hforward₀, hstat₀, herg₀⟩ :=
    KPZErgodicity.busemann_tuple_initial_stationary_totally_ergodic_provider
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ n lam
  let ν := densityClassLaw Q 0
  have hν : ν = busemannTupleClassLaw P.1 B₀ lam 0 :=
    congrArg (fun L => densityClassLaw L 0) hQ
  let : IsProbabilityMeasure ν := hν.symm ▸ hprob₀
  have hsupport : ν (continuousTupleClasses n) = 1 := hν.symm ▸ hsupport₀
  -- Choose the ambient quotient evolution and compare both evolutions at this ν.
  obtain ⟨S, hgraph, hmeas, _⟩ := exists_measurable_quotient_evolution_provider (A.sheModel Z hZ)
  have hS : IsSols Z S := ⟨hgraph, hmeas⟩
  let Z₀c : GreensCDRP.NormalizedGreenField (NullMeasurableSpace HDual P.1) := Z₀
  have hZlaw : IdentDistrib Z Z₀c A.probability μ₀ := by
    have hm₀ : Measurable Z₀c := (GreensCDRP.isNormalizedGreenField_completion hZ₀).1
    refine ⟨hZ.1.aemeasurable, hm₀.aemeasurable, ?_⟩
    have hZπ : Z =ᵐ[A.probability] Z₀c ∘ π := hpair.mono (fun _ h => h.1)
    rw [Measure.map_congr hZπ, ← Measure.map_map hm₀ hπ.measurable, hπ.map_eq]
  have hpath : tuplePathLaw A.probability ν S =
      tuplePathLaw μ₀ (busemannTupleClassLaw P.1 B₀ lam 0) S₀ := by
    rw [← hν]
    exact h_tuple_path_law_eq_of_green_law A.probability μ₀ ν hZlaw hS ⟨hgraph₀, hmeas₀⟩
  -- The canonical forward law supplies the identity and both shift properties.
  have hforward : forwardDensityClassLaw Q = tuplePathLaw A.probability ν S := by
    rw [hQ]
    exact hforward₀.trans hpath.symm
  refine ⟨hm, hdom, hfull, inferInstance, hsupport, S, hS, hforward, ?_, ?_, ?_⟩
  -- The forward path law is the pushforward of the noise and initial-law product.
  · unfold tuplePathLaw
    infer_instance
  · exact fun r => hpath.symm ▸ hstat₀ r
  · exact fun r hr => hpath.symm ▸ herg₀ r hr

end KPZErgodicity.RealizationTransfer.Proofs

end
