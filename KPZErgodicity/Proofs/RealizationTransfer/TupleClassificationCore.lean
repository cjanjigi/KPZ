module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.AdmissibleRealizationSheModel
public import KPZErgodicity.Frozen.Main.RealizationTransfer.DensityClassLaw
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSols
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
public import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
public import KPZErgodicity.Main.Provider.TupleClassification.ErgodicTupleClassification
public import KPZErgodicity.Proofs.RealizationTransfer.DensityLaw
public import KPZErgodicity.Proofs.RealizationTransfer.TupleClassificationCoreAux
public import GreensCDRP.CanonicalNoise.GreenFieldPullback

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

-- Preserve the approved names of the premises inside the dependency types.
set_option linter.unusedVariables false in
/-- Transport the tuple classification in `thm:inv-n.ii` to the supplied
realization, retaining the same initial law and slope tuple. This core uses
`canonical_pair_ae` from `KM-PROVE-RT-PAIR-WIRE`,
`busemann_version_measurable_provider` from `KM-PROVE-RT-B-MEAS-WIRE`, and
`tuple_path_law_eq_of_green_law` from `KM-PROVE-RT-TUPLE-EVOL`. -/
theorem ergodic_tuple_classification_provider_of_deps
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
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) :
    ∃ hm : Measurable B, ∃ hdom : ∀ lam : Fin n → ℝ, MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let Q lam := densityPathLaw A.probability B lam hm (hdom lam)
    (∀ lam : Fin n → ℝ, ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    ∃ S : QuotientEvolution Ω,
      IsSols Z S ∧
      ∀ ν : Measure (RadonTuple n), IsProbabilityMeasure ν →
        is_ergodic_tuple_initial A.probability S ν →
        (∀ i : Fin n, ν {q | q i = cemeteryClass} = 0) →
        ν (continuousTupleClasses n) = 1 ∧
        ∃ am ap : Fin n → ℝ,
          (∀ i, am i ≤ ap i) ∧
          (∀ᵐ q ∂ν, ∀ i, has_class_log_slopes (q i) (am i) (ap i)) ∧
          ((∀ i, am i ≠ -ap i ∨ am i = 0 ∧ ap i = 0) →
            (∀ i, am i = ap i) ∧ ν = densityClassLaw (Q am) 0) := by
  -- Choose the canonical fields and couple both readouts by a single projection.
  let M := A.sheModel Z hZ
  let : IsProbabilityMeasure A.probability := M.isProbability
  let : A.probability.IsComplete := M.complete
  obtain ⟨ι, P, W₀, hW₀, hrecall, Z₀, hZ₀, B₀, hB₀⟩ :=
    exists_canonical_classification_inputs
  obtain ⟨π, hπ, _, hpair⟩ := h_canonical_pair_ae A.probability A.noise
    M.whiteNoise Z hZ B hB ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  change MeasurePreserving (β := NullMeasurableSpace HDual P.1) π
    A.probability (completedMeasure P.1) at hπ
  have hZπ : Z =ᵐ[A.probability] Z₀ ∘ π := hpair.mono fun _ h => h.1
  have hBπ : B =ᵐ[A.probability] B₀ ∘ π := hpair.mono fun _ h => h.2
  obtain ⟨hm, _⟩ := h_busemann_version_measurable_provider A Z hZ B hB
  -- Pull each full canonical tuple domain back and use completeness for measurability.
  have hcanonicalDomain (lam : Fin n → ℝ) :=
    original_busemann_tuple_domain_event ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ lam
  have hfull (lam : Fin n → ℝ) :
      ∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam := by
    filter_upwards [hBπ, hπ.quasiMeasurePreserving.ae (hcanonicalDomain lam).2] with ω hBω hω
    exact hBω.symm ▸ hω
  have hdom (lam : Fin n → ℝ) :
      MeasurableSet {ω | B ω ∈ busemannTupleDomain lam} := by
    have hnull : A.probability {ω | B ω ∉ busemannTupleDomain lam} = 0 := ae_iff.mp (hfull lam)
    simpa only [Set.compl_ofPred, not_not] using (measurableSet_of_null hnull).compl
  -- Read the same restricted density path law on the two spaces.
  have hdensity (lam : Fin n → ℝ) :
      densityPathLaw A.probability B lam hm (hdom lam) = busemannTuplePathLaw P.1 B₀ lam :=
    density_path_law_eq_of_comp (Ω' := NullMeasurableSpace HDual P.1)
      hπ hBπ lam hm hB₀.1 (hdom lam) (hcanonicalDomain lam).1
  -- The Green readouts on the completed canonical space and the ambient space have one law.
  have hZ₀m : Measurable (α := NullMeasurableSpace HDual P.1) Z₀ :=
    (GreensCDRP.isNormalizedGreenField_completion hZ₀).1
  have hgreen : IdentDistrib (β := NullMeasurableSpace HDual P.1) Z Z₀
      A.probability (completedMeasure P.1) := by
    refine ⟨hZ.1.aemeasurable, hZ₀m.aemeasurable, ?_⟩
    exact (Measure.map_congr hZπ).trans
      ((Measure.map_map hZ₀m hπ.measurable).symm.trans
        (congrArg (Measure.map (α := NullMeasurableSpace HDual P.1) Z₀) hπ.map_eq))
  -- Choose the ambient evolution and take the canonical evolution from classification.
  obtain ⟨S, hgraph, hmeas, _⟩ := exists_measurable_quotient_evolution_provider M
  have hS : IsSols Z S := ⟨hgraph, hmeas⟩
  obtain ⟨S₀, hgraph₀, hmeas₀, hclass₀⟩ :=
    KPZErgodicity.ergodic_tuple_classification_provider ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ n
  have hS₀ : IsSols (Ω := NullMeasurableSpace HDual P.1) Z₀ S₀ := ⟨hgraph₀, hmeas₀⟩
  refine ⟨hm, hdom, hfull, S, hS, ?_⟩
  intro ν hν hνerg hcemetery
  let : IsProbabilityMeasure ν := hν
  -- Transport the stationary ergodic path witness for the original initial law.
  have hpath := h_tuple_path_law_eq_of_green_law (Ω' := NullMeasurableSpace HDual P.1)
    A.probability (completedMeasure P.1) ν hgreen hS hS₀
  have hνerg₀ := ergodic_tuple_initial_of_path_law_eq (Ω' := NullMeasurableSpace HDual P.1)
    A.probability (completedMeasure P.1) ν S S₀ hpath hνerg
  -- Apply the canonical classification, retaining all the noncemetery conditions.
  obtain ⟨hcontinuous, am, ap, hle, hslopes, hidentify⟩ := hclass₀ ν hν hνerg₀ hcemetery
  refine ⟨hcontinuous, am, ap, hle, hslopes, ?_⟩
  intro hsign
  obtain ⟨hequal, hlaw⟩ := hidentify hsign
  -- Read the time-zero class law of the common density path at the resulting slopes.
  refine ⟨hequal, hlaw.trans ?_⟩
  exact congrArg (fun Q => densityClassLaw Q 0) (hdensity am).symm

end KPZErgodicity.RealizationTransfer.Proofs

end
