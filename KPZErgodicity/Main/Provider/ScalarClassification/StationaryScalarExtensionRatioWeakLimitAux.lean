module

public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import Mathlib.Topology.MetricSpace.Polish

/-! Reindexing the sample space for the universe-polymorphic inputs to `bb409`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped Topology ENNReal NNReal

universe u

private theorem scalarULift_down_preserving {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    MeasurePreserving (ULift.down : ULift.{u} Ω → Ω)
      (Measure.map (ULift.up : Ω → ULift.{u} Ω) P) P :=
  ⟨MeasurableEquiv.ulift.measurable, MeasurableEquiv.map_map_symm MeasurableEquiv.ulift⟩

/-- Reindex the samples of the Appendix C model used in `bb409` by a universe lift. -/
noncomputable def scalarULiftModel {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    SHEModel (ULift.{u} Ω) := by
  let e : ULift.{u} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let P := M.probability.map e.symm
  let := M.isProbability
  let : TopologicalSpace Ω := M.topology
  let := M.polish
  have he : MeasurePreserving e P M.probability := ⟨e.measurable, e.map_map_symm⟩
  let θ (a : ℝ) := e.trans ((M.noiseShift a).trans e.symm)
  -- Each noise coordinate and shift is pulled back by the same measurable equivalence.
  refine
    { topology := M.topology.induced e
      polish := e.toEquiv.polishSpace_induced
      borel_le := ?_
      probability := P
      isProbability := inferInstance
      complete := ?_
      noise := fun f ω => M.noise f (e ω)
      whiteNoise := GreensCDRP.isWhiteNoise_comp_measurePreserving he M.whiteNoise
      green := M.green ∘ e
      rnField := GreensCDRP.isNormalizedGreenField_comp_measurePreserving he M.rnField
      noiseShift := θ
      shift_zero := ?_
      shift_add := ?_
      shiftContinuous := ?_
      shiftPreserving := ?_
      noise_covariance := ?_ }
  · rw [borel_comap]
    exact (MeasurableSpace.comap_mono M.borel_le).trans e.measurable.comap_le
  · refine Measure.isComplete_iff.mpr fun A hA => ?_
    have hm : M.probability (e.symm ⁻¹' A) = 0 := by
      rw [← e.symm.map_apply A]
      exact hA
    have hmeas := (M.complete.out _ hm).preimage e.measurable
    rwa [← Set.preimage_comp, e.symm_comp_self, Set.preimage_id] at hmeas
  · intro ω
    apply e.injective
    exact M.shift_zero (e ω)
  · intro a b ω
    apply e.injective
    exact M.shift_add a b (e ω)
  · intro a
    exact (Homeomorph.ulift.symm.continuous.comp
      (M.shiftContinuous a)).comp Homeomorph.ulift.continuous
  · intro a
    exact ((e.symm.measurable.measurePreserving M.probability).comp (M.shiftPreserving a)).comp he
  · intro a f g hfg
    exact he.quasiMeasurePreserving.ae (M.noise_covariance a f g hfg)

private def scalarULift_sampleDown {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (ω : Sample (scalarULiftModel.{u} M)) : Sample M :=
  ⟨ω.1.down, fun S f => ⟨(ω.2 S f).valid, (ω.2 S f).continuous⟩⟩

private theorem scalarULift_sample_preserving {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    MeasurePreserving (scalarULift_sampleDown.{u} M)
      (sampleProbability (scalarULiftModel M)) (sampleProbability M) := by
  let L := scalarULiftModel.{u} M
  let F : Sample L → Sample M := scalarULift_sampleDown M
  have hF : Measurable F := (MeasurableEquiv.ulift.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hF, ?_⟩
  -- Inclusion into the base samples identifies the two conull restricted measures.
  obtain ⟨hreg, _, hM, _⟩ := sample_probability_provider M
  obtain ⟨_, _, hL, _⟩ := sample_probability_provider L
  apply (show MeasurableEmbedding (Subtype.val : Sample M → Ω) from
    MeasurableEmbedding.subtype_coe hreg).map_injective
  change Measure.map (Subtype.val : Sample M → Ω) (Measure.map F (sampleProbability L)) = _
  rw [hM, Measure.map_map measurable_subtype_coe hF]
  change Measure.map ((ULift.down : ULift.{u} Ω → Ω) ∘ (Subtype.val : Sample L → ULift.{u} Ω)) _ = _
  rw [← Measure.map_map measurable_down measurable_subtype_coe, hL]
  exact (scalarULift_down_preserving M.probability).map_eq

private theorem scalarULift_sample_readout {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (μ : Measure State) [IsProbabilityMeasure μ] {A : Type*} [MeasurableSpace A]
    (F : Sample M × State → A) (hF : Measurable F) :
    Measure.map (fun p : Sample (scalarULiftModel.{u} M) × State =>
      F (scalarULift_sampleDown M p.1, p.2)) ((sampleProbability (scalarULiftModel M)).prod μ) =
      Measure.map F ((sampleProbability M).prod μ) := by
  let := (sample_probability_provider (scalarULiftModel.{u} M)).2.1
  let hdown := scalarULift_sample_preserving.{u} M
  -- The initial state coordinate keeps its law under the product reindexing.
  change Measure.map (F ∘ Prod.map _ id) _ = _
  rw [← Measure.map_map hF (hdown.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hdown.measurable measurable_id, hdown.map_eq, Measure.map_id]

/-- The stationary initial-state property used in `bb409` is preserved by reindexing
the samples in the Appendix C marginal and forward state-path laws. -/
theorem scalarULift_ergodicInitial_iff {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (μ : Measure State) [IsProbabilityMeasure μ] :
    is_ergodic_initial (scalarULiftModel.{u} M) μ ↔ is_ergodic_initial M μ := by
  have hlaw (t : ℝ) (ht : 0 ≤ t) :
      Measure.map (fun z => sols (scalarULiftModel.{u} M) 0 ⟨t, ht⟩ z.1 z.2)
        ((sampleProbability (scalarULiftModel M)).prod μ) =
      Measure.map (fun z => sols M 0 ⟨t, ht⟩ z.1 z.2) ((sampleProbability M).prod μ) :=
    scalarULift_sample_readout.{u} M μ _ (((readouts_measurable_provider M).1 0).2 ⟨t, ht⟩)
  have hpath : forwardStateLaw (scalarULiftModel.{u} M) μ = forwardStateLaw M μ :=
    scalarULift_sample_readout.{u} M μ _ (Measurable.of_eval ((readouts_measurable_provider M).1 0).2)
  simp only [is_ergodic_initial, is_invariant_initial, hlaw, hpath]

/-- The same extension satisfies the Appendix C restriction identities in `bb409`
after reindexing each independent sample and keeping the initial state fixed. -/
theorem scalarULift_isExtension_iff {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (μ : Measure State) [IsProbabilityMeasure μ] (η : Measure Gamma) :
    IsExtension (scalarULiftModel.{u} M) μ η ↔ IsExtension M μ η := by
  have hwindow (r : ℝ) : pS (scalarULiftModel.{u} M) μ r = pS M μ r :=
    scalarULift_sample_readout.{u} M μ _ ((readouts_measurable_provider M).1 r).1
  simp only [IsExtension, hwindow]

/-- Apply the stationary quotient lift of `sec:unique` and `Radon509` at its
declared universe, transporting the same measurable quotient flow and its path law. -/
theorem scalar_quotient_lift_from_ulift
    (h_stationary_quotient_lift_continuous : ∀
      {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (S : QuotientEvolution Ω),
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') →
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) →
      ∀ (ν : Measure AppendixD.RadonQuotient) [IsProbabilityMeasure ν],
      is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
      ν ≠ Measure.dirac cemeteryClass →
      ν continuousClasses = 1 ∧
        ∃ μ : Measure AppendixCExtension.State, IsProbabilityMeasure μ ∧
          Measure.map continuousStateClass μ = ν ∧
          AppendixCExtension.is_ergodic_initial M μ)
    {Ω : Type} [MeasurableSpace Ω] (M : SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure AppendixD.RadonQuotient) [IsProbabilityMeasure ν]
    (hν : is_ergodic_tuple_initial M.probability S (singletonClassLaw ν))
    (hne : ν ≠ Measure.dirac cemeteryClass) :
    ν continuousClasses = 1 ∧ ∃ μ : Measure State, IsProbabilityMeasure μ ∧
      Measure.map continuousStateClass μ = ν ∧ is_ergodic_initial M μ := by
  let L := scalarULiftModel.{u} M
  let T : QuotientEvolution (ULift.{u} Ω) := fun ω => S ω.down
  let := M.isProbability
  let := L.isProbability
  let : IsProbabilityMeasure (singletonClassLaw ν) := by
    unfold singletonClassLaw
    infer_instance
  have hdown : MeasurePreserving (ULift.down : ULift.{u} Ω → Ω) L.probability M.probability :=
    scalarULift_down_preserving M.probability
  have hTm (st : ForwardTimes) :
      Measurable (fun p : ULift.{u} Ω × AppendixD.RadonQuotient => T p.1 st p.2) :=
    (hSm st).comp (hdown.measurable.prodMap measurable_id)
  -- The same forward tuple path is read after forgetting the universe lift.
  let A : Ω × RadonTuple 1 → (ℝ≥0 → RadonTuple 1) :=
    fun p t => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2
  have hA : Measurable A := Measurable.of_eval fun t =>
    Measurable.of_eval fun i => (hSm ⟨(0, t), t.2⟩).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hpath : tuplePathLaw L.probability (singletonClassLaw ν) T =
      tuplePathLaw M.probability (singletonClassLaw ν) S := by
    change Measure.map (A ∘ Prod.map (ULift.down : ULift.{u} Ω → Ω) id) _ = _
    rw [← Measure.map_map hA (hdown.measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hdown.measurable measurable_id, hdown.map_eq, Measure.map_id]
    rfl
  have hνL : is_ergodic_tuple_initial L.probability T (singletonClassLaw ν) := by
    simpa only [is_ergodic_tuple_initial, hpath] using hν
  obtain ⟨hcont, μ, hμprob, hμmap, hμ⟩ :=
    h_stationary_quotient_lift_continuous L T (fun ω => hS ω.down) hTm ν hνL hne
  let := hμprob
  exact ⟨hcont, μ, hμprob, hμmap, (scalarULift_ergodicInitial_iff M μ).mp hμ⟩

end KPZErgodicity

end
