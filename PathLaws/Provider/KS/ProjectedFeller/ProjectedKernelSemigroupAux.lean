module

public import PathLaws.Frozen.KS.ProjectedFeller.Kernel
public import KPZErgodicity.Main.Markov.QuotientSlabObservation
import KPZErgodicity.Main.Shape.GreenBoundedGap
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
import PathLaws.Frozen.KS.GeometryEvolution.PhysicalEvolutionCharacterizationOfUnique
import PathLaws.Frozen.KS.ProjectedFeller.PhysicalSamplesProbability
import PathLaws.Frozen.KS.ProjectedFeller.SampleHasEvolution
import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

private theorem continuous_height_as_continuousMap :
    Continuous (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) := by
  apply continuous_iff_le_induced.mpr
  change ckpzTopology ≤ _
  rw [ckpz_topology_eq_inf_compact_open_gaussian_integrals.2]
  exact inf_le_left

private theorem measurable_height_of_evaluations {α : Type*} [MeasurableSpace α]
    {F : α → ↥ckpz} (hF : ∀ x, Measurable (fun a => (F a).1 x)) : Measurable F := by
  have hinj : Function.Injective (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    fun _ _ h => Subtype.ext (funext fun x => congrArg (fun f : C(ℝ, ℝ) => f x) h)
  exact (continuous_height_as_continuousMap.measurableEmbedding hinj).measurable_comp_iff.mp
    (ContinuousMap.measurable_iff_eval.mpr hF)

/-- In the proof of `prop:projected-feller`, the projected logarithmic convolution has a joint
measurable readout of the spatial Green coefficient and initial state, common to all slabs
of a fixed positive duration. -/
theorem exists_projected_evolution_slab_readout
    (D : Submodule ℝ (Fin N → ℝ)) (g : HeightTuple N → Fin N → ℝ)
    (hD : ∀ f, g f ∈ D) (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c)
    (P : Measure Ω) (Z : NormalizedGreenField Ω) (hgc : Continuous g)
    (f₀ : State g) (t : ℝ) (ht : 0 < t) :
    ∃ F : C(ℝ × ℝ, ℝ) × State g → State g, Measurable F ∧
      ∀ (r : ℝ) (ω : physicalSamples P Z) (f : State g),
        projectedEvolution D g hD hg P Z ω ⟨(r, r + t), (lt_add_of_pos_right r ht).le⟩ f.1 =
          F (normalizedGreenTimeSlab (Z ω.1) r (r + t) (lt_add_of_pos_right r ht), f) := by
  let A := (ℝ × physicalSamples P Z) × State g
  let observe : A → C(ℝ × ℝ, ℝ) × State g := fun p =>
    (normalizedGreenTimeSlab (Z p.1.2.1) p.1.1 (p.1.1 + t)
      (lt_add_of_pos_right p.1.1 ht), p.2)
  let H : A → HeightTuple N := fun p =>
    evolve p.1.2 ⟨(p.1.1, p.1.1 + t), (lt_add_of_pos_right p.1.1 ht).le⟩ p.2.1
  let : MeasurableSpace A := MeasurableSpace.comap observe inferInstance
  have hobserve : Measurable observe := comap_measurable _
  have hinitial (i : Fin N) : Measurable (fun p : A => p.2.1 i) :=
    (measurable_pi_apply i).comp
      (measurable_subtype_coe.comp
        ((measurable_snd : Measurable (Prod.snd : C(ℝ × ℝ, ℝ) × State g → State g)).comp
          hobserve))
  -- At each evaluation the integrand reads only the observed slab and initial profile.
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro i
    apply measurable_height_of_evaluations
    intro x
    have hgreen : Measurable (fun p : A × ℝ => (observe p.1).1 (p.2, x)) :=
      continuous_eval.measurable.comp
        ((((measurable_fst : Measurable
          (Prod.fst : C(ℝ × ℝ, ℝ) × State g → C(ℝ × ℝ, ℝ))).comp hobserve).comp
          measurable_fst).prodMk
          (measurable_snd.prodMk measurable_const))
    have hexp : Measurable (fun p : A × ℝ => Real.exp ((p.1.2.1 i).1 p.2)) :=
      Real.measurable_exp.comp (continuous_eval.measurable.comp
        (((continuous_height_as_continuousMap.measurable.comp (hinitial i)).comp
          measurable_fst).prodMk measurable_snd))
    have hheat : Measurable (fun y : ℝ => heat t (x - y)) :=
      measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
    have hlog := Real.measurable_log.comp
      ((((hheat.comp measurable_snd).mul hgreen).mul hexp).stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable
    convert hlog using 1
    funext p
    change (H p i).1 x = Real.log (∫ y, heat t (x - y) * (observe p).1 (y, x) *
      Real.exp ((p.2.1 i).1 y))
    have hp := lt_add_of_pos_right p.1.1 ht
    -- The regular sample certificate supplies integrability and the physical formula.
    have hphysical := (physicalEvolution_characterization_of_unique (Z p.1.2.1)
      (sample_has_evolution p.1.2)).1
    have hslab := hphysical.2.1 (p.2.1 i) p.1.1 (p.1.1 + t) hp x
    rw [show (H p i).1 x = _ from hslab.2.2]
    simp only [physicalGreen, greenFunction, add_sub_cancel_left]
    rfl
  -- Subtract the observable constants, then factor the resulting state through the observation.
  have hprojected : Measurable (fun p => projectState D g hD hg (H p)) := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    apply measurable_height_of_evaluations
    intro x
    exact (((continuous_height_eval x).measurable.comp (measurable_pi_apply i)).comp hH).add
      (((measurable_pi_apply i).comp (hgc.measurable.comp hH)).neg)
  let : Nonempty (State g) := ⟨f₀⟩
  let : PolishSpace (State g) := (isClosed_eq hgc continuous_const).polishSpace
  obtain ⟨F, hF, hfactor⟩ := hprojected.exists_eq_measurable_comp
  exact ⟨F, hF, fun r ω f => congrFun hfactor ((r, ω), f)⟩

private theorem measurable_slab_noiseSigma (P : Measure Ω)
    (W : SpaceTimeNoise Ω) (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (s t : ℝ) (hst : s < t) :
    Measurable[noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.mpr hst)]
      (fun ω => normalizedGreenTimeSlab (Z ω) s t hst) := by
  refine (@ContinuousMap.measurable_iff_eval (ℝ × ℝ) ℝ _ _ _ _ _ _ _ _ Ω
    (noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.mpr hst)) _).mpr fun xy => ?_
  exact measurable_noiseSigma_rnField_apply P W Z hZ s xy.1 t xy.2 1 hst

/-- The spatial Green coefficient observed in `prop:projected-feller` is measurable,
by continuous spatial evaluation of the field in `eq:SHE`. -/
theorem measurable_normalizedGreenTimeSlab (Z : NormalizedGreenField Ω) (hZ : Measurable Z)
    (s t : ℝ) (hst : s < t) :
    Measurable (fun ω => normalizedGreenTimeSlab (Z ω) s t hst) := by
  let : LocallyCompactSpace ↥timeOrderedQuadruples := isClosed_orderedQuad.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro xy
  exact (ContinuousMap.measurable_eval (⟨(s, xy.1, t, xy.2), hst.le⟩, (1 : ℝ))).comp hZ

/-- The full-probability restriction in `prop:projected-feller` preserves the original sample law
under subtype inclusion, by `physicalSamples_probability`. -/
theorem map_regularSampleLaw_subtype (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) :
    (P.comap (Subtype.val : physicalSamples P Z → Ω)).map Subtype.val = P := by
  have hmeas : MeasurableSet (physicalSamples P Z) := (measurableSet_toMeasurable _ _).compl
  rw [map_comap_subtype_coe hmeas]
  apply Measure.restrict_eq_self_of_ae_mem
  let := physicalSamples_probability P Z W hW hZ
  have hmass : P (physicalSamples P Z) = 1 := by
    simpa only [comap_subtype_coe_apply hmeas, Set.image_univ, Subtype.range_coe] using
      (measure_univ : (P.comap (Subtype.val : physicalSamples P Z → Ω)) univ = 1)
  apply ae_iff.mpr
  change P (physicalSamples P Z)ᶜ = 0
  rw [measure_compl hmeas (measure_ne_top _ _), hmass, measure_univ,
    tsub_self]

/-- Adjacent Green observations are independent on the regular-sample law of
`prop:projected-feller`, by `indep_noiseSigma_noiseSigma_top`. -/
theorem indep_slabs_regularSampleLaw (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (r s t : ℝ) (hrs : r < s) (hst : s < t) :
    IndepFun
      (fun ω : physicalSamples P Z => normalizedGreenTimeSlab (Z ω.1) r s hrs)
      (fun ω : physicalSamples P Z => normalizedGreenTimeSlab (Z ω.1) s t hst)
      (P.comap (Subtype.val : physicalSamples P Z → Ω)) := by
  let μ := P.comap (Subtype.val : physicalSamples P Z → Ω)
  let : IsProbabilityMeasure μ := physicalSamples_probability P Z W hW hZ
  let X := fun ω => normalizedGreenTimeSlab (Z ω) r s hrs
  let Y := fun ω => normalizedGreenTimeSlab (Z ω) s t hst
  have hX : Measurable X := measurable_normalizedGreenTimeSlab Z hZ.1 r s hrs
  have hY : Measurable Y := measurable_normalizedGreenTimeSlab Z hZ.1 s t hst
  -- Adjacent time bands are independent. Restrict the future half-line to the second slab.
  have hind := indep_of_indep_of_le_right
    (indep_noiseSigma_noiseSigma_top P W hW (r : EReal) s (EReal.coe_lt_coe_iff.mpr hrs))
    (noiseSigma_mono P W (EReal.coe_lt_coe_iff.mpr hst) (EReal.coe_lt_top s) le_rfl le_top)
  have hXY : IndepFun X Y P := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le hind (measurable_slab_noiseSigma P W Z hZ r s hrs).comap_le
      (measurable_slab_noiseSigma P W Z hZ s t hst).comap_le)
  -- The joint law and both marginals agree after passing to the full-measure subtype.
  change IndepFun (X ∘ Subtype.val) (Y ∘ Subtype.val) μ
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hX.comp measurable_subtype_coe).aemeasurable
    (hY.comp measurable_subtype_coe).aemeasurable).mpr
  rw [show (fun ω : physicalSamples P Z => ((X ∘ Subtype.val) ω, (Y ∘ Subtype.val) ω)) =
      (fun ω => (X ω, Y ω)) ∘ Subtype.val from rfl,
    ← Measure.map_map (hX.prodMk hY) measurable_subtype_coe,
    ← Measure.map_map hX measurable_subtype_coe, ← Measure.map_map hY measurable_subtype_coe]
  rw [show μ.map Subtype.val = P from map_regularSampleLaw_subtype P W hW Z hZ]
  exact hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-- In `prop:projected-feller` the spatial slab law depends only on the duration.
This uses `normalizedGreenField_timeShift_identDistrib` and the full-probability sample law. -/
theorem regularSampleLaw_slab_timeShift (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (r t : ℝ) (ht : 0 < t) :
    let μ := P.comap (Subtype.val : physicalSamples P Z → Ω)
    μ.map (fun ω => normalizedGreenTimeSlab (Z ω.1) r (r + t) (lt_add_of_pos_right r ht)) =
      μ.map (fun ω => normalizedGreenTimeSlab (Z ω.1) 0 t ht) := by
  dsimp only
  let X := fun ω => normalizedGreenTimeSlab (Z ω) r (r + t) (lt_add_of_pos_right r ht)
  let Y := fun ω => normalizedGreenTimeSlab (Z ω) 0 t ht
  change Measure.map (X ∘ Subtype.val) _ = Measure.map (Y ∘ Subtype.val) _
  rw [← Measure.map_map (measurable_normalizedGreenTimeSlab Z hZ.1 _ _ _) measurable_subtype_coe,
    ← Measure.map_map (measurable_normalizedGreenTimeSlab Z hZ.1 _ _ _) measurable_subtype_coe,
    map_regularSampleLaw_subtype P W hW Z hZ]
  -- Read the same continuous spatial slice from the translated and original field.
  let read : NormalizedGreenFunction → C(ℝ × ℝ, ℝ) :=
    fun z => normalizedGreenTimeSlab z 0 t ht
  have hread : Measurable read := measurable_normalizedGreenTimeSlab id measurable_id 0 t ht
  have hlaw := (normalizedGreenField_timeShift_identDistrib P W hW Z hZ r).comp hread
  have heq : X = read ∘ (fun ω => (Z ω).comp (greenTimeShift r)) := by
    funext ω
    ext xy
    simp only [X, read, Function.comp_apply, normalizedGreenTimeSlab, greenTimeShift,
      ContinuousMap.coe_mk, ContinuousMap.comp_apply, normalizedGreen, zero_add, add_comm t r]
  change P.map X = P.map Y
  rw [heq]
  exact hlaw.map_eq

end PathLaws.KS.ProjectedFeller
end
