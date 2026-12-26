module

public import PathLaws.Frozen.KS.ProjectedFeller.ForwardTransitionLaw
import PathLaws.Frozen.KS.ProjectedFeller.SampleHasEvolution
import PathLaws.Frozen.KS.GreenSymmetries.ContinuousGreenShiftIdentDistrib
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

private theorem rationalEvaluations_embedding (N : ℕ) :
    MeasurableEmbedding (fun (f : HeightTuple N) (i : Fin N) (q : ℚ) => (f i).1 (q : ℝ)) := by
  apply Continuous.measurableEmbedding
  · exact continuous_pi fun i => continuous_pi fun q =>
      (continuous_height_eval (q : ℝ)).comp (continuous_apply i)
  · intro f k h
    funext i
    apply Subtype.ext
    exact (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).equalizer
      (f i).2.1 (k i).2.1 (funext fun q => congrFun (congrFun h i) q)

private theorem evolve_identDistrib_time_shift
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NormalizedGreenField Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (f : HeightTuple N) (s t : ℝ) (hst : s < t) :
    IdentDistrib (fun ω => evolve ω ⟨(s, t), hst.le⟩ f)
      (fun ω => evolve ω ⟨(0, t - s), (sub_pos.mpr hst).le⟩ f)
      (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z))
      (regularSampleLaw P Z W hW hZ : Measure (physicalSamples P Z)) := by
  let S := physicalSamples P Z
  let ν := (regularSampleLaw P Z W hW hZ : Measure S)
  let coe : S → Ω := Subtype.val
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  -- Restricting to the regular samples removes a null set, so the Green law is unchanged.
  have hfull : P S = 1 := by
    have hν : ν univ = 1 := (regularSampleLaw P Z W hW hZ).prop.measure_univ
    rwa [show ν = P.comap coe from rfl, comap_subtype_coe_apply hS,
      image_univ, Subtype.range_coe] at hν
  have hcoe : ν.map coe = P := by
    change (P.comap coe).map coe = P
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem]
    exact (mem_ae_iff_prob_eq_one hS).mpr hfull
  let A : Ω → ContinuousGreen := fun ω => shiftedGreen (Z ω) s 0
  let B : Ω → ContinuousGreen := fun ω => continuousGreen (Z ω)
  have hshift : IdentDistrib A B P P := continuousGreen_shift_identDistrib P W hW Z hZ s 0
  have hA : AEMeasurable A (ν.map coe) := hcoe.symm ▸ hshift.aemeasurable_fst
  have hB : AEMeasurable B (ν.map coe) := hcoe.symm ▸ hshift.aemeasurable_snd
  have hgreen : IdentDistrib (A ∘ coe) (B ∘ coe) ν ν := by
    refine ⟨hA.comp_measurable measurable_subtype_coe,
      hB.comp_measurable measurable_subtype_coe, ?_⟩
    rw [← hA.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable,
      ← hB.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable, hcoe]
    exact hshift.map_eq
  -- Read all rational spatial evaluations and all coordinates from one Green field.
  have hgap : 0 < t - s := sub_pos.mpr hst
  let integrand (k : ContinuousGreen) (i : Fin N) (q : ℚ) (y : ℝ) :=
    k ⟨(0, y, t - s, (q : ℝ)), hgap⟩ * Real.exp ((f i).1 y)
  let G : Set ContinuousGreen :=
    {k | ∀ i q, Integrable (integrand k i q) ∧ 0 < ∫ y, integrand k i q y}
  have hm (i : Fin N) (q : ℚ) :
      StronglyMeasurable (fun p : ContinuousGreen × ℝ => integrand p.1 i q p.2) := by
    let : LocallyCompactSpace ↥strictTimeOrderedQuadruples :=
      (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
        continuous_snd.snd.fst).locallyCompactSpace
    have hc : Continuous (fun p : ContinuousGreen × ℝ => integrand p.1 i q p.2) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_const.prodMk (continuous_snd.prodMk
          (continuous_const.prodMk continuous_const))).subtype_mk _))).mul
        (Real.continuous_exp.comp ((f i).2.1.comp continuous_snd))
    exact hc.measurable.stronglyMeasurable
  -- Countably many spatial evaluations give a measurable convolution domain.
  have hG : MeasurableSet G := by
    have heq : G = ⋂ (i : Fin N), ⋂ (q : ℚ),
        {k | Integrable (integrand k i q) ∧ 0 < ∫ y, integrand k i q y} := by
      ext k
      simp only [G, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
      (measurableSet_integrable (hm i q)).inter
        (measurableSet_lt measurable_const ((hm i q).integral_prod_right' (ν := volume)).measurable)
  let read : G → Fin N → ℚ → ℝ := fun k i q => Real.log (∫ y, integrand k.1 i q y)
  have hread : Measurable read := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro q
    exact (Real.measurable_log.comp ((hm i q).integral_prod_right' (ν := volume)).measurable).comp
      measurable_subtype_coe
  -- On a regular sample the physical convolution is integrable and positive,
  -- and its logarithm evaluates the height profile.
  have hformula (ω : S) (k : ContinuousGreen) (a b : ℝ) (hab : a < b)
      (hk : ∀ (q : ℚ) (y : ℝ), k ⟨(0, y, t - s, (q : ℝ)), hgap⟩ =
        physicalGreen (Z ω.1) b (q : ℝ) a y hab) :
      ∀ (i : Fin N) (q : ℚ), Integrable (integrand k i q) ∧
        0 < (∫ y, integrand k i q y) ∧
        (evolve ω ⟨(a, b), hab.le⟩ f i).1 (q : ℝ) = Real.log (∫ y, integrand k i q y) := by
    intro i q
    obtain ⟨H, hH, _⟩ := sample_has_evolution ω
    have hc := hH.2.1 (f i) a b hab (q : ℝ)
    have heq : integrand k i q = fun y =>
        physicalGreen (Z ω.1) b (q : ℝ) a y hab * Real.exp ((f i).1 y) :=
      funext fun y => congrArg (· * Real.exp ((f i).1 y)) (hk q y)
    rw [heq]
    exact ⟨hc.1, hc.2.1, by simp only [evolve, physicalEvolution, dite_eq_left hab]⟩
  -- The shift sends the zero-start convolution to the convolution from s to t.
  have hleft (ω : S) := hformula ω (A (coe ω)) s t hst (by
    intro q y
    change continuousGreen (Z ω.1) ⟨(0 + s, y + 0, t - s + s, (q : ℝ) + 0), _⟩ =
      continuousGreen (Z ω.1) ⟨(s, y, t, (q : ℝ)), hst⟩
    refine congrArg (continuousGreen (Z ω.1)) (Subtype.ext ?_)
    simp only [zero_add, add_zero, sub_add_cancel])
  have hright (ω : S) := hformula ω (B (coe ω)) 0 (t - s) hgap (fun _ _ => rfl)
  -- Lift the field law to the measurable set on which the readout is defined.
  let A' (ω : S) : G :=
    ⟨A (coe ω), fun i q => ⟨(hleft ω i q).1, (hleft ω i q).2.1⟩⟩
  let B' (ω : S) : G :=
    ⟨B (coe ω), fun i q => ⟨(hright ω i q).1, (hright ω i q).2.1⟩⟩
  have hsub := MeasurableEmbedding.subtype_coe hG
  have hmA : AEMeasurable A' ν := hsub.aemeasurable_comp_iff.mp hgreen.aemeasurable_fst
  have hmB : AEMeasurable B' ν := hsub.aemeasurable_comp_iff.mp hgreen.aemeasurable_snd
  have hlift : IdentDistrib A' B' ν ν := by
    refine ⟨hmA, hmB, hsub.map_injective ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hsub.measurable.aemeasurable hmA,
      AEMeasurable.map_map_of_aemeasurable hsub.measurable.aemeasurable hmB]
    exact hgreen.map_eq
  have heval : IdentDistrib (fun ω => read (A' ω)) (fun ω => read (B' ω)) ν ν :=
    hlift.comp hread
  rw [show (fun ω => read (A' ω)) =
      (fun ω i (q : ℚ) => (evolve ω ⟨(s, t), hst.le⟩ f i).1 (q : ℝ)) from
        funext fun ω => funext fun i => funext fun q => (hleft ω i q).2.2.symm,
    show (fun ω => read (B' ω)) =
      (fun ω i (q : ℚ) => (evolve ω ⟨(0, t - s), hgap.le⟩ f i).1 (q : ℝ)) from
        funext fun ω => funext fun i => funext fun q => (hright ω i q).2.2.symm] at heval
  -- Rational evaluations separate continuous heights and recover the joint Borel law.
  have he := rationalEvaluations_embedding N
  have hm₁ := he.aemeasurable_comp_iff.mp heval.aemeasurable_fst
  have hm₂ := he.aemeasurable_comp_iff.mp heval.aemeasurable_snd
  refine ⟨hm₁, hm₂, he.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hm₁,
    AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hm₂]
  exact heval.map_eq

/-- The time-homogeneity step supplied for Proposition 2.1(i) (`prop:projected-feller`):
the projected slab transition depends on elapsed time by the sealed Green shift law
`eq:Z_shift` and the temporal invariance invoked in `prop:spatially-homog-convergence`. -/
theorem slabTransitionLaw_eq_forwardTransitionLaw
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (D : Submodule ℝ (Fin N → ℝ))
    (g : HeightTuple N → Fin N → ℝ) (hD : ∀ f, g f ∈ D)
    (hg : ∀ f c, c ∈ D → g (shift f c) = g f + c) (P : Measure Ω)
    (Z : NormalizedGreenField Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (hZ : IsNormalizedGreenField P W Z) (hgc : Continuous g)
    (s t : ℝ) (hst : s ≤ t) (f : State g) :
    slabTransitionLaw D g hD hg P Z W hW hZ hgc ⟨(s, t), hst⟩ f =
      forwardTransitionLaw D g hD hg P Z W hW hZ hgc ⟨t - s, sub_nonneg.mpr hst⟩ f := by
  rcases hst.lt_or_eq with hs | rfl
  · -- The same measurable projection acts on both copies of the joint height law.
    have hproject : Measurable (projectState D g hD hg) := by
      apply Measurable.subtype_mk
      apply (rationalEvaluations_embedding N).measurable_comp_iff.mp
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro q
      exact ((continuous_height_eval (q : ℝ)).measurable.comp (measurable_pi_apply i)).add
        (((measurable_pi_apply i).comp hgc.measurable).neg)
    exact ((evolve_identDistrib_time_shift P Z W hW hZ f.1 s t hs).comp hproject).map_eq
  · -- The diagonal clause returns the initial tuple for either choice of time origin.
    have hzero : (⟨s - s, sub_nonneg.mpr (le_rfl : s ≤ s)⟩ : ℝ≥0) = 0 :=
      Subtype.ext (sub_self s)
    rw [hzero]
    unfold forwardTransitionLaw slabTransitionLaw
    congr 1
    funext ω
    change projectState D g hD hg (evolve ω ⟨(s, s), le_rfl⟩ f.1) =
      projectState D g hD hg (evolve ω ⟨(0, 0), le_rfl⟩ f.1)
    apply congrArg (projectState D g hD hg)
    funext i
    simp only [evolve, physicalEvolution, lt_irrefl, dite_false]

end PathLaws.KS.ProjectedFeller

end
