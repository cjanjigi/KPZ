module

public import KPZErgodicity.Main.Green.StationaryStatePath
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.Main.HeightClassification.IsErgodicHeightInitial
public import KPZErgodicity.Frozen.Main.HeightClassification.HasHeightSlopes
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZErgodicity.Main.Provider.ScalarClassification.ErgodicScalarClassification

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped Topology ENNReal NNReal
universe u

/-- `sec:KPZer`, `thm:unique.ii`: the singleton quotient image of an ergodic
state path is ergodic for the same measurable quotient evolution. -/
theorem ergodic_singleton_class_of_state
    {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hmeas : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_ergodic_initial M P) :
    is_ergodic_tuple_initial M.probability S
      (singletonClassLaw (P.map continuousStateClass)) := by
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  obtain ⟨R, hR, hshift, hforward, herg⟩ := hP.2
  let := hR
  let e : State → RadonTuple 1 := fun x _ => continuousStateClass x
  have he : Measurable e := Measurable.of_eval fun _ => continuous_continuousStateClass.measurable
  let F : (ℝ → State) → (ℝ → RadonTuple 1) := fun p t => e (p t)
  have hF : Measurable F := Measurable.of_eval fun t => he.comp (measurable_pi_apply t)
  let V : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t
  have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  let C : (Set.Ici (0 : ℝ) → State) → (ℝ≥0 → RadonTuple 1) := fun p t => e (p ⟨t, t.2⟩)
  have hC : Measurable C := Measurable.of_eval fun t => he.comp (measurable_pi_apply _)
  let U : Sample M × State → (Set.Ici (0 : ℝ) → State) :=
    fun z t => sols M 0 t z.1 z.2
  have hU : Measurable U := Measurable.of_eval (((readouts_measurable_provider M).1 0).2)
  let B : Sample M × State → Ω × RadonTuple 1 := Prod.map Subtype.val e
  have hB : Measurable B := measurable_subtype_coe.prodMap he
  let A : Ω × RadonTuple 1 → (ℝ≥0 → RadonTuple 1) :=
    fun z t => tupleEvolution S z.1 ⟨(0, t), t.2⟩ z.2
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro i
    exact (hmeas ⟨(0, t), t.2⟩).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  -- The continuous-slice identity holds for the same sample, state, and quotient evolution.
  have hpoint : C ∘ U = A ∘ B := by
    funext z t i
    exact ((hgraph z.1.1 ⟨(0, t), t.2⟩ (continuousStateClass z.2) _).mp
      ((continuous_slice_evolution_provider M z.1 0 ⟨t, t.2⟩ z.2 _).mpr rfl)).symm
  have htransport : Measure.map B ((sampleProbability M).prod P) =
      M.probability.prod (singletonClassLaw (P.map continuousStateClass)) := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe he,
      (sample_probability_provider M).2.2.1]
    congr 1
    unfold singletonClassLaw
    rw [Measure.map_map (show Measurable (fun q : AppendixD.RadonQuotient => fun _ : Fin 1 => q) from Measurable.of_eval fun _ => measurable_id) continuous_continuousStateClass.measurable]
    rfl
  refine ⟨R.map F, inferInstance, ?_, ?_, ?_⟩
  · -- Time translation commutes with the coordinatewise image.
    intro r
    have hs : Measurable (tupleTimeShift r : (ℝ → RadonTuple 1) → (ℝ → RadonTuple 1)) :=
      Measurable.of_eval fun t => measurable_pi_apply (t + r)
    have ht : Measurable (stateShift r) := Measurable.of_eval fun t => measurable_pi_apply (t + r)
    rw [Measure.map_map hs hF]
    change Measure.map (F ∘ stateShift r) R = Measure.map F R
    rw [← Measure.map_map hF ht, hshift r]
  · -- Push forward the entire forward state path and independent initial law.
    change Measure.map (fun p : ℝ → RadonTuple 1 => fun t : ℝ≥0 => p t) (R.map F) = Measure.map A _
    have hrestrict : Measurable (fun p : ℝ → RadonTuple 1 => fun t : ℝ≥0 => p t) :=
      Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    rw [Measure.map_map hrestrict hF]
    change Measure.map (C ∘ V) R = _
    rw [← Measure.map_map hC hV, hforward, forwardStateLaw, Measure.map_map hC hU,
      hpoint, ← Measure.map_map hA hB, htransport]
  · -- An invariant event pulls back to an invariant state-path event.
    intro D hD hDinvariant
    have hinv : ∀ r : ℝ, ∀ᵐ (p : ℝ → State) ∂ R, (stateShift r p ∈ F ⁻¹' D ↔ p ∈ F ⁻¹' D) := by
      intro r
      have hs : Measurable (tupleTimeShift r : (ℝ → RadonTuple 1) → (ℝ → RadonTuple 1)) :=
        Measurable.of_eval fun t => measurable_pi_apply (t + r)
      have h := (ae_map_iff hF.aemeasurable ((hD.preimage hs).iff hD)).mp (hDinvariant r)
      exact h
    have hzero := herg (F ⁻¹' D) (hD.preimage hF) hinv
    rw [Measure.map_apply hF hD]
    exact hzero

set_option linter.unusedVariables false in
/-- `thm:KPZunique`, conditional on `ergodic_scalar_classification` from
`KM-PROVE-MAIN-SCALAR-CLASS`: classification transfers through exp and log. -/
theorem ergodic_height_classification_provider_of_deps
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hν : is_ergodic_height_initial M ν)
    (h_ergodic_scalar_classification :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
        (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q),
      ∃ S : QuotientEvolution Ω,
        (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
        (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
        ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
          is_ergodic_tuple_initial M.probability S (singletonClassLaw ν) →
          ν = Measure.dirac cemeteryClass ∨
            (ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
              (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
              ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
                am = ap ∧ ν = brownianClassLaw Q am))) :
    ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ h ∂ν, has_height_slopes h am ap) ∧
      ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
        am = ap ∧ ν = brownianHeightLaw Q am) := by
  let hexp := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1.measurable
  let hlog := exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable
  let hc := continuous_continuousStateClass.measurable
  let P := ν.map expHeightState
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hexp.aemeasurable).2 inferInstance
  let T := P.map continuousStateClass
  let : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  obtain ⟨S, hgraph, hmeas, hclass⟩ := h_ergodic_scalar_classification M Q hQ
  have herg : is_ergodic_tuple_initial M.probability S (singletonClassLaw T) :=
    ergodic_singleton_class_of_state M S hgraph hmeas P hν
  have hrange : T continuousClasses = 1 := by
    rw [show T = P.map continuousStateClass from rfl,
      Measure.map_apply hc radon_state_spaces_borel_provider.2.2.1]
    have : continuousStateClass ⁻¹' continuousClasses = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact ⟨x, rfl⟩
    rw [this, measure_univ]
  have hne : T ≠ Measure.dirac cemeteryClass := by
    intro heq
    rw [heq, Measure.dirac_apply' cemeteryClass radon_state_spaces_borel_provider.2.2.1] at hrange
    have hn : cemeteryClass ∉ continuousClasses := by
      rintro ⟨f, hf⟩
      exact continuousStateClass_ne_cemeteryClass f hf
    rw [Set.indicator_of_notMem hn] at hrange
    exact zero_ne_one hrange
  obtain ⟨_, am, ap, hab, hslopes, hidentify⟩ := (hclass T inferInstance herg).resolve_left hne
  refine ⟨am, ap, hab, ?_, ?_⟩
  · -- The class slope statement applies to the exponential of each representative.
    have hs := ae_of_ae_map hc.aemeasurable hslopes
    have hs' := ae_of_ae_map hexp.aemeasurable hs
    filter_upwards [hs'] with h hh
    intro f hf
    have hnorm : normalize (expHeightProfile f) = expHeightState h := by
      have he := congrArg expHeightState hf
      change expHeightState (logDensityState (normalize (expHeightProfile f))) = _ at he
      rw [exp_log_homeomorphisms_provider.2.2.2.2.2.1] at he
      exact he
    have ht := hh.2 (expHeightProfile f) (by rw [hnorm])
    simpa only [expHeightProfile, GreensCDRP.expCKPZ, Real.log_exp] using ht
  · -- Injectivity of the continuous-slice embedding identifies the state laws.
    intro hcase
    obtain ⟨heq, hlaw⟩ := hidentify hcase
    refine ⟨heq, ?_⟩
    let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
    let : PolishSpace State := normalized_profile_polish.1
    have hemb : MeasurableEmbedding continuousStateClass :=
      continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
    have hstate : P = brownianStateLaw Q am := hemb.map_injective hlaw
    have hinverse : logDensityState ∘ expHeightState = id :=
      funext exp_log_homeomorphisms_provider.2.2.2.2.1
    calc
      ν = (ν.map expHeightState).map logDensityState := by
        rw [Measure.map_map hlog hexp, hinverse, Measure.map_id]
      _ = brownianHeightLaw Q am := by rw [show ν.map expHeightState = P from rfl, hstate]; rfl

/-- Ergodic height laws have the slope classification of `thm:KPZunique`. -/
theorem ergodic_height_classification_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (ν : Measure HeightState) [IsProbabilityMeasure ν]
    (hν : is_ergodic_height_initial M ν) :
    ∃ am ap : ℝ, am ≤ ap ∧ (∀ᵐ h ∂ν, has_height_slopes h am ap) ∧
      ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
        am = ap ∧ ν = brownianHeightLaw Q am) := by
  exact ergodic_height_classification_provider_of_deps M Q hQ ν hν
    ergodic_scalar_classification_provider

end KPZErgodicity

end
