module

public import KPZErgodicity.Frozen.Main.SpeedMixture.GenericSpeedLaw
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedEventsTailMeasurable
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericPolymerFiniteSpeed

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology
universe u

-- The tail σ-algebra is contained in the path Borel σ-algebra.
private theorem genericPathTail_le_borel :
    genericPathTail ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := by
  have hpast : genericPathPast (-1) ≤ (inferInstance : MeasurableSpace C(ℝ, ℝ)) := by
    apply Measurable.comap_le
    exact Measurable.of_eval fun u => ContinuousMap.measurable_eval u.1
  exact (iInf_le _ (⟨-1, by norm_num⟩ : {r : ℝ // r < 0})).trans hpast

-- The tail upper-speed events give every finite closed threshold.
private theorem measurable_genericSpeedLimsup : Measurable genericSpeedLimsup := by
  apply measurable_of_Iic
  intro a
  induction a using EReal.rec with
  | bot =>
    have h : genericSpeedLimsup ⁻¹' Set.Iic (⊥ : EReal) =
        ⋂ n : ℕ, genericUpperSpeedEvent (n : ℝ) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, genericUpperSpeedEvent,
        Set.mem_ofPred_eq, le_bot_iff]
      constructor
      · intro h n
        rw [h]
        exact bot_le
      · intro h
        by_contra hx
        have hb : (⊥ : EReal) < genericSpeedLimsup X := bot_lt_iff_ne_bot.mpr hx
        obtain ⟨r, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hb
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        have hn' : (-(n : ℝ) : EReal) < (r : EReal) := by
          rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
          linarith
        exact (not_lt_of_ge (h n)) (hn'.trans hr.2)
    rw [h]
    exact MeasurableSet.iInter fun n => genericPathTail_le_borel _
      (generic_speed_events_tail_measurable_provider (n : ℝ)).2
  | coe a =>
    have h := genericPathTail_le_borel _ (generic_speed_events_tail_measurable_provider (-a)).2
    change MeasurableSet {X : C(ℝ, ℝ) | genericSpeedLimsup X ≤ (a : EReal)}
    simpa [genericUpperSpeedEvent] using h
  | top =>
    simp


-- The lower-speed tail events similarly determine the liminf.
private theorem measurable_genericSpeedLiminf : Measurable genericSpeedLiminf := by
  apply measurable_of_Ici
  intro a
  induction a using EReal.rec with
  | bot => simp
  | coe a =>
    have h := genericPathTail_le_borel _ (generic_speed_events_tail_measurable_provider (-a)).1
    change MeasurableSet {X : C(ℝ, ℝ) | (a : EReal) ≤ genericSpeedLiminf X}
    simpa [genericLowerSpeedEvent] using h
  | top =>
    have h : genericSpeedLiminf ⁻¹' Set.Ici (⊤ : EReal) =
        ⋂ n : ℕ, genericLowerSpeedEvent (-(n : ℝ)) := by
      ext X
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter, genericLowerSpeedEvent,
        Set.mem_ofPred_eq, top_le_iff, EReal.coe_neg, neg_neg]
      constructor
      · intro h n
        rw [h]
        exact le_top
      · intro h
        by_contra hx
        have hb : genericSpeedLiminf X < (⊤ : EReal) := lt_top_iff_ne_top.mpr hx
        obtain ⟨r, hr⟩ := EReal.lt_iff_exists_real_btwn.mp hb
        obtain ⟨n, hn⟩ := exists_nat_gt r
        have hn' : (r : EReal) < ((n : ℝ) : EReal) := by
          exact_mod_cast hn
        exact (not_lt_of_ge (h n)) (hr.1.trans hn')
    rw [h]
    exact MeasurableSet.iInter fun n => genericPathTail_le_borel _
      (generic_speed_events_tail_measurable_provider (-(n : ℝ))).1


-- The time filter sees arbitrarily remote negative times.
private theorem backward_time_neBot : (backwardPolymerTimeFilter 0).NeBot := by
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨b, hb⟩ := mem_atBot_sets.mp hs
  refine ⟨⟨min b (-1), ?_, ?_⟩, hb _ (min_le_left _ _)⟩ <;> linarith [min_le_right b (-1)]

-- Finite realizability is exactly equality of the finite liminf and limsup.
private theorem measurableSet_finite_realized_speed :
    MeasurableSet {X : C(ℝ, ℝ) | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} := by
  let _ : (backwardPolymerTimeFilter 0).NeBot := backward_time_neBot
  have heq : {X : C(ℝ, ℝ) | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} =
      {X | genericSpeedLiminf X = genericSpeedLimsup X ∧
        genericSpeedLimsup X ∈ Set.range Real.toEReal} := by
    ext X
    constructor
    · rintro ⟨v, hv⟩
      have hi : genericSpeedLiminf X = (v : EReal) := hv.liminf_eq
      have hs : genericSpeedLimsup X = (v : EReal) := hv.limsup_eq
      exact ⟨hi.trans hs.symm, ⟨v, hs.symm⟩⟩
    · rintro ⟨he, ⟨v, hv⟩⟩
      refine ⟨v, ?_⟩
      apply tendsto_of_liminf_eq_limsup
      · exact he.trans hv.symm
      · exact hv.symm
      · exact isBoundedUnder_of ⟨⊤, fun _ => le_top⟩
      · exact isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩
  rw [heq]
  exact (measurableSet_eq_fun measurable_genericSpeedLiminf measurable_genericSpeedLimsup).inter
    (EReal.measurableEmbedding_coe.measurableSet_range.preimage measurable_genericSpeedLimsup)

set_option linter.unusedVariables false in
/-- The real speed law in `lm:bb555`, assuming `generic_polymer_finite_speed_provider`
from `KM-PROVE-MAIN-FINITE-SPEED`. -/
theorem generic_speed_law_properties_provider_of_deps
    (h_generic_polymer_finite_speed_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
      (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
      (hP : AppendixCExtension.is_ergodic_initial M P)
      (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
            {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q → ∀ t x : ℝ,
        AEMeasurable (fun X => -genericSpeedLimsup X)
          (genericWholeLaw t (Q t x)).toMeasure ∧
        (∀ᵐ X ∂(genericWholeLaw t (Q t x)).toMeasure,
          ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
            -genericSpeedLimsup X = (-v : ℝ)) ∧
        genericSpeedPushforward t (Q t x) {⊥, ⊤} = 0 ∧
        IsProbabilityMeasure (genericSpeedLaw t (Q t x)) := by
  -- Use the same full-measure environment event as finite speed.
  obtain ⟨E, hE, hνE, hfinite⟩ := h_generic_polymer_finite_speed_provider M P hP ν hν
  refine ⟨E, hE, hνE, ?_⟩
  intro γ hγ Q hQ t x
  let μ := (genericWholeLaw t (Q t x)).toMeasure
  have hmeas : Measurable (fun X => -genericSpeedLimsup X) := measurable_genericSpeedLimsup.neg
  -- Measurability upgrades the finite-speed probability to an almost-everywhere fact.
  have hae : ∀ᵐ X ∂μ, ∃ v : ℝ, is_realized_generic_speed X (v : EReal) :=
    (mem_ae_iff_prob_eq_one measurableSet_finite_realized_speed).2 (hfinite γ hγ Q hQ t x)
  let _ : (backwardPolymerTimeFilter 0).NeBot := backward_time_neBot
  -- A realized finite limit identifies the limsup and its negative.
  have hreal : ∀ᵐ X ∂μ, ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
      -genericSpeedLimsup X = (-v : ℝ) := by
    filter_upwards [hae] with X hX
    obtain ⟨v, hv⟩ := hX
    exact ⟨v, hv, by rw [show genericSpeedLimsup X = (v : EReal) from hv.limsup_eq]; simp⟩
  have hrange : ∀ᵐ X ∂μ, -genericSpeedLimsup X ∈ Set.range Real.toEReal := by
    filter_upwards [hreal] with X hX
    obtain ⟨v, _, hv⟩ := hX
    exact ⟨-v, hv.symm⟩
  let _ : IsProbabilityMeasure (genericSpeedPushforward t (Q t x)) := by
    unfold genericSpeedPushforward
    infer_instance
  -- Transfer the finite range through the pushforward, then use the real embedding.
  have hmaprange : ∀ᵐ z ∂genericSpeedPushforward t (Q t x), z ∈ Set.range Real.toEReal := by
    exact (ae_map_iff hmeas.aemeasurable EReal.measurableEmbedding_coe.measurableSet_range).2 hrange
  refine ⟨hmeas.aemeasurable, hreal, ?_, ?_⟩
  · have hzero : genericSpeedPushforward t (Q t x) (Set.range Real.toEReal)ᶜ = 0 :=
      (ae_iff.mp hmaprange)
    simpa [EReal.range_coe] using hzero
  · exact EReal.measurableEmbedding_coe.isProbabilityMeasure_comap hmaprange

/-- Establishes the real probability law of the negative realized polymer speed used in
`lm:bb555`, using the finite-speed result `lm:lim<infty`. -/
theorem generic_speed_law_properties_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν) :
    ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
      ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q → ∀ t x : ℝ,
        AEMeasurable (fun X => -genericSpeedLimsup X)
          (genericWholeLaw t (Q t x)).toMeasure ∧
        (∀ᵐ X ∂(genericWholeLaw t (Q t x)).toMeasure,
          ∃ v : ℝ, is_realized_generic_speed X (v : EReal) ∧
            -genericSpeedLimsup X = (-v : ℝ)) ∧
        genericSpeedPushforward t (Q t x) {⊥, ⊤} = 0 ∧
        IsProbabilityMeasure (genericSpeedLaw t (Q t x)) := by
  refine generic_speed_law_properties_provider_of_deps ?_ M P hP ν hν
  exact @generic_polymer_finite_speed_provider

end KPZErgodicity

end
