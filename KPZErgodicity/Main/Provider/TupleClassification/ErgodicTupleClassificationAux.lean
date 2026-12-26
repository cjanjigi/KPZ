module

public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.Main.TupleClassification.ContinuousTupleClass
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
import KPZErgodicity.AppendixC.MeasurableEvolution
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.CanonicalNoise.SHEModel
import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarExtensionRatioWeakLimitAux
import GreensCDRP.CanonicalNoise.GreenFieldPullback
import Mathlib.Topology.Order.LiminfLimsup

/-! Coordinate projection, static data, and restart laws for the joint classification. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- In `inv-n.iia`, projection to a coordinate preserves the two-sided
stationarity and ergodicity of the same forward quotient evolution. -/
theorem ergodic_tuple_initial_coordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ν : Measure (RadonTuple n)}
    [IsProbabilityMeasure ν]
    (S : QuotientEvolution Ω)
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hν : is_ergodic_tuple_initial P S ν) (i : Fin n) :
    is_ergodic_tuple_initial P S (singletonClassLaw (ν.map fun q => q i)) := by
  obtain ⟨Q, hQprob, hshift, hforward, hErgodic⟩ := hν
  let F : (ℝ → RadonTuple n) → ℝ → RadonTuple 1 := fun p t _ => p t i
  let F₀ : (ℝ≥0 → RadonTuple n) → ℝ≥0 → RadonTuple 1 := fun p t _ => p t i
  let R : (ℝ → RadonTuple n) → ℝ≥0 → RadonTuple n := fun p t => p t
  let R₁ : (ℝ → RadonTuple 1) → ℝ≥0 → RadonTuple 1 := fun p t => p t
  have hF : Measurable F := Measurable.of_eval fun t =>
    Measurable.of_eval fun _ => (measurable_pi_apply i).comp (measurable_pi_apply t)
  have hF₀ : Measurable F₀ := Measurable.of_eval fun t =>
    Measurable.of_eval fun _ => (measurable_pi_apply i).comp (measurable_pi_apply t)
  have hR : Measurable R := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  have hR₁ : Measurable R₁ := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  have htime {m : ℕ} (r : ℝ) :
      Measurable (tupleTimeShift r : (ℝ → RadonTuple m) → ℝ → RadonTuple m) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  let μ := Q.map F
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hQprob
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · -- Time translation commutes with evaluation at a fixed coordinate.
    intro r
    change (Q.map F).map (tupleTimeShift r) = Q.map F
    rw [Measure.map_map (htime r) hF,
      show tupleTimeShift r ∘ F = F ∘ tupleTimeShift r from rfl,
      ← Measure.map_map hF (htime r), hshift r]
  · -- Take the coordinate of the full forward path and of the initial tuple.
    have hFwd {m : ℕ} : Measurable (fun p : Ω × RadonTuple m => fun t : ℝ≥0 =>
        tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2) :=
      Measurable.of_eval fun t => Measurable.of_eval fun j =>
        (hSm ⟨(0, t), t.2⟩).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    let proj : RadonTuple n → RadonTuple 1 := fun q _ => q i
    have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply i
    have hsingleton : singletonClassLaw (ν.map fun q => q i) = ν.map proj :=
      Measure.map_map (Measurable.of_eval fun _ => measurable_id) (measurable_pi_apply i)
    change (Q.map F).map R₁ = _
    rw [Measure.map_map hR₁ hF, show R₁ ∘ F = F₀ ∘ R from rfl,
      ← Measure.map_map hF₀ hR, show Q.map R = tuplePathLaw P ν S from hforward,
      hsingleton]
    unfold tuplePathLaw
    have hprod := Measure.map_prod_map P ν (measurable_id : Measurable (id : Ω → Ω)) hproj
    rw [Measure.map_id] at hprod
    rw [Measure.map_map hF₀ hFwd, hprod, Measure.map_map hFwd
      (measurable_id.prodMap hproj)]
    rfl
  · -- Pull a shift-invariant event back to the original ergodic path.
    intro A hA hinv
    rw [show μ A = Q (F ⁻¹' A) from Measure.map_apply hF hA]
    apply hErgodic _ (hF hA)
    intro r
    exact (ae_map_iff hF.aemeasurable
      (measurableSet_setOfPred.mpr (((htime r) hA).mem.iff hA.mem))).mp (hinv r)

open AppendixC AppendixCExtension

/-- The three cases of `specialW` for a continuous profile whose two logarithmic
slopes agree, as used in `bb407n`. -/
theorem staticInitialDataClass_of_equal_class_log_slopes (f : State) (lam : ℝ)
    (h : has_class_log_slopes (continuousStateClass f) lam lam) :
    (fun x => (⟨f.1.1 x, f.1.2.2.1 x⟩ : PositiveReal)) ∈ staticInitialDataClass lam := by
  have hnorm : normalize f.1 = f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change f.1.1 x / f.1.1 0 = f.1.1 x
    rw [f.2, div_one]
  obtain ⟨hm, hp⟩ := h.2 f.1 (congrArg continuousStateClass hnorm)
  let g : ℝ → PositiveReal := fun x => ⟨f.1.1 x, f.1.2.2.1 x⟩
  have hg : Measurable g := f.1.2.1.measurable.subtype_mk
  have hlog : locally_bounded_above_log g := by
    intro K hK
    exact (hK.image (f.1.2.1.log fun x => (f.1.2.2.1 x).ne')).bddAbove.imp
      fun M hM x hx => hM ⟨x, hx, rfl⟩
  -- On the negative ray the absolute denominator reverses the sign.
  have hleft : Tendsto (fun x : NegativeReal => Real.log (g x : ℝ) / |(x : ℝ)|)
      negativeInfinity (𝓝 (-lam)) := by
    apply hm.neg.congr'
    exact Eventually.of_forall fun x => by
      simp only [g, abs_of_neg x.2, div_eq_mul_inv, mul_comm, inv_neg, neg_mul]
  have hright : Tendsto (fun x : PositiveReal => Real.log (g x : ℝ) / (x : ℝ))
      positiveInfinity (𝓝 lam) := by
    change Tendsto (fun x : PositiveReal => Real.log (f.1.1 x) / (x : ℝ)) (comap Subtype.val atTop) (𝓝 lam)
    simpa only [div_eq_mul_inv, mul_comm] using hp
  have : NeBot negativeInfinity := by
    apply comap_neBot_iff_compl_range.mpr
    rw [Subtype.range_coe_subtype]
    exact fun H => (eventually_atBot.1 H).elim fun a ha =>
      ha (min a (-1)) (min_le_left _ _) ((min_le_right a (-1)).trans_lt (by norm_num))
  have : NeBot positiveInfinity := by
    apply comap_neBot_iff_compl_range.mpr
    rw [Subtype.range_coe_subtype]
    exact fun H => (eventually_atTop.1 H).elim fun a ha =>
      ha (max a 1) (le_max_left _ _) ((show (0 : ℝ) < 1 by norm_num).trans_le (le_max_right _ _))
  refine ⟨hg, hlog, ?_, ?_, ?_⟩
  · intro hpos
    refine ⟨?_, hright⟩
    change Filter.limsup (fun x : NegativeReal => ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal))
      negativeInfinity < (lam : EReal)
    have he : Tendsto (fun x : NegativeReal => ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal))
        negativeInfinity (𝓝 ((-lam : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hleft
    rw [he.limsup_eq]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · intro hneg
    change g2 g lam
    rw [g2, abs_of_neg hneg]
    refine ⟨hleft, ?_⟩
    have he : Tendsto (fun x : PositiveReal => ((Real.log (g x : ℝ) / (x : ℝ) : ℝ) : EReal))
        positiveInfinity (𝓝 (lam : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hright
    rw [he.limsup_eq]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · intro hzero
    subst lam
    -- A single absolute cutoff works on both rays when both slopes are zero.
    have hboth : Tendsto (fun x : {x : ℝ // x ≠ 0} => Real.log (g x : ℝ) / |(x : ℝ)|)
        (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hl := (Metric.tendsto_nhds.mp (by simpa only [neg_zero] using hleft) ε hε)
      have hr := Metric.tendsto_nhds.mp hright ε hε
      obtain ⟨a, ha⟩ := eventually_atBot.mp (eventually_comap.mp hl)
      obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_comap.mp hr)
      apply eventually_comap.mpr
      filter_upwards [eventually_ge_atTop (max (-a) b)] with u hu
      intro x hx
      by_cases hn : x.1 < 0
      · have hxa : x.1 ≤ a := by
          have hh := (le_max_left (-a) b).trans hu
          rw [← hx, abs_of_neg hn] at hh
          linarith
        exact ha x.1 hxa ⟨x.1, hn⟩ rfl
      · have hp' : 0 < x.1 := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm x.2)
        have hxb : b ≤ x.1 := by
          have hh := (le_max_right (-a) b).trans hu
          rwa [← hx, abs_of_pos hp'] at hh
        simpa only [abs_of_pos hp'] using hb x.1 hxb ⟨x.1, hp'⟩ rfl
    have : NeBot (comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) := by
      apply comap_neBot_iff_compl_range.mpr
      intro H
      obtain ⟨a, ha⟩ := eventually_atTop.mp H
      let b : ℝ := max a 1
      have hb : 0 < b := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_right _ _)
      exact ha b (le_max_left _ _) ⟨⟨b, hb.ne'⟩, abs_of_pos hb⟩
    let a : {x : ℝ // x ≠ 0} → ℝ := fun x => |x.1|
    let v : {x : ℝ // x ≠ 0} → EReal := fun x => ((Real.log (g x : ℝ) / |(x : ℝ)| : ℝ) : EReal)
    change Filter.limsup v (comap a atTop) ≤ (0 : EReal)
    have hv : Tendsto v (comap a atTop) (𝓝 ((0 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hboth
    exact hv.limsup_eq.le

/-- The joint class map in `Sols-n` is a measurable embedding of the
normalized continuous tuples. -/
theorem continuousTupleClass_measurableEmbedding (n : ℕ) :
    MeasurableEmbedding (continuousTupleClass (n := n)) := by
  let : PolishSpace State := normalized_profile_polish.1
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  have hc : Continuous (continuousTupleClass (n := n)) :=
    continuous_pi fun i => continuous_continuousStateClass.comp (continuous_apply i)
  exact hc.measurableEmbedding (fun f g h =>
    funext fun i => injective_continuousStateClass (congrFun h i))

private theorem stationary_tuple_forward_marginal
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν]
    (hν : is_ergodic_tuple_initial M.probability S ν)
    (t : ℝ≥0) :
    Measure.map (fun p : Ω × RadonTuple n => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2)
      (M.probability.prod ν) = ν := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  obtain ⟨Q, _, hshift, hforward, _⟩ := hν
  let V : (ℝ → RadonTuple n) → ℝ≥0 → RadonTuple n := fun p t => p t
  have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  let W : Ω × RadonTuple n → ℝ≥0 → RadonTuple n :=
    fun p t => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2
  have hW : Measurable W := Measurable.of_eval fun u => Measurable.of_eval fun i =>
    (hSm ⟨(0, u), u.2⟩).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hmarginal (u : ℝ≥0) :
      Measure.map (fun p : Ω × RadonTuple n => W p u) (M.probability.prod ν) =
        Measure.map (fun p : ℝ → RadonTuple n => p u) Q := by
    change Measure.map ((fun p : ℝ≥0 → RadonTuple n => p u) ∘ W) _ =
      Measure.map ((fun p : ℝ≥0 → RadonTuple n => p u) ∘ V) _
    rw [← Measure.map_map (measurable_pi_apply u) hW, ← Measure.map_map (measurable_pi_apply u) hV]
    exact congrArg (Measure.map fun p : ℝ≥0 → RadonTuple n => p u) hforward.symm
  change Measure.map (fun p : Ω × RadonTuple n => W p t) (M.probability.prod ν) = ν
  -- Both marginals come from the same stationary two-sided path law.
  obtain ⟨T, hT, _, hTzero, _⟩ := exists_measurable_quotient_evolution_provider M
  have hzero : (fun p : Ω × RadonTuple n => W p 0) = Prod.snd := by
    funext p i
    exact (hS p.1 ⟨(0, 0), le_rfl⟩ _ _).mp
      ((hT p.1 ⟨(0, 0), le_rfl⟩ _ _).mpr (hTzero p.1 0 (p.2 i)))
  have h0 := hmarginal 0
  rw [hzero, (measurePreserving_snd (μ := M.probability) (ν := ν)).map_eq] at h0
  have hshiftMeas : Measurable (tupleTimeShift (t : ℝ) : (ℝ → RadonTuple n) → ℝ → RadonTuple n) :=
    Measurable.of_eval fun s => measurable_pi_apply (s + (t : ℝ))
  calc
    _ = Measure.map (fun p : ℝ → RadonTuple n => p (t : ℝ)) Q := hmarginal t
    _ = Measure.map (fun p : ℝ → RadonTuple n => p 0) (Q.map (tupleTimeShift (t : ℝ))) := by
      rw [Measure.map_map (measurable_pi_apply (0 : ℝ)) hshiftMeas]
      simp only [Function.comp_def, tupleTimeShift, zero_add]
    _ = ν := by rw [hshift]; exact h0.symm

private theorem tuple_quotient_shift
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν] (r t : ℝ) (hrt : r < t) :
    (fun (p : Ω × RadonTuple n) => tupleEvolution S (M.noiseShift r p.1)
      ⟨(0, t - r), sub_nonneg.mpr hrt.le⟩ p.2) =ᵐ[M.probability.prod ν]
    (fun p => tupleEvolution S p.1 ⟨(r, t), hrt.le⟩ p.2) := by
  -- The physical Green covariance is simultaneous in the spatial endpoints.
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (green_shift_covariance_provider M r)] with p hp
  funext i
  change S (M.noiseShift r p.1) ⟨(0, t - r), sub_nonneg.mpr hrt.le⟩ (p.2 i) = S p.1 ⟨(r, t), hrt.le⟩ (p.2 i)
  refine Quotient.inductionOn (p.2 i) fun f => ?_
  have he (ω : Ω) (st : ForwardTimes) :
      S ω st (AppendixD.quotientProjection f) =
        AppendixD.quotientProjection (radonEvolution (M.green ω) st f) :=
    (hS ω st _ _).mp ⟨f, rfl, rfl⟩
  change S (M.noiseShift r p.1) ⟨(0, t - r), sub_nonneg.mpr hrt.le⟩ (AppendixD.quotientProjection f) =
    S p.1 ⟨(r, t), hrt.le⟩ (AppendixD.quotientProjection f)
  rw [he, he]
  apply congrArg AppendixD.quotientProjection
  cases f with
  | inr m => rfl
  | inl m =>
    apply congrArg radonState
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, sub_pos.mpr hrt, hrt, dite_true]
    apply congrArg (volume.withDensity)
    funext x
    unfold GreensCDRP.superposition
    apply lintegral_congr
    intro y
    exact congrArg ENNReal.ofReal (by
      simpa only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, zero_add, sub_add_cancel] using hp 0 y (t - r) x (sub_pos.mpr hrt))

private theorem stationary_tuple_quotient_restart
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν]
    (hν : is_ergodic_tuple_initial M.probability S ν)
    (r t : ℝ) (hrt : r < t) :
    Measure.map (fun p : Ω × RadonTuple n => tupleEvolution S p.1 ⟨(r, t), hrt.le⟩ p.2)
      (M.probability.prod ν) = ν := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let d : ℝ≥0 := ⟨t - r, sub_nonneg.mpr hrt.le⟩
  let A : Ω × RadonTuple n → RadonTuple n := fun p => tupleEvolution S p.1 ⟨(r, t), hrt.le⟩ p.2
  let W : Ω × RadonTuple n → RadonTuple n := fun p => tupleEvolution S p.1 ⟨(0, d), d.2⟩ p.2
  have hW : Measurable W := Measurable.of_eval fun i =>
    (hSm ⟨(0, d), d.2⟩).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let shiftPair : Ω × RadonTuple n → Ω × RadonTuple n := Prod.map (M.noiseShift r) id
  have hshift : MeasurePreserving shiftPair (M.probability.prod ν) (M.probability.prod ν) :=
    (M.shiftPreserving r).prod (MeasurePreserving.id ν)
  change Measure.map A _ = ν
  calc
    _ = Measure.map (W ∘ shiftPair) (M.probability.prod ν) :=
      Measure.map_congr (tuple_quotient_shift M S hS ν r t hrt).symm
    _ = ν := by
      rw [← Measure.map_map hW hshift.measurable, hshift.map_eq]
      exact stationary_tuple_forward_marginal M S hS hSm ν hν d

/-- The joint slice of the evolution in `Sols-n` is measurable on its
regular sample domain, by `AppendixCExtension.readouts_measurable_provider`. -/
theorem measurable_tuple_sols_at {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (n : ℕ) (r : ℝ) (t : Set.Ici r) :
    Measurable (fun (p : Sample M × (Fin n → State)) i => sols M r t p.1 (p.2 i)) := by
  have hsol : Measurable (fun p : Sample M × State => sols M r t p.1 p.2) :=
    ((readouts_measurable_provider M).1 r).2 t
  refine Measurable.of_eval fun i => ?_
  let F : Sample M × (Fin n → State) → Sample M × State := fun p => (p.1, p.2 i)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  change Measurable ((fun p : Sample M × State => sols M r t p.1 p.2) ∘ F)
  exact hsol.comp hF

/-- The one-time marginal of a joint restart in `pr:bfP3(a)` and `thm:inv-n.ii` has the original
tuple law. The same noise shift transports every coordinate from the cut. -/
theorem stationary_tuple_sols_marginal
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    {n : ℕ} (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (hμ : is_ergodic_tuple_initial M.probability S (μ.map continuousTupleClass))
    (r t : ℝ) (hrt : r < t) :
    Measure.map (fun (p : Sample M × (Fin n → State)) i =>
      sols M r ⟨t, hrt.le⟩ p.1 (p.2 i)) ((sampleProbability M).prod μ) = μ := by
  let ν := μ.map continuousTupleClass
  have hclass := continuousTupleClass_measurableEmbedding n
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hclass.measurable.aemeasurable).2 inferInstance
  let A : Ω × RadonTuple n → RadonTuple n := fun p => tupleEvolution S p.1 ⟨(r, t), hrt.le⟩ p.2
  have hA : Measurable A := Measurable.of_eval fun i =>
    (hSm ⟨(r, t), hrt.le⟩).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hcut : Measure.map A (M.probability.prod ν) = ν :=
    stationary_tuple_quotient_restart M S hS hSm ν hμ r t hrt
  obtain ⟨_, _, hsamplemap, _⟩ := sample_probability_provider M
  let F : Sample M × (Fin n → State) → Ω × RadonTuple n :=
    Prod.map Subtype.val continuousTupleClass
  have hF : Measurable F := measurable_subtype_coe.prodMap hclass.measurable
  have htransport : Measure.map F ((sampleProbability M).prod μ) = M.probability.prod ν := by
    change Measure.map (Prod.map (Subtype.val : Sample M → Ω) continuousTupleClass) _ = _
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe hclass.measurable, hsamplemap]
  let evolved : Sample M × (Fin n → State) → Fin n → State := fun p i =>
    sols M r ⟨t, hrt.le⟩ p.1 (p.2 i)
  have hevolved : Measurable evolved := measurable_tuple_sols_at M n r ⟨t, hrt.le⟩
  -- The continuous slice realizes the same quotient action at the cut.
  have hc : continuousTupleClass ∘ evolved = A ∘ F := by
    funext p i
    let st : ForwardTimes := ⟨(r, t), hrt.le⟩
    let q := continuousStateClass (p.2 i)
    let q' := continuousStateClass (evolved p i)
    change q' = S p.1.1 st q
    have hq : is_quotient_evolution (M.green p.1.1) st q q' :=
      (continuous_slice_evolution_provider M p.1 r ⟨t, hrt.le⟩ (p.2 i) q').mpr rfl
    exact ((hS p.1.1 st q q').mp hq).symm
  exact hclass.map_injective (calc
    Measure.map continuousTupleClass (Measure.map evolved ((sampleProbability M).prod μ)) =
        Measure.map (continuousTupleClass ∘ evolved) ((sampleProbability M).prod μ) :=
      Measure.map_map hclass.measurable hevolved
    _ = Measure.map (A ∘ F) ((sampleProbability M).prod μ) :=
      congrArg (fun g => Measure.map g ((sampleProbability M).prod μ)) hc
    _ = Measure.map A (Measure.map F ((sampleProbability M).prod μ)) :=
      (Measure.map_map hA hF).symm
    _ = Measure.map A (M.probability.prod ν) := congrArg (Measure.map A) htransport
    _ = ν := hcut)

/-- The stationary tuple restart in `aux78` and `pr:bfP3(b)` preserves the
normalized state-tuple law at every later time. -/
theorem stationary_tuple_sols_preserving {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) {n : ℕ}
    (μ : Measure (Fin n → State)) [IsProbabilityMeasure μ]
    (S₀ : QuotientEvolution Ω)
    (hS₀ : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S₀ ω st q = q')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S₀ p.1 st p.2))
    (hμ : is_ergodic_tuple_initial M.probability S₀ (μ.map continuousTupleClass))
    (S T : ℝ) (hST : S ≤ T) :
    MeasurePreserving
      (fun (p : Sample M × (Fin n → State)) i => sols M S ⟨T, hST⟩ p.1 (p.2 i))
      ((sampleProbability M).prod μ) μ := by
  let := (sample_probability_provider M).2.1
  refine ⟨measurable_tuple_sols_at M n S _, ?_⟩
  rcases hST.eq_or_lt with e | hlt
  · subst T
    have hinit : (fun (p : Sample M × (Fin n → State)) i => sols M S ⟨S, hST⟩ p.1 (p.2 i)) = Prod.snd :=
      funext fun p => funext fun i => sols_initial M S p.1 (p.2 i)
    rw [hinit]
    exact measurePreserving_snd.map_eq
  · exact stationary_tuple_sols_marginal M S₀ hS₀ hSm μ hμ S T hlt

/-- Universe transport of the standing model in `sec:prob-space`, keeping
the actual Green field and noise law by pullback along the sample equivalence. -/
theorem exists_sheModel_ulift.{u, v} {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∃ N : SHEModel (ULift.{v} Ω),
      MeasurePreserving ULift.down N.probability M.probability ∧
      ∀ ω, N.green ω = M.green ω.down := by
  let N : SHEModel (ULift.{v} Ω) := scalarULiftModel.{v} M
  let e : ULift.{v} Ω ≃ᵐ Ω := MeasurableEquiv.ulift
  let P := N.probability
  have hup : MeasurePreserving e.symm M.probability P := by
    change MeasurePreserving e.symm M.probability (Measure.map e.symm M.probability)
    exact e.symm.measurable.measurePreserving _
  have hdown : MeasurePreserving e P M.probability := hup.symm e.symm
  refine ⟨N, ?_, ?_⟩
  · exact hdown
  · intro ω
    rfl

/-- A measure-preserving reparametrization of the noise preserves the
stationary ergodic tuple path law of `Sols-n` when all coordinates use the
same reparametrization. -/
theorem ergodic_tuple_initial_iff_of_measurePreserving
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P'] {f : Ω' → Ω}
    (hf : MeasurePreserving f P' P) (S : QuotientEvolution Ω) (S' : QuotientEvolution Ω')
    (hSm : ∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2))
    (hS' : ∀ ω st q, S' ω st q = S (f ω) st q)
    {n : ℕ} (ν : Measure (RadonTuple n)) [IsProbabilityMeasure ν] :
    is_ergodic_tuple_initial P' S' ν ↔ is_ergodic_tuple_initial P S ν := by
  let F : Ω × RadonTuple n → ℝ≥0 → RadonTuple n :=
    fun p t => tupleEvolution S p.1 ⟨(0, t), t.2⟩ p.2
  have hF : Measurable F := Measurable.of_eval fun t => Measurable.of_eval fun i =>
    (hSm ⟨(0, t), t.2⟩).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let G : Ω' × RadonTuple n → Ω × RadonTuple n := Prod.map f id
  have hG := hf.prod (MeasurePreserving.id ν)
  have hpath : tuplePathLaw P' ν S' = tuplePathLaw P ν S := by
    have heq : (fun p : Ω' × RadonTuple n => fun t : ℝ≥0 =>
        tupleEvolution S' p.1 ⟨(0, t), t.2⟩ p.2) = F ∘ G := by
      funext p t i
      exact hS' p.1 _ _
    unfold tuplePathLaw
    rw [heq, ← Measure.map_map hF hG.measurable, hG.map_eq]
  unfold is_ergodic_tuple_initial
  rw [hpath]

end KPZErgodicity

end
