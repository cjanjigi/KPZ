module

public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.GenericPolymer.IsGenericPolymerFamily
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericWholeLaw
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsDeterministicExtendedSlopes
public import KPZErgodicity.Frozen.Main.GenericSpeed.IsRealizedGenericSpeed
public import KPZErgodicity.Frozen.Main.StationaryPolymerDeviations.GenericDeviationLimsup
public import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
public import KPZErgodicity.Main.GenericPolymer.MeasurableFamily
public import KPZErgodicity.Main.Provider.GenericPolymer.GenericPolymerExistsUnique
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericPolymerFiniteSpeed
public import KPZErgodicity.Main.Provider.StationaryPolymerDeviations.GenericPolymerDeviations
public import KPZErgodicity.Main.GenericSpeed.SpeedBetweenStationarySlopes
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! The finiteness argument for the stationary slopes in `la<infty`. -/

@[expose] public section

namespace KPZErgodicity

open AppendixCExtension MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

private def shiftBackwardPath (s u : ℝ) (X : BackwardPolymerPath (s + u)) :
    BackwardPolymerPath s :=
  X.comp ⟨fun r => ⟨r.1 + u, add_le_add_left r.2 u⟩, by fun_prop⟩

private theorem continuous_shiftBackwardPath (s u : ℝ) : Continuous (shiftBackwardPath s u) :=
  ContinuousMap.continuous_precomp _

private theorem is_generic_polymer_family_shift {γ : Gamma} {Q : GenericPolymerFamily}
    (hQ : is_generic_polymer_family γ Q) (u : ℝ) :
    is_generic_polymer_family (theta u γ)
      (fun s y => (Q (s + u) y).map (shiftBackwardPath s u)) := by
  intro s y
  have hm := (continuous_shiftBackwardPath s u).measurable
  have hterminal := (hQ (s + u) y).1
  -- Translation carries the terminal evaluation at s to the one at s + u.
  refine ⟨?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval ⟨s, le_rfl⟩) measurable_const)]
    exact hterminal
  -- On each mesh, the translated Green and cocycle factors are the old factors at shifted times.
  · intro n τ hτ hend
    let τu : Fin (n + 1) → Iic (s + u) := fun i => ⟨(τ i).1 + u, add_le_add_left (τ i).2 u⟩
    have hτu : StrictMono τu := fun i j hij => add_lt_add_left
      (show (τ i).1 < (τ j).1 from hτ hij) u
    have hendu : (τu (Fin.last n)).1 = s + u := congrArg (· + u) hend
    have hmτ : Measurable (fun (X : BackwardPolymerPath s) (i : Fin n) => X (τ i.castSucc)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i.castSucc)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hmτ hm]
    change (Q (s + u) y).toMeasure.map (fun X (i : Fin n) => X (τu i.castSucc)) = _
    rw [(hQ (s + u) y).2 n τu hτu hendu]
    rfl

private def pastInterval (r a b : ℝ) : Set C(ℝ, ℝ) :=
  {X | a ≤ X r ∧ X r ≤ b}

private theorem measurableSet_pastInterval (r a b : ℝ) :
    MeasurableSet (pastInterval r a b) :=
  measurableSet_Icc.preimage (ContinuousMap.measurable_eval r)

private theorem genericWholePath_measurable (t : ℝ) : Measurable (genericWholePath t) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem genericPastInterval_shift {γ : Gamma} {Q R : GenericPolymerFamily}
    (u : ℝ) (hQ : is_generic_polymer_family γ Q)
    (hR : is_generic_polymer_family (theta u γ) R)
    (huniq : ∃! S : GenericPolymerFamily, is_generic_polymer_family (theta u γ) S)
    (s r y a b : ℝ) (hr : r ≤ s) :
    (genericWholeLaw s (R s y)).toMeasure (pastInterval r a b) =
      (genericWholeLaw (s + u) (Q (s + u) y)).toMeasure (pastInterval (r + u) a b) := by
  -- Uniqueness identifies the selected shifted family with the translated path law.
  obtain ⟨S, _, hS⟩ := huniq
  have heq : R = fun s y => (Q (s + u) y).map (shiftBackwardPath s u) :=
    (hS R hR).trans (hS _ (is_generic_polymer_family_shift hQ u)).symm
  rw [heq, genericWholeLaw, genericWholeLaw,
    ProbabilityMeasure.map_apply' _ (genericWholePath_measurable s).aemeasurable
      (measurableSet_pastInterval _ _ _),
    ProbabilityMeasure.map_apply' _ (genericWholePath_measurable (s + u)).aemeasurable
      (measurableSet_pastInterval _ _ _),
    ProbabilityMeasure.map_apply' _ (continuous_shiftBackwardPath s u).measurable.aemeasurable
      ((measurableSet_pastInterval _ _ _).preimage (genericWholePath_measurable s))]
  congr 1
  ext X
  simp only [mem_preimage, pastInterval, mem_ofPred_eq, genericWholePath, shiftBackwardPath,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, min_eq_left hr,
    min_eq_left (add_le_add_left hr u)]

private theorem genericVelocityIntervalMass_eq_whole (Q : GenericPolymerFamily)
    (t : AppendixC.PositiveReal) (a b : ℝ) :
    genericVelocityIntervalMass Q t a b =
      (genericWholeLaw t.1 (Q t.1 0)).toMeasure (pastInterval 0 (a * t.1) (b * t.1)) := by
  rw [genericVelocityIntervalMass, genericWholeLaw, ProbabilityMeasure.map_apply' _
    (genericWholePath_measurable t.1).aemeasurable (measurableSet_pastInterval _ _ _)]
  congr 1
  ext X
  simp only [genericVelocityInterval, mem_ofPred_eq, mem_preimage, pastInterval,
    genericWholePath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, min_eq_left t.2.le]

private def samplingTime (n : ℕ) : AppendixC.PositiveReal :=
  ⟨(n : ℝ) + 1, by
    change 0 < (n : ℝ) + 1
    positivity⟩

private theorem tendsto_samplingTime : Tendsto (fun n => (samplingTime n).1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private def pastSamplingTime (n : ℕ) : BackwardPolymerTime 0 :=
  ⟨-(samplingTime n).1, (neg_neg_of_pos (samplingTime n).2).le,
    neg_neg_of_pos (samplingTime n).2⟩

private theorem realizedSpeed_sampling (X : C(ℝ, ℝ)) {v : EReal}
    (hv : is_realized_generic_speed X v) :
    Tendsto (fun n => ((X (pastSamplingTime n).1 / (pastSamplingTime n).1 : ℝ) : EReal))
      atTop (𝓝 v) :=
  hv.comp (tendsto_comap_iff.mpr (tendsto_neg_atTop_atBot.comp tendsto_samplingTime))

private theorem intervalMass_tendsto_zero {Q : GenericPolymerFamily} {a b : ℝ}
    (h : genericDeviationLimsup Q a b < 0) :
    Tendsto (fun n => genericVelocityIntervalMass Q (samplingTime n) a b) atTop (𝓝 0) := by
  -- A strictly negative rate gives an exponentially decreasing upper bound.
  obtain ⟨c, hc, hc₀⟩ := EReal.exists_between_coe_real h
  have hcneg : c < 0 := EReal.coe_lt_coe_iff.mp hc₀
  have hrate : ∀ᶠ t in genericDeviationTimeFilter, genericDeviationLogRate Q t a b < (c : EReal) :=
    eventually_lt_of_limsup_lt hc
  have hs : Tendsto samplingTime atTop genericDeviationTimeFilter :=
    tendsto_comap_iff.mpr tendsto_samplingTime
  have hexp : Tendsto (fun n => ENNReal.ofReal (Real.exp (c * (samplingTime n).1)))
      atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hcneg).mpr tendsto_samplingTime))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs.eventually hrate] with n hn
  let t := samplingTime n
  have hl := mul_le_mul_of_nonneg_left hn.le (EReal.coe_nonneg.mpr t.2.le)
  change (t.1 : EReal) * (((t.1⁻¹ : ℝ) : EReal) *
    ENNReal.log (genericVelocityIntervalMass Q t a b)) ≤ (t.1 : EReal) * (c : EReal) at hl
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ t.2.ne', EReal.coe_one, one_mul,
    ← EReal.coe_mul, mul_comm t.1 c] at hl
  exact ENNReal.log_le_log_iff.mp (by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    exact hl)

private theorem intervalMass_tendsto_zero_across {Q : GenericPolymerFamily} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hleft : genericDeviationLimsup Q a 0 < 0)
    (hright : genericDeviationLimsup Q 0 b < 0) :
    Tendsto (fun n => genericVelocityIntervalMass Q (samplingTime n) a b) atTop (𝓝 0) := by
  -- Split the interval at zero and apply the two deviation bounds.
  have hsplit (t : AppendixC.PositiveReal) :
      genericVelocityInterval t a b = genericVelocityInterval t a 0 ∪ genericVelocityInterval t 0 b := by
    have h₁ : a * t.1 ≤ 0 * t.1 := mul_le_mul_of_nonneg_right ha.le t.2.le
    have h₂ : 0 * t.1 ≤ b * t.1 := mul_le_mul_of_nonneg_right hb.le t.2.le
    ext X
    change (_ ≤ X _ ∧ X _ ≤ _) ↔ (_ ≤ X _ ∧ X _ ≤ _) ∨ (_ ≤ X _ ∧ X _ ≤ _)
    constructor
    · intro h
      exact (le_total (X ⟨0, t.2.le⟩) (0 * t.1)).imp (fun hx => ⟨h.1, hx⟩)
        (fun hx => ⟨hx, h.2⟩)
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans h₂⟩
      · exact ⟨h₁.trans h.1, h.2⟩
  have hsum := (intervalMass_tendsto_zero hleft).add (intervalMass_tendsto_zero hright)
  rw [zero_add] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => by
      rw [genericVelocityIntervalMass, hsplit]
      exact measure_union_le _ _)

private theorem wrong_infinite_slopes_excluded (Q : ProbabilityMeasure C(ℝ, ℝ))
    (lamMinus lamPlus : EReal)
    (hfinite : Q.toMeasure {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1)
    (hbounds : Q.toMeasure {X | ∃ v : EReal, is_realized_generic_speed X v ∧
      -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1) :
    lamMinus < ⊤ ∧ ⊥ < lamPlus := by
  -- The liminf along the sampled times is a measurable readout of every realized speed.
  let speed (X : C(ℝ, ℝ)) : EReal :=
    liminf (fun n => ((X (pastSamplingTime n).1 / (pastSamplingTime n).1 : ℝ) : EReal)) atTop
  have hm : Measurable speed := Measurable.liminf fun n => measurable_coe_real_ereal.comp
    ((ContinuousMap.measurable_eval (pastSamplingTime n).1).div_const _)
  have hspeed (X : C(ℝ, ℝ)) (v : EReal) (hv : is_realized_generic_speed X v) :
      speed X = v := (realizedSpeed_sampling X hv).liminf_eq
  have hf : ∀ᵐ X ∂Q.toMeasure, speed X ∈ Ioo (⊥ : EReal) ⊤ := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_Ioo.preimage hm)).mpr
    apply le_antisymm (prob_le_one)
    rw [← hfinite]
    exact measure_mono fun X ⟨v, hv⟩ => by
      change speed X ∈ Ioo (⊥ : EReal) ⊤
      rw [hspeed X _ hv]
      exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  have hb : ∀ᵐ X ∂Q.toMeasure, speed X ∈ Icc (-lamPlus) (-lamMinus) := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_Icc.preimage hm)).mpr
    apply le_antisymm (prob_le_one)
    rw [← hbounds]
    exact measure_mono fun X ⟨v, hv, h⟩ => by
      change speed X ∈ Icc (-lamPlus) (-lamMinus)
      rwa [hspeed X _ hv]
  obtain ⟨X, hX, hX'⟩ := (hf.and hb).exists
  constructor
  · refine lt_top_iff_ne_top.mpr fun h => ?_
    exact (not_le_of_gt hX.1) (by simpa only [h, EReal.neg_top] using hX'.2)
  · refine bot_lt_iff_ne_bot.mpr fun h => ?_
    exact (not_le_of_gt hX.2) (by simpa only [h, EReal.neg_bot] using hX'.1)

private theorem measure_eventually_mem_le_liminf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n))
    (B : Set α) (hB : MeasurableSet B) (hBA : B ⊆ {x | ∀ᶠ n in atTop, x ∈ A n}) :
    μ B ≤ liminf (fun n => μ (A n)) atTop := by
  -- Fatou for the indicators of the sampled position events.
  let f (n : ℕ) := (A n).indicator (1 : α → ℝ≥0∞)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hA n)
  rw [← lintegral_indicator_one hB]
  calc
    _ ≤ ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := lintegral_mono fun x => by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, liminf_congr
          ((hBA hx).mono fun n hn => indicator_of_mem hn (1 : α → ℝ≥0∞)), liminf_const]
      · rw [indicator_of_notMem hx]
        exact zero_le
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le hf
    _ = _ := by simp only [f, lintegral_indicator_one (hA _)]

private theorem realizedFiniteSpeed_eventually_bounded (X : C(ℝ, ℝ)) (v : ℝ)
    (hv : is_realized_generic_speed X (v : EReal)) :
    ∃ m : ℕ, ∀ᶠ n in atTop, X (-(samplingTime n).1) ∈
      Icc (-(samplingTime m).1 * (samplingTime n).1) ((samplingTime m).1 * (samplingTime n).1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt |v|
  have hmv : |v| < (samplingTime m).1 := hm.trans (lt_add_one _)
  have hI : Ioo ((-(samplingTime m).1 : ℝ) : EReal) (((samplingTime m).1 : ℝ) : EReal)
      ∈ 𝓝 (v : EReal) :=
    Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (abs_lt.mp hmv).1)
      (EReal.coe_lt_coe_iff.mpr (abs_lt.mp hmv).2)
  refine ⟨m, ((realizedSpeed_sampling X hv).eventually hI).mono fun n hn => ?_⟩
  have h₁ := EReal.coe_lt_coe_iff.mp hn.1
  have h₂ := EReal.coe_lt_coe_iff.mp hn.2
  change -(samplingTime m).1 < X (-(samplingTime n).1) / (-(samplingTime n).1) at h₁
  change X (-(samplingTime n).1) / (-(samplingTime n).1) < (samplingTime m).1 at h₂
  have hneg := neg_neg_of_pos (samplingTime n).2
  exact ⟨by simpa only [neg_mul, mul_neg] using ((div_lt_iff_of_neg hneg).mp h₂).le,
    by simpa only [neg_mul_neg] using ((lt_div_iff_of_neg hneg).mp h₁).le⟩

private theorem stationary_pastIntervals_null (ν : Measure Gamma) [IsProbabilityMeasure ν]
    (hshift : is_shift_invariant ν) {E : Set Gamma} (hE : MeasurableSet E) (hEone : ν E = 1)
    (Q : E → GenericPolymerFamily)
    (hQ : ∀ γ : E, is_generic_polymer_family γ.1 (Q γ))
    (hQmeas : ∀ t : ℝ, Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2)))
    (huniq : ∀ᵐ γ ∂ν, ∃! R : GenericPolymerFamily, is_generic_polymer_family γ R)
    (a b : ℝ) (hdecay : ∀ᵐ γ ∂ν, ∀ hγ : γ ∈ E,
      Tendsto (fun n => genericVelocityIntervalMass (Q ⟨γ, hγ⟩) (samplingTime n) a b)
        atTop (𝓝 0)) :
    ∀ᵐ γ ∂ν, ∀ hγ : γ ∈ E, (genericWholeLaw 0 (Q ⟨γ, hγ⟩ 0 0)).toMeasure
      (liminf (fun n => pastInterval (-(samplingTime n).1)
        (a * (samplingTime n).1) (b * (samplingTime n).1)) atTop) = 0 := by
  classical
  let A (n : ℕ) := pastInterval (-(samplingTime n).1)
      (a * (samplingTime n).1) (b * (samplingTime n).1)
  let B := liminf A atTop
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_pastInterval _ _ _
  have hB : MeasurableSet B := MeasurableSet.measurableSet_liminf hA
  have hEae : ∀ᵐ γ ∂ν, γ ∈ E := (mem_ae_iff_prob_eq_one hE).mpr hEone
  -- Extend each measurable probability readout by zero off the conull set.
  let mass (t : ℝ) (U : Set C(ℝ, ℝ)) (γ : Gamma) : ℝ≥0∞ :=
    if hγ : γ ∈ E then (genericWholeLaw t (Q ⟨γ, hγ⟩ t 0)).toMeasure U else 0
  have hm (t : ℝ) {U : Set C(ℝ, ℝ)} (hU : MeasurableSet U) : Measurable (mass t U) :=
    Measurable.dite (((Measure.measurable_coe hU).comp measurable_subtype_coe).comp
      ((hQmeas t).comp (measurable_id.prodMk measurable_const))) measurable_const hE
  let F (n : ℕ) := mass (samplingTime n).1
    (pastInterval 0 (a * (samplingTime n).1) (b * (samplingTime n).1))
  have hF (n : ℕ) : Measurable (F n) := hm _ (measurableSet_pastInterval _ _ _)
  have hθ (u : ℝ) : Measurable (theta u) :=
    (continuous_theta.comp (continuous_const.prodMk continuous_id)).measurable
  -- Shift the later terminal time to zero in the stationary extension law.
  have hshiftMass (n : ℕ) :
      (∫⁻ γ, mass 0 (A n) γ ∂ν) = ∫⁻ γ, F n γ ∂ν := by
    let t := samplingTime n
    have hshifted : ∀ᵐ γ ∂ν, theta t.1 γ ∈ E ∧
        ∃! R : GenericPolymerFamily, is_generic_polymer_family (theta t.1 γ) R := by
      refine ae_of_ae_map (p := fun γ => γ ∈ E ∧
        ∃! R : GenericPolymerFamily, is_generic_polymer_family γ R) (hθ t.1).aemeasurable ?_
      rw [hshift t.1]
      exact hEae.and huniq
    have heq : (fun γ => mass 0 (A n) (theta t.1 γ)) =ᵐ[ν] F n := by
      filter_upwards [hEae, hshifted] with γ hγ hγ'
      simp only [F, mass, dite_eq_left hγ'.1, dite_eq_left hγ, A]
      calc
        _ = (genericWholeLaw (0 + t.1) (Q ⟨γ, hγ⟩ (0 + t.1) 0)).toMeasure
            (pastInterval 0 (a * t.1) (b * t.1)) := by
          simpa only [neg_add_cancel] using
            genericPastInterval_shift t.1 (hQ ⟨γ, hγ⟩) (hQ ⟨theta t.1 γ, hγ'.1⟩) hγ'.2
              0 (-t.1) 0 (a * t.1) (b * t.1) (neg_nonpos.mpr t.2.le)
        _ = _ := congrArg (fun s => (genericWholeLaw s (Q ⟨γ, hγ⟩ s 0)).toMeasure
          (pastInterval 0 (a * t.1) (b * t.1))) (zero_add t.1)
    rw [← lintegral_congr_ae heq, ← lintegral_map (hm 0 (hA n)) (hθ t.1), hshift t.1]
  -- Bounded convergence makes the expected later-root masses vanish.
  have hlim : Tendsto (fun n => ∫⁻ γ, F n γ ∂ν) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := ν)]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) hF ?_ (by simp) ?_
    · intro n
      filter_upwards [hEae] with γ hγ
      simp only [F, mass, dite_eq_left hγ]
      exact prob_le_one
    · filter_upwards [hEae, hdecay] with γ hγ hγdecay
      simpa only [F, mass, dite_eq_left hγ, ← genericVelocityIntervalMass_eq_whole] using hγdecay hγ
  -- Apply Fatou first to the quenched path law and then to the environment law.
  have hzero : ∫⁻ γ, mass 0 B γ ∂ν = 0 := by
    apply le_antisymm _ zero_le
    calc
      _ ≤ ∫⁻ γ, liminf (fun n => mass 0 (A n) γ) atTop ∂ν := lintegral_mono_ae (by
        filter_upwards [hEae] with γ hγ
        simp only [mass, dite_eq_left hγ]
        exact measure_eventually_mem_le_liminf _ A hA B hB
          (fun _ hx => mem_liminf_iff_eventually_mem.mp hx))
      _ ≤ liminf (fun n => ∫⁻ γ, mass 0 (A n) γ ∂ν) atTop :=
        lintegral_liminf_le fun n => hm 0 (hA n)
      _ = 0 := by simpa only [hshiftMass] using hlim.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff (hm 0 hB)).mp hzero] with γ hγ hγE
  simpa only [mass, dite_eq_left hγE, Pi.zero_apply] using hγ

universe u

set_option linter.unusedVariables false in
/-- The stationary slopes in `la<infty` are finite, conditional on
`exists_measurable_generic_polymer_family` (KM-PROVE-MAIN-GENERIC-MEAS),
`generic_polymer_exists_unique_provider` (KM-PROVE-MAIN-GENERIC-EXISTS),
`generic_polymer_finite_speed_provider` (KM-PROVE-MAIN-FINITE-SPEED),
`generic_polymer_deviations_provider` (KM-PROVE-MAIN-DEVIATIONS), and
`generic_speed_between_stationary_slopes` (KM-PROVE-MAIN-SPEED-SLOPE-BOUNDS). -/
theorem stationary_slopes_finite_provider_of_deps
    (h_exists_measurable_generic_polymer_family :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ (E : Set AppendixCExtension.Gamma), MeasurableSet E ∧ ν E = 1 ∧
        ∃ Q : E → GenericPolymerFamily,
          (∀ γ : E, is_generic_polymer_family γ.1 (Q γ)) ∧
          ∀ t : ℝ, Measurable (fun p : E × ℝ => genericWholeLaw t (Q p.1 t p.2)))
    (h_generic_polymer_exists_unique_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        (∃! Q : GenericPolymerFamily, is_generic_polymer_family γ Q) ∧
        (∀ (r s : ℝ) (hrs : r < s) (x : ℝ),
          Integrable (fun z => genericPolymerDensity γ r s hrs z x) volume ∧
          (∫ z, genericPolymerDensity γ r s hrs z x) = 1) ∧
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ (t y : ℝ) (α : ℝ≥0), 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂(Q t y).toMeasure, backward_path_locally_holder t α X)
    (h_generic_polymer_finite_speed_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ t y : ℝ, (genericWholeLaw t (Q t y)).toMeasure
            {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1)
    (h_generic_polymer_deviations_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧ ∀ γ ∈ E,
        ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →

            (∀ lam : ℝ, 0 < lam → lamPlus = (lam : EReal) →
              lamMinus = ((-lam : ℝ) : EReal) →
                (∀ mu nu : ℝ, -lam < mu → mu < nu → nu < lam →
                  genericDeviationLimsup Q mu nu < 0) ∧
                (∀ nuPrime nu muPrime mu : ℝ, lam < nu → nu < nuPrime →
                  muPrime < mu → mu < -lam →
                    genericDeviationLimsup Q muPrime mu < 0 ∧
                    genericDeviationLimsup Q nu nuPrime < 0)) ∧

            ((lamPlus = ⊤ → ∀ a : ℝ, lamMinus = (a : EReal) →
                ∀ mu : ℝ, mu < 0 → genericDeviationLimsup Q mu 0 < 0) ∧
              (lamMinus = ⊥ → ∀ a : ℝ, lamPlus = (a : EReal) →
                ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu < 0)) ∧

            ((lamPlus = ⊤ → ∀ nu : ℝ, 0 < nu → genericDeviationLimsup Q 0 nu = ⊥) ∧
              (lamMinus = ⊥ → ∀ mu : ℝ, mu < 0 →
                genericDeviationLimsup Q mu 0 = ⊥)))
    (h_generic_speed_between_stationary_slopes :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
        (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
        (hP : AppendixCExtension.is_ergodic_initial M P)
        (ν : Measure AppendixCExtension.Gamma) (hν : AppendixCExtension.IsExtension M P ν),
      ∃ E : Set AppendixCExtension.Gamma, MeasurableSet E ∧ ν E = 1 ∧
        ∀ γ ∈ E, ∀ Q : GenericPolymerFamily, is_generic_polymer_family γ Q →
          ∀ lamMinus lamPlus : EReal, is_deterministic_extended_slopes P lamMinus lamPlus →
            (genericWholeLaw 0 (Q 0 0)).toMeasure
              {X | ∃ v : EReal, is_realized_generic_speed X v ∧
                -lamPlus ≤ v ∧ v ≤ -lamMinus} = 1)
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (lamMinus lamPlus : EReal)
    (hslopes : is_deterministic_extended_slopes P lamMinus lamPlus) :
    ⊥ < lamMinus ∧ lamMinus < ⊤ ∧ ⊥ < lamPlus ∧ lamPlus < ⊤ := by
  -- Use one stationary extension and one measurable family at all terminal times.
  obtain ⟨_, ⟨ν, hν, _⟩, hstationary⟩ := exists_unique_extension_provider M P hP.1
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨E, hE, hEone, Q, hQ, hQmeas⟩ :=
    h_exists_measurable_generic_polymer_family M P hP ν hν
  obtain ⟨U, hU, hUone, hUprop⟩ := h_generic_polymer_exists_unique_provider M P hP ν hν
  obtain ⟨F, hF, hFone, hFprop⟩ := h_generic_polymer_finite_speed_provider M P hP ν hν
  obtain ⟨S, hS, hSone, hSprop⟩ := h_generic_speed_between_stationary_slopes M P hP ν hν
  obtain ⟨D, hD, hDone, hDprop⟩ := h_generic_polymer_deviations_provider M P hP ν hν
  have hEae : ∀ᵐ γ ∂ν, γ ∈ E := (mem_ae_iff_prob_eq_one hE).mpr hEone
  have hFae : ∀ᵐ γ ∂ν, γ ∈ F := (mem_ae_iff_prob_eq_one hF).mpr hFone
  have hSae : ∀ᵐ γ ∂ν, γ ∈ S := (mem_ae_iff_prob_eq_one hS).mpr hSone
  have hDae : ∀ᵐ γ ∂ν, γ ∈ D := (mem_ae_iff_prob_eq_one hD).mpr hDone
  have hUae : ∀ᵐ γ ∂ν, ∃! R : GenericPolymerFamily, is_generic_polymer_family γ R := by
    have hUmem : ∀ᵐ γ ∂ν, γ ∈ U := (mem_ae_iff_prob_eq_one hU).mpr hUone
    exact hUmem.mono fun γ hγ => (hUprop γ hγ).1
  -- Speed containment and finite realized speed exclude the wrong infinities.
  have hwrong : lamMinus < ⊤ ∧ ⊥ < lamPlus := by
    obtain ⟨γ, hγE, hγF, hγS⟩ := (hEae.and (hFae.and hSae)).exists
    exact wrong_infinite_slopes_excluded (genericWholeLaw 0 (Q ⟨γ, hγE⟩ 0 0)) _ _
      (hFprop γ hγF _ (hQ ⟨γ, hγE⟩) 0 0)
      (hSprop γ hγS _ (hQ ⟨γ, hγE⟩) _ _ hslopes)
  suffices h : ¬ (lamMinus = ⊥ ∨ lamPlus = ⊤) from
    ⟨bot_lt_iff_ne_bot.mpr (fun he => h (Or.inl he)), hwrong.1, hwrong.2,
      lt_top_iff_ne_top.mpr (fun he => h (Or.inr he))⟩
  intro hinfinite
  -- In each infinite-slope case the estimates on both sides of zero give decay.
  have hdecay (a b : ℝ) (ha : a < 0) (hb : 0 < b) : ∀ᵐ γ ∂ν, ∀ hγ : γ ∈ E,
      Tendsto (fun n => genericVelocityIntervalMass (Q ⟨γ, hγ⟩) (samplingTime n) a b)
        atTop (𝓝 0) := by
    filter_upwards [hDae] with γ hγD hγ
    obtain ⟨_, ⟨hnegFinite, hposFinite⟩, hposInfinite, hnegInfinite⟩ :=
      hDprop γ hγD _ (hQ ⟨γ, hγ⟩) _ _ hslopes
    apply intervalMass_tendsto_zero_across ha hb
    · by_cases hneg : lamMinus = ⊥
      · rw [hnegInfinite hneg a ha]
        exact EReal.bot_lt_zero
      · exact hnegFinite (hinfinite.resolve_left hneg) lamMinus.toReal
          (EReal.coe_toReal hwrong.1.ne hneg).symm a ha
    · by_cases hpos : lamPlus = ⊤
      · rw [hposInfinite hpos b hb]
        exact EReal.bot_lt_zero
      · exact hposFinite (hinfinite.resolve_right hpos) lamPlus.toReal
          (EReal.coe_toReal hpos hwrong.2.ne').symm b hb
  -- Countably many bounded speed intervals cover every path with finite realized speed.
  have hnull (m : ℕ) := stationary_pastIntervals_null ν (hstationary ν hν) hE hEone
    Q hQ hQmeas hUae (-(samplingTime m).1) (samplingTime m).1
    (hdecay _ _ (neg_neg_of_pos (samplingTime m).2) (samplingTime m).2)
  obtain ⟨γ, hγE, hγF, hγnull⟩ := (hEae.and (hFae.and (ae_all_iff.mpr hnull))).exists
  let L := genericWholeLaw 0 (Q ⟨γ, hγE⟩ 0 0)
  have hcover : {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} ⊆
      ⋃ m : ℕ, liminf (fun n => pastInterval (-(samplingTime n).1)
        (-(samplingTime m).1 * (samplingTime n).1) ((samplingTime m).1 * (samplingTime n).1)) atTop := by
    rintro X ⟨v, hv⟩
    obtain ⟨m, hm⟩ := realizedFiniteSpeed_eventually_bounded X v hv
    exact mem_iUnion.mpr ⟨m, mem_liminf_iff_eventually_mem.mpr hm⟩
  have hfull : L.toMeasure {X | ∃ v : ℝ, is_realized_generic_speed X (v : EReal)} = 1 :=
    hFprop γ hγF _ (hQ ⟨γ, hγE⟩) 0 0
  have hzero := measure_iUnion_null (fun m => hγnull m hγE)
  have hle := measure_mono (μ := L.toMeasure) hcover
  rw [hfull, hzero] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

/-- The stationary slopes are finite, as in `la<infty`. -/
theorem stationary_slopes_finite_provider
    {Ω : Type u} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (P : Measure AppendixCExtension.State) [IsProbabilityMeasure P]
    (hP : AppendixCExtension.is_ergodic_initial M P)
    (lamMinus lamPlus : EReal)
    (hslopes : is_deterministic_extended_slopes P lamMinus lamPlus) :
    ⊥ < lamMinus ∧ lamMinus < ⊤ ∧ ⊥ < lamPlus ∧ lamPlus < ⊤ :=
  stationary_slopes_finite_provider_of_deps
    exists_measurable_generic_polymer_family generic_polymer_exists_unique_provider
    generic_polymer_finite_speed_provider generic_polymer_deviations_provider
    generic_speed_between_stationary_slopes M P hP lamMinus lamPlus hslopes

end KPZErgodicity

end
