module

public import PathLaws.Frozen.KS.ProjectedFeller.IsInvariantMeasure
public import PathLaws.Frozen.KS.ProjectedFeller.OccupationLaw
public import PathLaws.Frozen.KS.ProjectedFeller.IsFeller
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

@[expose] public section

namespace PathLaws.KS.ProjectedFeller

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_bind_test {S : Type*} [MeasurableSpace S]
    (K : Kernel S E) [IsMarkovKernel K] (ν : Measure S) [IsProbabilityMeasure ν]
    (F : E →ᵇ ℝ) :
    (∫ y, F y ∂(ν.bind K)) = ∫ x, ∫ y, F y ∂(K x) ∂ν := by
  -- Present the initial law as a constant kernel to apply the composition formula.
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (F.integrable _),
    Kernel.const_apply]

private theorem kernelAction_measurable_and_bounded
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] (F : E →ᵇ ℝ) :
    Measurable (fun p : ℝ≥0 × E => kernelAction K p.1 F p.2) ∧
      ∀ p : ℝ≥0 × E, ‖kernelAction K p.1 F p.2‖ ≤ ‖F‖ := by
  -- Joint measurability comes from the kernel, and Markov mass preserves the bound.
  exact ⟨(F.continuous.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable,
    fun p => F.norm_integral_le_norm (K p)⟩

private theorem integral_kernelAction_measurable_and_bounded
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] (ν : ProbabilityMeasure E) (F : E →ᵇ ℝ) :
    Measurable (fun s : ℝ => ∫ x, kernelAction K s.toNNReal F x ∂ν.toMeasure) ∧
      ∀ s : ℝ, ‖∫ x, kernelAction K s.toNNReal F x ∂ν.toMeasure‖ ≤ ‖F‖ := by
  obtain ⟨hmeas, hbound⟩ := kernelAction_measurable_and_bounded K F
  -- Averaging over the initial law preserves joint-kernel measurability and the test bound.
  have htime : Measurable (fun s : ℝ≥0 => ∫ x, kernelAction K s F x ∂ν.toMeasure) :=
    hmeas.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨htime.comp measurable_real_toNNReal, fun s => ?_⟩
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (Eventually.of_forall fun x => hbound (s.toNNReal, x)))

private theorem intervalIntegrable_of_measurable_norm_le
    (f : ℝ → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ s, ‖f s‖ ≤ C) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  -- The restricted Lebesgue measure is finite, so a constant majorant is integrable.
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure (volume.restrict (uIoc u v)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem integral_occupationLaw
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] (ν : ProbabilityMeasure E)
    (T : Ioi (0 : ℝ)) (F : E →ᵇ ℝ) :
    IntervalIntegrable (fun s : ℝ => ∫ x, kernelAction K s.toNNReal F x ∂ν.toMeasure)
      volume 0 T.1 ∧
    (∫ y, F y ∂(occupationLaw K ν T).toMeasure) =
      T.1⁻¹ * (∫ s in 0..T.1, ∫ x, kernelAction K s.toNNReal F x ∂ν.toMeasure) := by
  obtain ⟨htimeMeas, htimeBound⟩ := integral_kernelAction_measurable_and_bounded K ν F
  refine ⟨intervalIntegrable_of_measurable_norm_le _ htimeMeas htimeBound 0 T.1, ?_⟩
  let times := (uniformTime T).map Real.toNNReal
  change (∫ y, F y ∂((times.toMeasure.prod ν.toMeasure).bind K)) = _
  -- Integrate the transition test against the independent time and initial state.
  obtain ⟨hmeas, hbound⟩ := kernelAction_measurable_and_bounded K F
  have hprod : Integrable (fun p : ℝ≥0 × E => kernelAction K p.1 F p.2)
      (times.toMeasure.prod ν.toMeasure) :=
    (integrable_const ‖F‖).mono' hmeas.aestronglyMeasurable (Eventually.of_forall hbound)
  rw [integral_bind_test]
  change (∫ p, kernelAction K p.1 F p.2 ∂(times.toMeasure.prod ν.toMeasure)) = _
  rw [integral_prod _ hprod]
  -- Pull the time integral back to the real uniform law and remove its normalization.
  change (∫ s, (∫ x, kernelAction K s F x ∂ν.toMeasure)
    ∂((uniformTime T).map Real.toNNReal).toMeasure) = _
  have htime : AEStronglyMeasurable (fun s => ∫ x, kernelAction K s F x ∂ν.toMeasure)
      (((uniformTime T).toMeasure).map Real.toNNReal) :=
    hmeas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_real_toNNReal.aemeasurable htime]
  change (∫ s, (∫ x, kernelAction K s.toNNReal F x ∂ν.toMeasure)
    ∂(ProbabilityTheory.cond volume (Icc 0 T.1))) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_zero,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal T.2.le, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le T.2.le]

private theorem kernelAction_add
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K]
    (hcomp : ∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s))
    (s a : ℝ≥0) (F G : E →ᵇ ℝ) (hG : ∀ x, G x = kernelAction K a F x) (x : E) :
    kernelAction K s G x = kernelAction K (s + a) F x := by
  -- Composing time slices turns the lagged test into the test at the later time.
  let (t : ℝ≥0) : IsMarkovKernel (timeSlice K t) :=
    Kernel.IsMarkovKernel.comap K (measurable_const.prodMk measurable_id)
  change (∫ y, G y ∂(timeSlice K s x)) = ∫ y, F y ∂(timeSlice K (s + a) x)
  rw [hcomp, Kernel.integral_comp (F.integrable _)]
  exact integral_congr_ae (Eventually.of_forall hG)

private theorem norm_sub_shifted_intervalIntegral_le
    (f : ℝ → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ s, ‖f s‖ ≤ C)
    {a T : ℝ} (ha : 0 ≤ a) :
    (∀ u v, IntervalIntegrable f volume u v) ∧
      ‖(∫ s in a..T + a, f s) - (∫ s in 0..T, f s)‖ ≤ 2 * a * C := by
  -- Bounded measurability gives integrability on every finite interval.
  have hint := intervalIntegrable_of_measurable_norm_le f hf hC
  refine ⟨hint, ?_⟩
  -- The common part cancels, leaving the two intervals of length a.
  rw [intervalIntegral.integral_interval_sub_interval_comm
    (hint a (T + a)) (hint 0 T) (hint a 0), intervalIntegral.integral_symm 0 a,
    intervalIntegral.integral_symm T (T + a)]
  calc
    ‖-(∫ s in 0..a, f s) - -(∫ s in T..T + a, f s)‖ ≤
        ‖∫ s in 0..a, f s‖ + ‖∫ s in T..T + a, f s‖ := by
      simpa only [norm_neg] using
        norm_sub_le (-(∫ s in 0..a, f s)) (-(∫ s in T..T + a, f s))
    _ ≤ a * C + a * C := by
      apply add_le_add
      · simpa only [sub_zero, abs_of_nonneg ha, mul_comm C a] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (a := 0) (b := a) fun s _ => hC s)
      · simpa only [add_sub_cancel_left, abs_of_nonneg ha, mul_comm C a] using
          (intervalIntegral.norm_integral_le_of_norm_le_const
            (a := T) (b := T + a) fun s _ => hC s)
    _ = 2 * a * C := by ring

private theorem norm_sub_occupationLaw_le
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K]
    (hcomp : ∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s))
    (ν : ProbabilityMeasure E) (T : Ioi (0 : ℝ)) (a : ℝ≥0)
    (F G : E →ᵇ ℝ) (hG : ∀ x, G x = kernelAction K a F x) :
    ‖(∫ y, G y ∂(occupationLaw K ν T).toMeasure) -
      (∫ y, F y ∂(occupationLaw K ν T).toMeasure)‖ ≤ 2 * (a : ℝ) * ‖F‖ / T.1 := by
  let f := fun s : ℝ => ∫ x, kernelAction K s.toNNReal F x ∂ν.toMeasure
  -- Express the lag as a real translation on the support of the time integral.
  have hshift : (∫ s in 0..T.1, ∫ x, kernelAction K s.toNNReal G x ∂ν.toMeasure) =
      ∫ s in (a : ℝ)..T.1 + (a : ℝ), f s := by
    calc
      _ = ∫ s in 0..T.1, f (s + (a : ℝ)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le T.2.le] at hs
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hsAdd : (s + (a : ℝ)).toNNReal = s.toNNReal + a := by
          simpa only [Real.toNNReal_coe] using Real.toNNReal_add hs.1 (NNReal.coe_nonneg a)
        exact (kernelAction_add K hcomp s.toNNReal a F G hG x).trans
          (congrArg (fun t => kernelAction K t F x) hsAdd.symm)
      _ = _ := by
        simpa only [zero_add] using
          (intervalIntegral.integral_comp_add_right (f := f) (a := 0) (b := T.1) (a : ℝ))
  -- Both Markov averaging and initial-state averaging preserve the sup norm.
  obtain ⟨hf, hfbound⟩ := integral_kernelAction_measurable_and_bounded K ν F
  have hend := (norm_sub_shifted_intervalIntegral_le f hf hfbound (T := T.1) a.2).2
  rw [(integral_occupationLaw K ν T G).2, (integral_occupationLaw K ν T F).2,
    hshift, ← mul_sub, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr T.2.le), div_eq_mul_inv,
    mul_comm (2 * (a : ℝ) * ‖F‖)]
  exact mul_le_mul_of_nonneg_left hend (inv_nonneg.mpr T.2.le)

/-- Krylov–Bogoliubov invariance of a weak occupation limit in `eq:hunderlinesconverging`
and Theorem 1.6(ii), `enu:convtomixture`. -/
theorem occupation_limit_invariant_provider
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (K : Kernel (ℝ≥0 × E) E) [IsMarkovKernel K] (hzero : timeSlice K 0 = Kernel.id)
    (hcomp : ∀ s t, timeSlice K (s + t) = (timeSlice K t) ∘ₖ (timeSlice K s))
    (hFeller : IsFeller K) (ν : ProbabilityMeasure E) (T : ℕ → Ioi (0 : ℝ))
    (hT : Tendsto (fun n => (T n).1) atTop atTop)
    (μ : ProbabilityMeasure E) (hlim : Tendsto (fun n => occupationLaw K ν (T n)) atTop (𝓝 μ)) :
    IsInvariantMeasure K μ := by
  intro a
  -- At zero lag the time slice is the identity.
  rcases eq_or_ne a 0 with rfl | _
  · change ((timeSlice K 0) ∘ₘ μ.toMeasure) = μ.toMeasure
    rw [hzero, Measure.id_comp]
  let : IsMarkovKernel (timeSlice K a) :=
    Kernel.IsMarkovKernel.comap K (measurable_const.prodMk measurable_id)
  change ((timeSlice K a) ∘ₘ μ.toMeasure) = μ.toMeasure
  -- Identify the evolved limit by its bounded continuous tests.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  obtain ⟨G, hG⟩ := hFeller a F
  have hWeak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  have hdiff := (hWeak G).sub (hWeak F)
  -- The endpoint bound vanishes at fixed lag as the averaging length diverges.
  have hzeroDiff : Tendsto (fun n =>
      (∫ y, G y ∂(occupationLaw K ν (T n)).toMeasure) -
      (∫ y, F y ∂(occupationLaw K ν (T n)).toMeasure)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_sub_occupationLaw_le K hcomp ν (T n) a F G hG)
      (tendsto_const_nhds.div_atTop hT)
  have heq := sub_eq_zero.mp (tendsto_nhds_unique hdiff hzeroDiff)
  -- The Feller test is the original test integrated after evolution by the lag.
  change (∫ y, F y ∂(μ.toMeasure.bind (timeSlice K a))) = _
  rw [integral_bind_test, ← heq]
  exact integral_congr_ae (Eventually.of_forall fun x => (hG x).symm)

end PathLaws.KS.ProjectedFeller
