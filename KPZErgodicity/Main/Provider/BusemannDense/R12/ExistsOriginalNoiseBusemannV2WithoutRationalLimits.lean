module

public import KPZErgodicity.Frozen.Main.BusemannDense.IsOriginalNoiseBusemannV2
public import GreensCDRP.GaussianAdapters.HeatKernel
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter GreensCDRP
open scoped Topology

private noncomputable def perturbedGreen : NormalizedGreenFunction where
  toFun p := Real.exp (max (1 - |p.1.1.2.1|) 0 * p.1.1.2.2.2)
  continuous_toFun := by fun_prop

private noncomputable def heatCocycle (lam : ℝ) : ContinuousCocycle where
  toFun q := lam * (q.2.2 - q.1.2) + lam ^ 2 * (q.2.1 - q.1.1) / 2
  continuous_toFun := by fun_prop

private theorem perturbedGreen_eq (r w t y : ℝ) (hrt : r < t) :
    AppendixC.green perturbedGreen r w t y hrt =
      heat (t - r) (y - w) * Real.exp (max (1 - |w|) 0 * y) :=
  rfl

private theorem perturbedGreen_pos (r w t y : ℝ) (hrt : r < t) :
    0 < AppendixC.green perturbedGreen r w t y hrt := by
  rw [perturbedGreen_eq]
  exact mul_pos (HeatKernel.heat_pos (sub_pos.mpr hrt) _) (Real.exp_pos _)

private theorem tendsto_rayTime :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem eventually_ray_before (s t : ℝ) :
    ∀ᶠ n : ℕ in atTop, -((n : ℝ) + 1) < s ∧ -((n : ℝ) + 1) < t := by
  filter_upwards [tendsto_rayTime.eventually (eventually_gt_atTop (max (-s) (-t)))] with n hn
  exact ⟨neg_lt.mp ((le_max_left _ _).trans_lt hn),
    neg_lt.mp ((le_max_right _ _).trans_lt hn)⟩

-- Extract the same time-dependent factor from each heat kernel of the ratio.
private theorem heat_ray_factor (N lam t y : ℝ) (hN : 0 < N) (ht : 0 < t + N) :
    heat (t + N) (y - lam * N) =
      ((Real.sqrt (2 * Real.pi * N))⁻¹ * Real.exp (-(lam ^ 2 * N) / 2)) *
      ((Real.sqrt (1 + t * N⁻¹))⁻¹ *
        Real.exp ((lam * y + lam ^ 2 * t / 2 - y ^ 2 * N⁻¹ / 2) / (1 + t * N⁻¹))) := by
  have hN0 := hN.ne'
  have ht0 := ht.ne'
  have htime : N * (1 + t * N⁻¹) = t + N := by
    field_simp
    ring
  have hscale : 2 * Real.pi * (t + N) = (2 * Real.pi * N) * (1 + t * N⁻¹) := by
    rw [mul_assoc (2 * Real.pi), htime]
  have hden : 1 + t * N⁻¹ ≠ 0 := by
    intro h
    rw [h, mul_zero] at htime
    exact ht0 htime.symm
  have hfrac : (lam * y + lam ^ 2 * t / 2 - y ^ 2 * N⁻¹ / 2) / (1 + t * N⁻¹) =
      (lam * y * N + lam ^ 2 * t * N / 2 - y ^ 2 / 2) / (t + N) := by
    apply (div_eq_div_iff hden ht0).2
    have hmul : (lam * y + lam ^ 2 * t / 2 - y ^ 2 * N⁻¹ / 2) * N =
        lam * y * N + lam ^ 2 * t * N / 2 - y ^ 2 / 2 := by
      field_simp
    rw [← htime, ← mul_assoc, hmul]
  have hexponent : -((y - lam * N) ^ 2) / (2 * (t + N)) =
      -(lam ^ 2 * N) / 2 +
        (lam * y + lam ^ 2 * t / 2 - y ^ 2 * N⁻¹ / 2) / (1 + t * N⁻¹) := by
    rw [hfrac]
    field_simp [ht0]
    ring
  rw [HeatKernel.heat_eq_of_pos ht, hscale, Real.sqrt_mul (by positivity), hexponent,
    Real.exp_add, mul_inv]
  ring

-- The endpoint-dependent factor is continuous in the reciprocal time at zero.
private theorem tendsto_heat_ray_factor (lam t y : ℝ) :
    Tendsto (fun n : ℕ => (Real.sqrt (1 + t * ((n : ℝ) + 1)⁻¹))⁻¹ *
      Real.exp ((lam * y + lam ^ 2 * t / 2 - y ^ 2 * ((n : ℝ) + 1)⁻¹ / 2) /
        (1 + t * ((n : ℝ) + 1)⁻¹))) atTop (𝓝 (Real.exp (lam * y + lam ^ 2 * t / 2))) := by
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_rayTime
  have hden : Tendsto (fun u : ℝ => 1 + t * u) (𝓝 0) (𝓝 (1 + t * 0)) :=
    (show Continuous (fun u : ℝ => 1 + t * u) by fun_prop).tendsto 0
  have hnum : Tendsto (fun u : ℝ => lam * y + lam ^ 2 * t / 2 - y ^ 2 * u / 2)
      (𝓝 0) (𝓝 (lam * y + lam ^ 2 * t / 2 - y ^ 2 * 0 / 2)) :=
    (show Continuous (fun u : ℝ => lam * y + lam ^ 2 * t / 2 - y ^ 2 * u / 2) by
      fun_prop).tendsto 0
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hden
  have hinv := hsqrt.inv₀ (by simp)
  have hexp := (Real.continuous_exp.tendsto _).comp (hnum.div hden (by simp))
  simpa [Function.comp_def] using (hinv.mul hexp).comp hu

private theorem tendsto_heat_ray_ratio (lam s x t y : ℝ) :
    Tendsto (fun n : ℕ =>
      heat (t + ((n : ℝ) + 1)) (y - lam * ((n : ℝ) + 1)) /
      heat (s + ((n : ℝ) + 1)) (x - lam * ((n : ℝ) + 1))) atTop
      (𝓝 (Real.exp (heatCocycle lam ((s, x), (t, y))))) := by
  -- Take the ratio of the two endpoint-dependent limits.
  have h := (tendsto_heat_ray_factor lam t y).div (tendsto_heat_ray_factor lam s x)
    (Real.exp_ne_zero _)
  rw [← Real.exp_sub] at h
  have hlimit : (lam * y + lam ^ 2 * t / 2) - (lam * x + lam ^ 2 * s / 2) =
      heatCocycle lam ((s, x), (t, y)) := by
    change _ = lam * (y - x) + lam ^ 2 * (t - s) / 2
    ring
  rw [hlimit] at h
  apply h.congr'
  filter_upwards [eventually_ray_before s t] with n hn
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < s + ((n : ℝ) + 1) := by linarith only [hn.1]
  have ht : 0 < t + ((n : ℝ) + 1) := by linarith only [hn.2]
  rw [heat_ray_factor _ _ _ _ hN ht, heat_ray_factor _ _ _ _ hN hs]
  have hcommon :
      (Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)))⁻¹ *
        Real.exp (-(lam ^ 2 * ((n : ℝ) + 1)) / 2) ≠ 0 := by positivity
  exact (mul_div_mul_left _ _ hcommon).symm

private theorem nonzero_ray_limit (lam : ℝ) (hlam : lam ≠ 0) :
    is_dense_green_ratio_limit_v2 perturbedGreen lam (heatCocycle lam) := by
  intro q
  rcases q with ⟨⟨s, x⟩, ⟨t, y⟩⟩
  refine ⟨fun n => heat ((t : ℝ) + ((n : ℝ) + 1)) ((y : ℝ) - lam * ((n : ℝ) + 1)) /
      heat ((s : ℝ) + ((n : ℝ) + 1)) ((x : ℝ) - lam * ((n : ℝ) + 1)), ?_,
    tendsto_heat_ray_ratio lam s x t y⟩
  -- A nonzero ray eventually leaves the spatial support of the perturbation.
  have hfar : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ |lam * ((n : ℝ) + 1)| := by
    have h := (tendsto_rayTime.const_mul_atTop (abs_pos.mpr hlam)).eventually
      (eventually_ge_atTop 1)
    filter_upwards [h] with n hn
    have hN : 0 ≤ (n : ℝ) + 1 := by positivity
    rwa [abs_mul, abs_of_nonneg hN]
  filter_upwards [eventually_ray_before (s : ℝ) (t : ℝ), hfar] with n hn hfar
  refine ⟨hn.1, hn.2, perturbedGreen_pos _ _ _ _ hn.1, ?_⟩
  rw [perturbedGreen_eq, perturbedGreen_eq, max_eq_right (sub_nonpos.mpr hfar)]
  simp only [zero_mul, Real.exp_zero, mul_one, sub_neg_eq_add]

private theorem heatCocycle_signed_limit (D : Set ℝ) (lam : ℝ) (sig : BusemannSign)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    dense_signed_limit D (fun mu => heatCocycle mu.1) lam sig q (heatCocycle lam q) := by
  -- Both signs use the same polynomial in the slope.
  have hc : Continuous (fun mu : ℝ => heatCocycle mu q) := by
    change Continuous (fun mu : ℝ =>
      mu * (q.2.2 - q.1.2) + mu ^ 2 * (q.2.1 - q.1.1) / 2)
    fun_prop
  cases sig <;> exact ((hc.tendsto lam).mono_left nhdsWithin_le_nhds).comp tendsto_comap

private theorem zero_ray_fails :
    ¬ is_dense_green_ratio_limit perturbedGreen (0 : ℚ) (heatCocycle 0) := by
  intro h
  -- At equal times with positions zero and one the perturbation contributes exp(1).
  obtain ⟨v, hv, hlim⟩ := h ((0, 0), (0, 1))
  have hlim₁ : Tendsto v atTop (𝓝 1) := by
    simpa [heatCocycle, rationalCocycleEndpoint] using hlim
  have hheat := tendsto_heat_ray_ratio 0 0 0 0 1
  have hlim₂ : Tendsto v atTop (𝓝 (Real.exp 1)) := by
    have hmul := hheat.mul_const (Real.exp 1)
    have hvalue : heatCocycle 0 ((0, 0), (0, 1)) = 0 := by
      simp [heatCocycle]
    rw [hvalue, Real.exp_zero, one_mul] at hmul
    apply hmul.congr'
    filter_upwards [hv] with n hn
    obtain ⟨hrs, hrt, _, heq⟩ := hn
    rw [heq, perturbedGreen_eq, perturbedGreen_eq]
    simp [div_mul_eq_mul_div]
  have hne : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  exact hne.ne (tendsto_nhds_unique hlim₁ hlim₂)

/-- In the Busemann dense inventory's “Compatibility of the predicates” example for
`cor:what->w`, reconstruction holds on the nonzero rational slopes and the ratio limit fails
at slope zero. -/
theorem exists_original_noise_busemann_v2_without_rational_limits_provider :
    ∃ (D : Set ℝ)
      (P : Measure HermiteSobolev.HDual) (_ : IsProbabilityMeasure P)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann_v2 D P W Z B ∧ ¬ is_original_noise_busemann P W Z B := by
  -- Use all nonzero rational slopes and a deterministic field on the Dirac law.
  let D := rationalBusemannSlopes \ {0}
  let P : Measure HermiteSobolev.HDual := Measure.dirac 0
  let b : SignedCocycle := fun lam _ => heatCocycle lam
  have hdense : Dense D :=
    (Rat.denseRange_cast : Dense rationalBusemannSlopes).sdiff_singleton 0
  have hcount : D.Countable := (Set.countable_range (fun q : ℚ => (q : ℝ))).mono
    Set.sdiff_subset
  have hprob : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  refine ⟨D, P, hprob, fun _ _ => 0, fun _ => perturbedGreen, fun _ => b, ?_, ?_⟩
  · -- Both measurability clauses and the Green factorization use constant maps.
    refine ⟨hdense.nonempty, hcount, hdense, measurable_const, measurable_const,
      ⟨fun _ => b, measurable_const, fun _ => rfl⟩, ?_⟩
    exact Eventually.of_forall fun _ =>
      ⟨fun lam => nonzero_ray_limit lam.1 (by simpa using lam.2.2),
        heatCocycle_signed_limit D⟩
  · -- Completion preserves the almost-sure filter, which is pure at the Dirac point.
    intro h
    have hae : ∀ᵐ _ ∂P, is_dense_green_ratio_limit perturbedGreen 0 (heatCocycle 0) := by
      refine h.2.2.2.mono fun _ hw => ?_
      simpa only [Rat.cast_zero] using hw.1 0
    rw [show ae P = pure 0 from ae_dirac_eq 0] at hae
    exact zero_ray_fails (eventually_pure.mp hae)

end KPZErgodicity

end
