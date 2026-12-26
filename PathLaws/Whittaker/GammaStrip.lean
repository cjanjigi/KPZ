module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace PathLaws.Whittaker

private theorem integrable_euler_majorant {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (u - 1) * Real.exp (-(a * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := u - 1)
    (by linarith only [hu]) zero_lt_one ha
  simpa only [Real.rpow_one, neg_mul] using h

/-- The Euler integrand with a complex Laplace parameter has a real exponential majorant. -/
private theorem norm_euler_integrand (s a : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * Complex.exp (-(a * t))‖ =
      t ^ (s.re - 1) * Real.exp (-(a.re * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp only [sub_re, one_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private theorem aestronglyMeasurable_euler (s a : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t)))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine (continuousOn_of_forall_continuousAt ?_).mul (by fun_prop)
  intro t ht
  exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr ht)).comp
    continuous_ofReal.continuousAt

private theorem integrable_euler {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t))) (Ioi 0) := by
  refine (integrable_euler_majorant hs ha).mono' (aestronglyMeasurable_euler s a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_euler_integrand s a ht).le

/-- The Euler integral is holomorphic in the Laplace parameter on the right half-plane. -/
private theorem differentiableAt_euler {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re) :
    DifferentiableAt ℂ
      (fun b : ℂ => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(b * t))) a := by
  let U : Set ℂ := {b | a.re / 2 < b.re}
  let F := fun (b : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(b * t))
  let F' := fun (b : ℂ) (t : ℝ) => F b t * -(t : ℂ)
  have hU : U ∈ 𝓝 a := (isOpen_lt continuous_const continuous_re).mem_nhds
    (by change a.re / 2 < a.re; linarith only [ha])
  have hderiv (b : ℂ) (t : ℝ) : HasDerivAt (fun w => F w t) (F' b t) b := by
    simpa only [F, F', mul_assoc, one_mul, Pi.neg_apply, id_eq] using
      (((hasDerivAt_id b).mul_const (t : ℂ)).neg.cexp.const_mul ((t : ℂ) ^ (s - 1)))
  have hmeas : AEStronglyMeasurable (F' a) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_euler s a).mul (by fun_prop)
  -- The differentiated weight has one extra power of t, with a fixed exponential rate.
  have hbound : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ b ∈ U,
      ‖F' b t‖ ≤ t ^ s.re * Real.exp (-(a.re / 2 * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht b hb
    have ht' : 0 < t := ht
    have hb' : a.re / 2 ≤ b.re := le_of_lt hb
    have hpower : t ^ (s.re - 1) * t = t ^ s.re := by
      rw [← Real.rpow_add_one ht'.ne' _, sub_add_cancel]
    calc
      ‖F' b t‖ = t ^ s.re * Real.exp (-(b.re * t)) := by
        dsimp only [F', F]
        rw [norm_mul, norm_euler_integrand s b ht', norm_neg, norm_real,
          Real.norm_of_nonneg ht'.le, ← mul_right_comm, hpower]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb' ht'.le))) (by positivity)
  have hmajorant : IntegrableOn (fun t : ℝ => t ^ s.re * Real.exp (-(a.re / 2 * t))) (Ioi 0) := by
    have h := integrable_euler_majorant (u := s.re + 1) (by positivity) (half_pos ha)
    simpa only [add_sub_cancel_right] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall (aestronglyMeasurable_euler s)) (integrable_euler hs ha)
    hmeas hbound hmajorant (Eventually.of_forall fun t b _ => hderiv b t)).2.differentiableAt

/-- Astra §6, equation (8). The rotated Euler identity follows by continuation from positive
real scaling to the right half-plane, where both sides are holomorphic. -/
private theorem euler_integral_rotation {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t))) =
      Complex.exp (-Complex.log a * s) * Complex.Gamma s := by
  let H : Set ℂ := {b | 0 < b.re}
  let f := fun b : ℂ => ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(b * t))
  let g := fun b : ℂ => Complex.exp (-Complex.log b * s) * Complex.Gamma s
  have hH : IsOpen H := isOpen_lt continuous_const continuous_re
  -- Both sides are holomorphic for positive real part of the Laplace parameter.
  have hf : AnalyticOnNhd ℂ f H :=
    (show DifferentiableOn ℂ f H from
      fun _ hb => (differentiableAt_euler hs hb).differentiableWithinAt).analyticOnNhd hH
  have hg : AnalyticOnNhd ℂ g H := by
    apply DifferentiableOn.analyticOnNhd _ hH
    intro b hb
    exact (((differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hb))).neg.mul_const s).cexp
      |>.mul_const (Complex.Gamma s)).differentiableWithinAt
  -- Positive-real scaling gives agreement on a set accumulating at 1.
  have hreal (r : ℝ) (hr : 0 < r) : f (r : ℂ) = g (r : ℂ) := by
    change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-((r : ℂ) * t))) = _
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr]
    dsimp only [g]
    rw [one_div, inv_cpow_ofReal_nonneg hr.le, ← cpow_neg,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), mul_neg, neg_mul]
  have hlimit : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa only [ofReal_one] using continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Ioi 1))
  have hacc : (1 : ℂ) ∈ closure ({b | f b = g b} \ {(1 : ℂ)}) := by
    apply mem_closure_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with r hr
    have hr' : (1 : ℝ) < r := hr
    exact ⟨hreal r (zero_lt_one.trans hr'), by
      simpa only [mem_singleton_iff, ← ofReal_one, ofReal_inj] using hr'.ne'⟩
  exact ⟨integrable_euler hs ha, hf.eqOn_of_preconnected_of_mem_closure hg
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [H]) hacc ha⟩

/-- Astra §6, equation (8). Take absolute values on a ray of angle `θ` in the
right half-plane and evaluate the real Euler majorant. -/
private theorem gamma_norm_le_rotated {s : ℂ} (hs : 0 < s.re) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) :
    ‖Complex.Gamma s‖ ≤ Real.exp (-θ * s.im) *
      ((Real.cos θ)⁻¹ ^ s.re * Real.Gamma s.re) := by
  let a := Complex.exp ((θ : ℂ) * I)
  have hare : a.re = Real.cos θ := by
    dsimp only [a]
    rw [exp_mul_I, add_re, cos_ofReal_re, mul_re, I_re, I_im, sin_ofReal_im]
    ring
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hlog : Complex.log a = (θ : ℂ) * I := by
    dsimp only [a]
    rw [Complex.log_exp] <;> simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re,
      mul_one, mul_zero, add_zero]
    · linarith only [(abs_lt.mp hθ).1, Real.pi_pos]
    · linarith only [(abs_lt.mp hθ).2, Real.pi_pos]
  -- The rotated Jacobian and complex power combine into exp(i θ s).
  obtain ⟨_, hrotate⟩ := euler_integral_rotation hs (hare.symm ▸ hcos)
  have hΓ : Complex.Gamma s = Complex.exp ((θ : ℂ) * I * s) *
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t))) := by
    rw [hrotate, hlog, neg_mul, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, exp_zero, one_mul]
  have hphase : ‖Complex.exp ((θ : ℂ) * I * s)‖ = Real.exp (-θ * s.im) := by
    rw [norm_exp, mul_re, mul_re, mul_im]
    simp only [ofReal_re, I_re, ofReal_im, I_im, mul_zero, mul_one, add_zero, sub_zero,
      zero_mul, zero_sub, neg_mul]
  -- The absolute integrand is the real Euler integrand with rate cos θ.
  have hnorm : ‖∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-(a * t))‖ ≤
      (Real.cos θ)⁻¹ ^ s.re * Real.Gamma s.re := by
    rw [← one_div, ← Real.integral_rpow_mul_exp_neg_mul_Ioi hs hcos]
    apply norm_integral_le_of_norm_le (integrable_euler_majorant hs hcos)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_euler_integrand s a ht, hare]
  rw [hΓ, norm_mul, hphase]
  exact mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le

private theorem gamma_norm_strip (c C : ℝ) (hc : 0 < c) :
    ∃ A : ℝ, ∃ M : ℕ, 0 < A ∧ ∀ z : ℂ, c ≤ z.re → z.re ≤ C →
      ‖Complex.Gamma z‖ ≤ A * (1 + |z.im|)^M * Real.exp (-Real.pi * |z.im| / 2) := by
  have hcontinuous : ContinuousOn Real.Gamma (Icc c C) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun _ hx => hc.trans_le hx.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontinuous
  obtain ⟨M, hM⟩ := exists_nat_gt C
  refine ⟨Real.exp 1 * (Real.pi / 2)^M * max 1 B, M, by positivity, ?_⟩
  intro z hz₁ hz₂
  let V := 1 + |z.im|
  let δ := V⁻¹
  let θ := Real.pi / 2 - δ
  have hV : 1 ≤ V := le_add_of_nonneg_right (abs_nonneg _)
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hδ : 0 < δ := inv_pos.mpr hVpos
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ hV
  have hπ : 1 < Real.pi / 2 := by linarith only [Real.pi_gt_three]
  have hθ : 0 < θ := sub_pos.mpr (hδ₁.trans_lt hπ)
  have hθπ : θ < Real.pi / 2 := sub_lt_self _ hδ
  -- Use the ray with the sign of the imaginary part.
  let angle := if 0 ≤ z.im then θ else -θ
  have hangle : |angle| < Real.pi / 2 := by
    dsimp only [angle]
    split <;> simpa only [abs_neg, abs_of_pos hθ] using hθπ
  have hcos : Real.cos angle = Real.sin δ := by
    dsimp only [angle]
    split <;> simp only [Real.cos_neg, θ, Real.cos_pi_div_two_sub]
  have hphase : -angle * z.im = -θ * |z.im| := by
    dsimp only [angle]
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring
  have hzpos := hc.trans_le hz₁
  have hrot := gamma_norm_le_rotated hzpos hangle
  rw [hcos, hphase] at hrot
  -- The exponential remainder is bounded since δ times |Im z| is at most 1.
  have hδim : δ * |z.im| ≤ 1 := by
    rw [show δ * |z.im| = |z.im| / V by simp only [δ, div_eq_mul_inv, mul_comm]]
    exact (div_le_one hVpos).mpr (le_add_of_nonneg_left zero_le_one)
  have hexp : Real.exp (-θ * |z.im|) ≤
      Real.exp 1 * Real.exp (-Real.pi * |z.im| / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      -θ * |z.im| = δ * |z.im| + (-Real.pi * |z.im| / 2) := by dsimp only [θ]; ring
      _ ≤ _ := add_le_add hδim le_rfl
  -- The linear lower bound for sin δ gives the polynomial loss.
  have hsin := Real.mul_le_sin hδ.le (hδ₁.trans hπ.le)
  have hsinpos : 0 < Real.sin δ :=
    (mul_pos (div_pos (by norm_num) Real.pi_pos) hδ).trans_le hsin
  have hinv : (Real.sin δ)⁻¹ ≤ Real.pi / 2 * V := by
    calc
      (Real.sin δ)⁻¹ ≤ (2 / Real.pi * δ)⁻¹ :=
        inv_anti₀ (mul_pos (div_pos (by norm_num) Real.pi_pos) hδ) hsin
      _ = _ := by rw [mul_inv, inv_div, show δ⁻¹ = V by simp only [δ, inv_inv]]
  have hbase : 1 ≤ Real.pi / 2 * V := one_le_mul_of_one_le_of_one_le hπ.le hV
  have hpow : (Real.sin δ)⁻¹ ^ z.re ≤ (Real.pi / 2)^M * V^M := by
    calc
      (Real.sin δ)⁻¹ ^ z.re ≤ (Real.pi / 2 * V) ^ z.re :=
        Real.rpow_le_rpow (inv_nonneg.mpr hsinpos.le) hinv hzpos.le
      _ ≤ (Real.pi / 2 * V) ^ (M : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase (hz₂.trans hM.le)
      _ = _ := by rw [Real.rpow_natCast, mul_pow]
  have hΓ : Real.Gamma z.re ≤ max 1 B :=
    (Real.le_norm_self _).trans ((hB _ ⟨hz₁, hz₂⟩).trans (le_max_right _ _))
  calc
    ‖Complex.Gamma z‖ ≤ _ := hrot
    _ ≤ (Real.exp 1 * Real.exp (-Real.pi * |z.im| / 2)) *
        (((Real.pi / 2)^M * V^M) * max 1 B) :=
      mul_le_mul hexp (mul_le_mul hpow hΓ (Real.Gamma_pos_of_pos hzpos).le (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Polynomial-loss Gamma strip estimates in Astra (8), via rotation of Euler's integral. -/
theorem gamma_strip (c C : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ A : ℝ, ∃ M : ℕ, 0 < A ∧ ∀ z : ℂ, c ≤ z.re → z.re ≤ C →
      ‖iteratedDeriv k Complex.Gamma z‖ ≤
        A * (1 + |z.im|)^M * Real.exp (-Real.pi * |z.im| / 2) := by
  let r := min (c / 2) 1
  have hr : 0 < r := lt_min (half_pos hc) zero_lt_one
  obtain ⟨A, M, hA, hΓ⟩ := gamma_norm_strip (c / 2) (C + 1) (half_pos hc)
  refine ⟨(k.factorial : ℝ) * (A * 2^M * Real.exp (Real.pi / 2)) / r^k, M,
    by positivity, ?_⟩
  intro z hz₁ hz₂
  -- A fixed disk about any point of the strip stays away from all Gamma poles.
  have hd : DifferentiableOn ℂ Complex.Gamma (closedBall z r) := by
    intro w hw
    have hre := (abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.mp hw)
    have hlo := (abs_le.mp hre).1
    rw [sub_re] at hlo
    have hr₁ : r ≤ c / 2 := min_le_left _ _
    have hwpos : 0 < w.re := by linarith only [hlo, hr₁, hz₁, hc]
    refine (Complex.differentiableAt_Gamma w (fun m hm => ?_)).differentiableWithinAt
    have hm' := congrArg Complex.re hm
    rw [neg_re, ← ofReal_natCast, ofReal_re] at hm'
    exact (not_le_of_gt hwpos) (hm'.trans_le (neg_nonpos.mpr (Nat.cast_nonneg m)))
  -- On the Cauchy circle the growth and decay factors change by fixed constants.
  have hcircle : ∀ w ∈ sphere z r, ‖Complex.Gamma w‖ ≤
      A * 2^M * Real.exp (Real.pi / 2) *
        (1 + |z.im|)^M * Real.exp (-Real.pi * |z.im| / 2) := by
    intro w hw
    have hn := mem_sphere_iff_norm.mp hw
    have hre := abs_le.mp ((abs_re_le_norm (w - z)).trans hn.le)
    have him := (abs_im_le_norm (w - z)).trans hn.le
    rw [sub_im] at him
    have h₁ : |w.im| ≤ |z.im| + r :=
      sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub w.im z.im).trans him)
    have h₂ : |z.im| ≤ |w.im| + r := by
      have h := abs_sub_abs_le_abs_sub z.im w.im
      rw [abs_sub_comm] at h
      exact sub_le_iff_le_add'.mp (h.trans him)
    have hr₁ : r ≤ c / 2 := min_le_left _ _
    have hr₂ : r ≤ 1 := min_le_right _ _
    have hw₁ : c / 2 ≤ w.re := by
      have h := hre.1
      rw [sub_re] at h
      linarith only [h, hr₁, hz₁]
    have hw₂ : w.re ≤ C + 1 := by
      have h := hre.2
      rw [sub_re] at h
      linarith only [h, hr₂, hz₂]
    have hp : (1 + |w.im|)^M ≤ 2^M * (1 + |z.im|)^M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith only [h₁, hr₂, abs_nonneg z.im]) _
    have he : Real.exp (-Real.pi * |w.im| / 2) ≤
        Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |z.im| / 2) := by
      rw [← Real.exp_add]
      have h := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add le_rfl hr₂)) Real.pi_pos.le
      apply Real.exp_le_exp.mpr
      rw [mul_add, mul_one] at h
      linarith only [h]
    calc
      ‖Complex.Gamma w‖ ≤ _ := hΓ w hw₁ hw₂
      _ ≤ (A * (2^M * (1 + |z.im|)^M)) *
          (Real.exp (Real.pi / 2) * Real.exp (-Real.pi * |z.im| / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp hA.le) he (by positivity) (by positivity)
      _ = _ := by ring
  calc
    ‖iteratedDeriv k Complex.Gamma z‖ ≤ _ :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
        (hd.mono closure_ball_subset_closedBall).diffContOnCl hcircle
    _ = _ := by ring

private theorem gamma_norm_le_add_nat {w : ℂ} (hw : 1 ≤ |w.im|) (n : ℕ) :
    ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero, le_rfl]
  | succ n ih =>
    -- Each recurrence factor has norm at least the absolute imaginary part.
    have hnorm : 1 ≤ ‖w + (n : ℂ)‖ := by
      apply le_trans _ (abs_im_le_norm _)
      simpa only [add_im, natCast_im, add_zero] using hw
    have hn : w + (n : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact (not_le_of_gt zero_lt_one) hnorm
    apply ih.trans
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hnorm

private theorem norm_sin_le_exp_abs_im (w : ℂ) :
    ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have hp : (w * I).re = -w.im := by simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub]
  have hm : (-w * I).re = w.im := by rw [neg_mul, neg_re, hp, neg_neg]
  -- Take the triangle inequality in the exponential formula for sine.
  calc
    ‖Complex.sin w‖ = ‖Complex.exp (-w * I) - Complex.exp (w * I)‖ / 2 := by
      rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-w * I)‖ + ‖Complex.exp (w * I)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ _ := by
      rw [norm_exp, norm_exp, hp, hm]
      have h₁ := Real.exp_le_exp.mpr (le_abs_self w.im)
      have h₂ := Real.exp_le_exp.mpr (neg_le_abs w.im)
      linarith only [h₁, h₂]

private theorem reciprocal_gamma_eq_reflection {z : ℂ} (hz : z.im ≠ 0) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ : Complex.Gamma z ≠ 0 := by
    refine Complex.Gamma_ne_zero fun n hn => hz ?_
    simpa only [neg_im, natCast_im, neg_zero] using congrArg Complex.im hn
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h
    have him := congrArg Complex.im hn
    simp only [mul_im, ofReal_re, ofReal_im, intCast_im, mul_zero, zero_mul, add_zero]
      at him
    exact hz ((mul_eq_zero.mp him).resolve_left Real.pi_ne_zero)
  have href := (eq_div_iff hsin).mp (Complex.Gamma_mul_Gamma_one_sub z)
  apply (eq_div_iff hpi).mpr
  calc
    (Complex.Gamma z)⁻¹ * (Real.pi : ℂ) =
        ((Complex.Gamma z)⁻¹ * Complex.Gamma z) *
          (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z)) := by
      calc
        _ = (Complex.Gamma z)⁻¹ *
            (Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (Real.pi * z)) :=
          congrArg ((Complex.Gamma z)⁻¹ * ·) href.symm
        _ = _ := by ring
    _ = _ := by rw [inv_mul_cancel₀ hΓ, one_mul]

/-- The corresponding strip estimate for reciprocal Gamma, Astra §6. -/
theorem reciprocal_gamma_strip (c C : ℝ) :
    ∃ A : ℝ, ∃ M : ℕ, 0 < A ∧ ∀ z : ℂ, c ≤ z.re → z.re ≤ C →
      ‖(Complex.Gamma z)⁻¹‖ ≤ A * (1 + |z.im|)^M * Real.exp (Real.pi * |z.im| / 2) := by
  -- Choose one recurrence shift that puts the reflected strip in the right half-plane.
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hpos : 0 < 1 - C + (n : ℝ) := by linarith only [hn]
  obtain ⟨A, M, hA, hΓ⟩ := gamma_norm_strip (1 - C + n) (1 - c + n) hpos
  -- On the bounded part of the strip the entire reciprocal is uniformly bounded.
  let R := max |c| |C| + 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨max 1 B + A / Real.pi, M, by positivity, ?_⟩
  intro z hz₁ hz₂
  by_cases him : 1 ≤ |z.im|
  · -- Reflect, shift by recurrence, and combine the two exponential rates.
    have hz : z.im ≠ 0 := by
      intro h
      rw [h, abs_zero] at him
      exact (not_le_of_gt zero_lt_one) him
    have hwre : (1 - z + (n : ℂ)).re = 1 - z.re + n := by
      simp only [add_re, sub_re, one_re, natCast_re]
    have hwim : |(1 - z + (n : ℂ)).im| = |z.im| := by
      simp only [add_im, sub_im, one_im, natCast_im, add_zero, zero_sub, abs_neg]
    have hshift := hΓ (1 - z + n) (by rw [hwre]; linarith only [hz₂])
      (by rw [hwre]; linarith only [hz₁])
    rw [hwim] at hshift
    have hrefl := gamma_norm_le_add_nat (w := 1 - z)
      (by simpa only [sub_im, one_im, zero_sub, abs_neg] using him) n
    have hsin := norm_sin_le_exp_abs_im ((Real.pi : ℂ) * z)
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
      abs_of_nonneg Real.pi_pos.le] at hsin
    calc
      ‖(Complex.Gamma z)⁻¹‖ =
          ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (Real.pi * z)‖ / Real.pi := by
        rw [reciprocal_gamma_eq_reflection hz, norm_div, norm_mul, Complex.norm_of_nonneg
          Real.pi_pos.le]
      _ ≤ (A * (1 + |z.im|)^M * Real.exp (-Real.pi * |z.im| / 2)) *
          Real.exp (Real.pi * |z.im|) / Real.pi :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hrefl.trans hshift) hsin (norm_nonneg _) (by positivity)) Real.pi_pos.le
      _ = (A / Real.pi) * (1 + |z.im|)^M * Real.exp (Real.pi * |z.im| / 2) := by
        rw [mul_assoc (A * (1 + |z.im|)^M), ← Real.exp_add]
        rw [show -Real.pi * |z.im| / 2 + Real.pi * |z.im| = Real.pi * |z.im| / 2 by ring]
        ring
      _ ≤ _ := by
        have h : A / Real.pi ≤ max 1 B + A / Real.pi := le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
          (by positivity)
  · have hreal : |z.re| ≤ max |c| |C| := by
      refine abs_le.mpr ⟨?_, hz₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c).trans hz₁)
    have hzball : z ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_iff_norm, sub_zero]
      exact (norm_le_abs_re_add_abs_im z).trans (add_le_add hreal (le_of_not_ge him))
    have hpoly : 1 ≤ (1 + |z.im|)^M := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have hexp : 1 ≤ Real.exp (Real.pi * |z.im| / 2) := Real.one_le_exp (by positivity)
    calc
      ‖(Complex.Gamma z)⁻¹‖ ≤ B := hB z hzball
      _ ≤ max 1 B + A / Real.pi := (le_max_right _ _).trans
        (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hpoly hexp) |>.trans_eq (by ring)

end PathLaws.Whittaker
