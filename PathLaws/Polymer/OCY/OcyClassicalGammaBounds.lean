module

public import PathLaws.Polymer.OCY.OcyFredholmAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Convex.Jensen
public import PathLaws.Measure.ComplexFredholmSeries
public import PathLaws.Whittaker.GammaRatio
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZErgodicity.GridTail

private theorem norm_gamma_le_gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  have h := PathLaws.Whittaker.gamma_norm_real_shift z.re z.im hz
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos hz)] at h
  have he : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm, Complex.re_add_im]
  rwa [he] at h

private theorem norm_gamma_le_of_re_Icc {z : ℂ} (hz : z.re ∈ Icc (1 : ℝ) 2) :
    ‖Complex.Gamma z‖ ≤ 1 := by
  refine (norm_gamma_le_gamma_re (zero_lt_one.trans_le hz.1)).trans ?_
  simpa only [Real.Gamma_one, Real.Gamma_two, max_self] using
    Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num : (1 : ℝ) ∈ Ioi 0)
      (by norm_num : (2 : ℝ) ∈ Ioi 0) hz

private theorem norm_gamma_le_norm_gamma_add_nat (z : ℂ) (hz : 1 ≤ |z.im|) (m : ℕ) :
    ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + m)‖ := by
  -- Each recurrence factor has norm at least one.
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : |(z + (m : ℂ)).im| = |z.im| := by simp
    have hn := (hz.trans_eq hi.symm).trans (Complex.abs_im_le_norm (z + m))
    have hne : z + (m : ℂ) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]
    exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) hn)

/-- BCF `kuineq1`. Gamma is uniformly bounded on the original open V. -/
theorem bcf_outer_gamma_uniform :
    ∃ C ≥ 1, ∀ r : ℝ, ‖Complex.Gamma (bcfOcyContour r).1‖ ≤ C := by
  -- Compactness handles the middle; recurrence moves the tails into the strip [1, 2].
  let φ := Real.pi / 8
  have hφ₀ : 0 < φ := by dsimp [φ]; positivity
  have hφ₁ : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₁⟩
  have hv (r : ℝ) : (bcfOcyContour r).1 = ((1 - Real.cos φ * |r| : ℝ) : ℂ) +
      (Real.sin φ * r : ℝ) * Complex.I := rfl
  have hre (r : ℝ) : (bcfOcyContour r).1.re ≤ 1 := by
    rw [hv, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero, sub_le_self_iff]
    exact mul_nonneg hcos.le (abs_nonneg r)
  let f (r : ℝ) := ‖Complex.Gamma (bcfOcyContour r).1‖
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    have hvcont : Continuous (fun t => (bcfOcyContour t).1) := by simp_rw [hv]; fun_prop
    apply ContinuousAt.norm
    refine (Complex.continuousAt_Gamma _ fun k hk => ?_).comp hvcont.continuousAt
    rw [hv] at hk
    have hr : r = 0 := by
      have h := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add, Complex.neg_im, Complex.natCast_im, neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hsin.ne'
    have hr' := congrArg Complex.re hk
    simp only [hr, abs_zero, mul_zero, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
      add_zero, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr'
    linarith only [hr', Nat.cast_nonneg (α := ℝ) k]
  let R := (Real.sin φ)⁻¹
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hf.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun r => ?_⟩
  by_cases hr : |r| ≤ R
  · exact (hM (mem_image_of_mem f (abs_le.mp hr))).trans (le_max_right _ _)
  let z := (bcfOcyContour r).1
  have hi : 1 ≤ |z.im| := by
    dsimp [z]; rw [hv]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add, abs_mul, abs_of_pos hsin]
    exact (inv_le_iff_one_le_mul₀' hsin).1 (not_le.mp hr).le
  let m := ⌈1 - z.re⌉₊
  have hm₀ := Nat.le_ceil (1 - z.re)
  have hm₁ := Nat.ceil_lt_add_one (sub_nonneg.mpr (hre r))
  have hz : (z + (m : ℂ)).re ∈ Icc (1 : ℝ) 2 := by
    simp only [mem_Icc, Complex.add_re, Complex.natCast_re, m]
    constructor <;> linarith only [hm₀, hm₁]
  exact ((norm_gamma_le_norm_gamma_add_nat z hi m).trans (norm_gamma_le_of_re_Icc hz)).trans
    (le_max_left _ _)

private theorem norm_inv_gamma_add_nat_le {z : ℂ} (hz : 1 / 2 ≤ z.re) (m : ℕ) :
    ‖(Complex.Gamma (z + m))⁻¹‖ ≤ 2 * ‖(Complex.Gamma z)⁻¹‖ := by
  -- The first recurrence factor costs at most two; subsequent factors cost at most one.
  cases m with
  | zero => simp only [Nat.cast_zero, add_zero]; linarith [norm_nonneg (Complex.Gamma z)⁻¹]
  | succ m =>
    induction m with
    | zero =>
      have hh : 1 / 2 ≤ ‖z‖ := hz.trans (Complex.re_le_norm _)
      have hp : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hh
      rw [Nat.zero_add, Nat.cast_one, Complex.Gamma_add_one _ (norm_pos_iff.mp hp), mul_inv,
        norm_mul, norm_inv]
      have htwo : ‖z‖⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀' hp).2 (by linarith only [hh])
      exact mul_le_mul_of_nonneg_right htwo (norm_nonneg (Complex.Gamma z)⁻¹)
    | succ m ih =>
      have hh : 1 ≤ ‖z + ((m + 1 : ℕ) : ℂ)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
        linarith only [hz, Nat.cast_nonneg (α := ℝ) m]
      have hp : 0 < ‖z + ((m + 1 : ℕ) : ℂ)‖ := zero_lt_one.trans_le hh
      calc
        _ = ‖(Complex.Gamma (z + (m + 1 : ℕ)))⁻¹‖ * ‖z + (m + 1 : ℕ)‖⁻¹ := by
          rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (norm_pos_iff.mp hp),
            mul_inv, norm_mul, norm_inv, mul_comm]
        _ ≤ ‖(Complex.Gamma (z + (m + 1 : ℕ)))⁻¹‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hh)
        _ ≤ _ := ih

private theorem norm_inv_gamma_le_on_strip (δ : ℝ) :
    ∃ C ≥ 1, ∀ z : ℂ, 1 / 2 ≤ z.re → |z.im| ≤ δ → ‖(Complex.Gamma z)⁻¹‖ ≤ C := by
  -- Reduce the unbounded strip to a compact rectangle by integer shifts.
  let f (p : ℝ × ℝ) := ‖(Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖
  have hf : Continuous f := (Complex.differentiable_one_div_Gamma.continuous.comp
    (show Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) by fun_prop)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-δ) δ)).bddAbove_image hf.continuousOn
  refine ⟨max 1 (2 * C), le_max_left _ _, fun z hz hi => ?_⟩
  let m := ⌊z.re - 1 / 2⌋₊
  let w := z - (m : ℂ)
  have hwm : w + m = z := sub_add_cancel _ _
  have hr : w.re ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    simp only [w, mem_Icc, Complex.sub_re, Complex.natCast_re]
    have h₀ := Nat.floor_le (show 0 ≤ z.re - 1 / 2 by linarith only [hz])
    have h₁ := Nat.lt_floor_add_one (z.re - 1 / 2)
    constructor <;> linarith only [h₀, h₁]
  have him : w.im ∈ Icc (-δ) δ := by simpa [w] using abs_le.mp hi
  have hw : (w.re, w.im) ∈ Icc (1 / 2 : ℝ) (3 / 2) ×ˢ Icc (-δ) δ := ⟨hr, him⟩
  have h := hC (mem_image_of_mem f hw)
  have hΓ : ‖(Complex.Gamma w)⁻¹‖ ≤ C := by
    simpa only [f, Complex.re_add_im] using h
  rw [← hwm]
  exact ((norm_inv_gamma_add_nat_le hr.1 m).trans (by gcongr)).trans (le_max_right _ _)

private theorem norm_betaIntegral_le_two (z w : ℂ) (hz : 1 ≤ z.re) (hw : 1 / 2 ≤ w.re) :
    ‖Complex.betaIntegral z w‖ ≤ 2 := by
  -- Dominate the beta integral by the integrable function (1 - x)^(-1/2).
  let f (x : ℝ) := (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (w - 1)
  let g (x : ℝ) := (1 - x) ^ (-(1 / 2) : ℝ)
  have hf : IntervalIntegrable f volume 0 1 :=
    Complex.betaIntegral_convergent (zero_lt_one.trans_le hz) (by linarith only [hw])
  have hg : IntervalIntegrable g volume 0 1 := by
    simpa only [g, sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(1 / 2)) (by norm_num)).comp_sub_left 1).symm
  have hnorm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖f x‖ ≤ g x := by
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    dsimp only [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_cpow_eq_rpow_re_of_pos hx',
      Complex.sub_re, Complex.sub_re, Complex.ofReal_re]
    calc
      _ ≤ 1 * g x := mul_le_mul (Real.rpow_le_one hx.1.le hx.2.le (sub_nonneg.mpr hz))
        (Real.rpow_le_rpow_of_exponent_ge hx' (by linarith only [hx.1]) (by linarith only [hw]))
        (Real.rpow_nonneg hx'.le _) zero_le_one
      _ = _ := one_mul _
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf.norm hg hnorm
    _ = 2 := by
      dsimp [g]
      rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ (-(1 / 2) : ℝ)) 1,
        sub_self, sub_zero,
        integral_rpow (Or.inl (by norm_num)), show (-(1 / 2 : ℝ) + 1) = 1 / 2 by ring,
        Real.one_rpow, Real.zero_rpow (by norm_num)]
      norm_num

private theorem norm_gamma_ratio_shift_le (z w : ℂ) (hz : z.im ≠ 0) (hw : (z + w).im ≠ 0)
    (m : ℕ) : ‖Complex.Gamma z / Complex.Gamma (z + w)‖ ≤
    Real.exp (m * (‖w‖ / |z.im|)) * ‖Complex.Gamma (z + m) / Complex.Gamma (z + m + w)‖ := by
  -- Iterate the recurrence, bounding each ratio of linear factors exponentially.
  induction m with
  | zero => simp
  | succ m ih =>
    let s := z + (m : ℂ)
    have hs : s.im = z.im := by simp [s]
    have hsw : (s + w).im = (z + w).im := by simp only [Complex.add_im, hs]
    have hn : s ≠ 0 := fun h => hz (by rw [← hs, h, Complex.zero_im])
    have hn' : s + w ≠ 0 := fun h => hw (by rw [← hsw, h, Complex.zero_im])
    have hd : 0 < |z.im| := abs_pos.mpr hz
    have hratio : ‖s + w‖ / ‖s‖ ≤ Real.exp (‖w‖ / |z.im|) := calc
      _ ≤ (‖s‖ + ‖w‖) / ‖s‖ := div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = 1 + ‖w‖ / ‖s‖ := by rw [add_div, div_self (norm_ne_zero_iff.mpr hn)]
      _ ≤ 1 + ‖w‖ / |z.im| := by gcongr; rw [← hs]; exact Complex.abs_im_le_norm s
      _ ≤ _ := Real.add_one_le_exp _ |> (by simpa only [add_comm] using ·)
    have hrec : Complex.Gamma s / Complex.Gamma (s + w) =
        (s + w) / s * (Complex.Gamma (s + 1) / Complex.Gamma (s + 1 + w)) := by
      rw [show s + 1 + w = s + w + 1 by ring, Complex.Gamma_add_one _ hn,
        Complex.Gamma_add_one _ hn']
      simp only [div_eq_mul_inv, mul_inv]
      field_simp
    calc
      _ ≤ Real.exp (m * (‖w‖ / |z.im|)) * ‖Complex.Gamma s / Complex.Gamma (s + w)‖ := ih
      _ ≤ Real.exp (m * (‖w‖ / |z.im|)) * (Real.exp (‖w‖ / |z.im|) *
          ‖Complex.Gamma (s + 1) / Complex.Gamma (s + 1 + w)‖) := by
        rw [hrec, norm_mul, norm_div]; gcongr
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul]
        simp only [s, Nat.cast_add, Nat.cast_one]
        ac_rfl

/-- BCF `kuineq1`, Step 1: the approved replacement for the paper's constant
Gamma-ratio bound permits growth `C * exp (K * s.re)`. Recurrence and the beta
integral yield this bound uniformly over rays with a common slope bound; the
detour phase absorbs the exponential growth in the subsequent argument. -/
theorem bcf_detour_ratio_bound_of_ray (L δ : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ C ≥ 1, ∃ K ≥ 0, ∀ v s : ℂ, 1 - L * |v.im| ≤ v.re → v.re ≤ 1 →
      max 1 (δ + 1) ≤ |v.im| → 1 / 2 ≤ s.re → |s.im| ≤ δ →
      ‖Complex.Gamma v / Complex.Gamma (v + s)‖ ≤ C * Real.exp (K * s.re) := by
  -- Shift v into the right half-plane, use the beta integral, and control the shift cost.
  obtain ⟨C, hC, hΓ⟩ := norm_inv_gamma_le_on_strip δ
  let K := (L + 1) * (1 + 2 * δ)
  refine ⟨2 * C, by linarith only [hC], K, by dsimp [K]; positivity,
    fun v s hleft hright hlarge hs him => ?_⟩
  have hv : 0 < |v.im| := zero_lt_one.trans_le ((le_max_left _ _).trans hlarge)
  have hvs : (v + s).im ≠ 0 := by
    intro h
    have heq : v.im = -s.im := by rw [Complex.add_im] at h; linarith only [h]
    have hh := (le_max_right (1 : ℝ) (δ + 1)).trans hlarge
    rw [heq, abs_neg] at hh
    linarith only [hh, him]
  let m := ⌈1 - v.re⌉₊
  have hm₀ := Nat.le_ceil (1 - v.re)
  have hm₁ : (m : ℝ) ≤ L * |v.im| + 1 := by
    have h := Nat.ceil_lt_add_one (sub_nonneg.mpr hright)
    change (m : ℝ) < 1 - v.re + 1 at h
    linarith only [h, hleft]
  have hvs_re : 1 ≤ (v + (m : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]; linarith only [hm₀]
  have hratio : ‖Complex.Gamma (v + (m : ℂ)) / Complex.Gamma (v + (m : ℂ) + s)‖ ≤ 2 * C := by
    have hpos : 0 < s.re := by linarith only [hs]
    have hβ := Complex.betaIntegral_eq_Gamma_mul_div (v + m) s (zero_lt_one.trans_le hvs_re) hpos
    rw [show Complex.Gamma (v + (m : ℂ)) / Complex.Gamma (v + (m : ℂ) + s) =
      Complex.betaIntegral (v + (m : ℂ)) s * (Complex.Gamma s)⁻¹ by
        rw [hβ, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hpos),
          mul_one]]
    rw [norm_mul]
    exact mul_le_mul (norm_betaIntegral_le_two _ _ hvs_re hs) (hΓ _ hs him) (norm_nonneg _) (by norm_num)
  have hnorm : ‖s‖ ≤ (1 + 2 * δ) * s.re := calc
    _ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ s.re + |s.im| := by
      simpa [norm_mul, abs_of_nonneg (show 0 ≤ s.re by linarith only [hs])] using
        norm_add_le (s.re : ℂ) ((s.im : ℂ) * Complex.I)
    _ ≤ _ := by nlinarith only [him, mul_le_mul_of_nonneg_left hs hδ.le]
  have hm : (m : ℝ) / |v.im| ≤ L + 1 := by
    apply (div_le_iff₀ hv).2
    have hv₁ : 1 ≤ |v.im| := (le_max_left _ _).trans hlarge
    rw [add_mul, one_mul]
    linarith only [hm₁, hv₁]
  calc
    _ ≤ Real.exp (m * (‖s‖ / |v.im|)) * ‖Complex.Gamma (v + m) / Complex.Gamma (v + m + s)‖ :=
      norm_gamma_ratio_shift_le v s (abs_pos.mp hv) hvs m
    _ ≤ Real.exp (K * s.re) * (2 * C) := by
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) hratio (norm_nonneg _) (Real.exp_pos _).le
      rw [← mul_div_assoc, mul_comm (m : ℝ), mul_div_assoc]
      dsimp [K]
      exact (mul_le_mul hnorm hm (by positivity) (by positivity)).trans_eq (by ring)
    _ = _ := mul_comm _ _

/-- BCF `eqnest`. A uniform exponential bounds reciprocal Gamma on real part two. -/
theorem norm_inv_gamma_of_re_two {z : ℂ} (hz : z.re = 2) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (Real.pi * |z.im|) := by
  -- Reflection at the imaginary axis and the two Gamma recurrences give the bound.
  let a : ℂ := (z.im : ℂ) * Complex.I
  have ha : a.im = z.im := by simp [a]
  have haz : a + 1 + 1 = z := by
    apply Complex.ext <;> norm_num [a, hz]
  by_cases hy : z.im = 0
  · have heq : z = 2 := Complex.ext (by simpa using hz) (by simpa using hy)
    simp [heq]
  have ha0 : a ≠ 0 := fun h => hy (by simpa [h] using ha.symm)
  have ha1r : (a + 1).re = 1 := by simp [a]
  have ha1 : a + 1 ≠ 0 := Complex.slitPlane_ne_zero (Or.inl (by rw [ha1r]; norm_num))
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (s := z) (by rw [hz]; norm_num)
  have href := Complex.Gamma_mul_Gamma_one_sub a
  have hsin : ‖Complex.sin (Real.pi * a)‖ = Real.sinh (Real.pi * |z.im|) := by
    rw [show (Real.pi : ℂ) * a = ((Real.pi * z.im : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sin_mul_I, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs, Real.abs_sinh, abs_mul,
      abs_of_pos Real.pi_pos]
  rw [← haz, Complex.Gamma_add_one _ ha1, Complex.Gamma_add_one _ ha0] at hΓ
  have hprod := congrArg norm href
  rw [norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le, hsin] at hprod
  have hsa : 0 < Real.pi * |z.im| := mul_pos Real.pi_pos (abs_pos.mpr hy)
  have hsinh := Real.sinh_pos_iff.mpr hsa
  have hsinh_le : Real.sinh (Real.pi * |z.im|) ≤
      (Real.pi * |z.im|) * Real.exp (Real.pi * |z.im|) := by
    set x := Real.pi * |z.im|
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * x)) (Real.exp_pos x).le
    rw [← Real.exp_add, show -2 * x + x = -x by ring] at h
    rw [Real.sinh_eq]
    linarith only [h]
  have hab : ‖a‖ = |z.im| := by simp [a, Complex.norm_real]
  have han : 1 ≤ ‖a + 1‖ := ha1r ▸ Complex.re_le_norm (a + 1)
  conv_lhs => rw [← haz, Complex.Gamma_add_one _ ha1, Complex.Gamma_add_one _ ha0,
    norm_inv, norm_mul, norm_mul, hab]
  have hnonzero : ‖a + 1‖ * (|z.im| * ‖Complex.Gamma a‖) ≠ 0 := by
    simpa only [norm_mul, hab, norm_ne_zero_iff] using (norm_ne_zero_iff.mpr hΓ)
  rw [inv_le_iff_one_le_mul₀' (lt_of_le_of_ne (by positivity) hnonzero.symm)]
  have hG : ‖Complex.Gamma (1 - a)‖ ≤ 1 := by
    simpa [a] using norm_gamma_le_gamma_re (z := 1 - a) (by simp [a])
  have hle := (div_le_iff₀ hsinh).1
    (hprod.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) hG))
  have hmul := mul_le_mul_of_nonneg_left hsinh_le (norm_nonneg (Complex.Gamma a))
  have h₁ : 1 ≤ |z.im| * ‖Complex.Gamma a‖ * Real.exp (Real.pi * |z.im|) := by
    apply (le_of_mul_le_mul_left ?_ Real.pi_pos)
    nlinarith only [hle, hmul]
  calc
    1 ≤ |z.im| * ‖Complex.Gamma a‖ * Real.exp (Real.pi * |z.im|) := h₁
    _ ≤ ‖a + 1‖ * (|z.im| * ‖Complex.Gamma a‖) * Real.exp (Real.pi * |z.im|) :=
      le_mul_of_one_le_left (by positivity) han |>.trans_eq (by ring)


end KPZErgodicity.GridTail
