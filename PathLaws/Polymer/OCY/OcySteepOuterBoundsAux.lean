module

public import PathLaws.Polymer.OCY.OcyFredholmAsymptotics

@[expose] public section

/-! # Centered phase derivatives for the BCF outer contour -/

namespace KPZErgodicity.GridTail

open Set Filter
open scoped Topology

noncomputable section

private theorem digamma_difference {z x : ℂ} (hz : ∀ m : ℕ, z ≠ -m)
    (hx : ∀ m : ℕ, x ≠ -m) :
    Summable (fun n : ℕ => (x + n)⁻¹ - (z + n)⁻¹) ∧
      Complex.digamma z - Complex.digamma x = ∑' n : ℕ, ((x + n)⁻¹ - (z + n)⁻¹) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (-z.re) (-x.re))
  have hz' : 0 < (z + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith only [(le_max_left _ _).trans_lt hk]
  have hx' : 0 < (x + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith only [(le_max_right _ _).trans_lt hk]
  obtain ⟨hsz, hdz⟩ := bcf_digamma_series hz'
  obtain ⟨hsx, hdx⟩ := bcf_digamma_series hx'
  let f (n : ℕ) := (x + (n : ℂ))⁻¹ - (z + (n : ℂ))⁻¹
  have heq (n : ℕ) :
      (((n : ℂ) + 1)⁻¹ - ((z + k) + n)⁻¹) -
        (((n : ℂ) + 1)⁻¹ - ((x + k) + n)⁻¹) = f (n + k) := by
    simp only [f, Nat.cast_add]
    abel_nf
  have htail : Summable (fun n : ℕ => f (n + k)) := (hsz.sub hsx).congr heq
  have hs := (summable_nat_add_iff k).1 htail
  refine ⟨hs, ?_⟩
  -- The finite recurrence terms give the initial part of the difference series.
  have hshift : Complex.digamma (z + k) - Complex.digamma (x + k) =
      ∑' n : ℕ, f (n + k) := by
    rw [hdz, hdx, add_sub_add_left_eq_sub, ← hsz.tsum_sub hsx]
    exact tsum_congr heq
  change _ = ∑' n, f n
  rw [← hs.sum_add_tsum_nat_add k, ← hshift,
    Complex.digamma_apply_add_nat hz, Complex.digamma_apply_add_nat hx, show ∑ n ∈ Finset.range k, f n =
      (∑ n ∈ Finset.range k, (x + (n : ℂ))⁻¹) -
        ∑ n ∈ Finset.range k, (z + (n : ℂ))⁻¹ by simp only [f, Finset.sum_sub_distrib]]
  ring

private theorem hasDerivAt_log_norm_gamma {z : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hz : HasDerivAt z v t) (hp : ∀ m : ℕ, z t ≠ -m) :
    HasDerivAt (fun u => Real.log ‖Complex.Gamma (z u)‖)
      (Complex.digamma (z t) * v).re t := by
  let G := Complex.Gamma (z t)
  have hG : G ≠ 0 := Complex.Gamma_ne_zero hp
  have hΓ₀ := ((Complex.differentiableAt_Gamma _ hp).hasDerivAt.complexToReal_fderiv).comp_hasDerivAt t hz
  have hΓ : HasDerivAt (fun u => Complex.Gamma (z u) / G) (deriv Complex.Gamma (z t) * v / G) t :=
    hΓ₀.div_const G
  have hslit : Complex.Gamma (z t) / G ∈ Complex.slitPlane := by
    change G / G ∈ _
    rw [div_self hG]
    exact Or.inl (by simp)
  -- Divide by the Gamma value at the base point so the local logarithm is near one.
  have hlog := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΓ.clog_real hslit)
  have hf : ∀ᶠ u in 𝓝 t, Real.log ‖Complex.Gamma (z u)‖ =
      (Complex.log (Complex.Gamma (z u) / G)).re + Real.log ‖G‖ := by
    have hne : ∀ᶠ u in 𝓝 t, Complex.Gamma (z u) ≠ 0 :=
      hΓ₀.continuousAt.eventually_ne hG
    filter_upwards [hne] with u hu
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hu)
      (norm_ne_zero_iff.mpr hG)]
    ring
  have hh := (hlog.add_const (Real.log ‖G‖)).congr_of_eventuallyEq hf
  convert hh using 1
  rw [Complex.digamma_def, logDeriv_apply]
  simp only [Complex.reCLM_apply, show Complex.Gamma (z t) / G = 1 from div_self hG,
    div_one]
  change (deriv Complex.Gamma (z t) / G * v).re = (deriv Complex.Gamma (z t) * v / G).re
  congr 1
  ring

private theorem inv_power_sum (x : ℝ) (hx : 0 < x) (p : ℕ) (hp : 1 < p) :
    Summable (fun n : ℕ => ((x + n) ^ p)⁻¹) ∧
      (x ^ (p - 1))⁻¹ / (p - 1 : ℝ) ≤ ∑' n : ℕ, ((x + n) ^ p)⁻¹ ∧
      (∑' n : ℕ, ((x + n) ^ p)⁻¹) ≤ (x ^ (p - 1))⁻¹ / (p - 1 : ℝ) + (x ^ p)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have he : (1 : ℝ) - p = -((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  have hneg (n : ℕ) : 0 ≤ x + n := add_nonneg hx.le (Nat.cast_nonneg n)
  simpa only [he, Real.rpow_neg (hneg _), Real.rpow_neg hx.le, Real.rpow_natCast] using
    bcf_phase_inverse_power_sum_bounds x p hx hp'

private theorem saddle_derivative {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -m) :
    let f (n : ℕ) := ((x : ℂ) + n)⁻¹ - (z + n)⁻¹ -
      (z - (x : ℂ)) * (((x : ℂ) + n) ^ 2)⁻¹
    Summable f ∧ Complex.digamma z - Complex.digamma x -
      (z - (x : ℂ)) * deriv Complex.digamma x = ∑' n : ℕ, f n := by
  intro f
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hxp (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
    intro e
    have er := congrArg Complex.re e
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at er
    linarith only [er, hx, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨hs, he⟩ := digamma_difference hz hxp
  have h₂ : Summable (fun n : ℕ => ((((x : ℂ) + n) ^ 2)⁻¹)) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.summable (inv_power_sum x hx 2 (by decide)).1
  refine ⟨hs.sub (h₂.mul_left _), ?_⟩
  rw [he, (bcf_digamma_derivatives hxr).1.deriv, hs.tsum_sub (h₂.mul_left _), tsum_mul_left]

private theorem hasDerivAt_centered_phase {x : ℝ} {z : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (hd : HasDerivAt z v t) (hp : ∀ m : ℕ, z t ≠ -m) :
    HasDerivAt (fun u => Real.log ‖Complex.Gamma (z u)‖ -
      Real.log ‖Complex.Gamma x‖ -
      (Complex.digamma x * (z u - x) +
        deriv Complex.digamma x * ((z u - x) ^ 2 / 2)).re)
      ((Complex.digamma (z t) - Complex.digamma x -
        (z t - x) * deriv Complex.digamma x) * v).re t := by
  have hw := hd.sub_const (x : ℂ)
  have hpoly := (hw.const_mul (Complex.digamma x)).add
    ((hw.fun_pow 2 |>.div_const 2).const_mul (deriv Complex.digamma x))
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hpoly
  convert ((hasDerivAt_log_norm_gamma hd hp).sub_const _).sub hr using 1
  · rfl
  · simp only [Complex.reCLM_apply, ← Complex.sub_re]
    congr 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring


local notation "phase(" x ", " z ")" =>
  (Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma (x : ℂ)‖ -
    Complex.re (Complex.digamma (x : ℂ) * (z - (x : ℂ)) +
      deriv Complex.digamma (x : ℂ) * ((z - (x : ℂ)) ^ 2 / 2)))

private theorem not_gamma_pole {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) (n : ℕ) :
    z ≠ -(n : ℂ) := by
  intro h
  rw [h] at hz
  rcases hz with h | h
  · simp only [Complex.neg_re, Complex.natCast_re] at h
    linarith only [h, Nat.cast_nonneg (α := ℝ) n]
  · exact h (by simp)

private theorem hasDerivAt_phase_series {x : ℝ} (hx : 0 < x)
    {z : ℝ → ℂ} {t : ℝ} {v : ℂ} (hd : HasDerivAt z v t)
    (hp : ∀ m : ℕ, z t ≠ -m) :
    let f (n : ℕ) := ((x : ℂ) + n)⁻¹ - (z t + n)⁻¹ -
      (z t - (x : ℂ)) * (((x : ℂ) + n) ^ 2)⁻¹
    Summable (fun n => (f n * v).re) ∧
      HasDerivAt (fun u => phase(x, z u)) (∑' n, (f n * v).re) t := by
  intro f
  obtain ⟨hs, he⟩ := saddle_derivative hx hp
  have hmul := hs.mul_right v
  refine ⟨Complex.reCLM.summable hmul, ?_⟩
  have ht := (hmul.map_tsum Complex.reCLM Complex.reCLM.continuous).symm
  change (∑' n : ℕ, (f n * v).re) = ((∑' n : ℕ, f n * v)).re at ht
  rw [ht, tsum_mul_right, ← he]
  exact hasDerivAt_centered_phase hd hp

private theorem phase_summand_re (a : ℝ) (w v : ℂ) :
    ((((a : ℂ)⁻¹ - ((a : ℂ) + w)⁻¹) - w * (((a : ℂ) ^ 2)⁻¹)) * v).re =
      ((a⁻¹ - (a + w.re) / ((a + w.re) ^ 2 + w.im ^ 2)) - w.re * (a ^ 2)⁻¹) * v.re -
      (w.im / ((a + w.re) ^ 2 + w.im ^ 2) - w.im * (a ^ 2)⁻¹) * v.im := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, zero_add, mul_zero, sub_zero, ← sq, neg_div, sub_neg_eq_add]

private theorem ray_summand (x y : ℝ) (n : ℕ) (hx : 0 < x) (hy : x ≤ y) :
    let z : ℂ := (x - y : ℝ) + (y : ℂ) * Complex.I
    let a : ℝ := x + n
    ((((x : ℂ) + n)⁻¹ - (z + n)⁻¹ -
      (z - x) * (((x : ℂ) + n) ^ 2)⁻¹) * (-1 + Complex.I)).re =
      -(2 * y ^ 2 / (a * ((a - y) ^ 2 + y ^ 2))) := by
  intro z a
  have ha : 0 < a := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n)
  have hy' := hx.trans_le hy
  have hD : 0 < (a - y) ^ 2 + y ^ 2 := by positivity
  have hcast : (x : ℂ) + n = (a : ℂ) := by simp [a]
  have hzadd : z + (n : ℂ) = (a : ℂ) + (z - x) := by rw [← hcast]; ring
  rw [hcast, hzadd, phase_summand_re]
  have hr : (z - (x : ℂ)).re = -y := by simp [z]
  have hi : (z - (x : ℂ)).im = y := by simp [z]
  simp only [hr, hi, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, neg_zero,
    zero_add, mul_one, mul_neg, ← sub_eq_add_neg]
  field_simp [ha.ne', hD.ne']
  ring

private theorem ray_phase_slope (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) :
    ∃ d ≤ -(1 / 3 : ℝ),
      HasDerivAt (fun u : ℝ => phase(x, ((x - u : ℝ) + (u : ℂ) * Complex.I : ℂ))) d y := by
  let z (u : ℝ) : ℂ := (x - u : ℝ) + (u : ℂ) * Complex.I
  let a (n : ℕ) : ℝ := x + n
  let D (n : ℕ) : ℝ := (a n - y) ^ 2 + y ^ 2
  have hy' := hx.trans_le hy
  have hd : HasDerivAt z (-1 + Complex.I) y := by
    have hh := ((hasDerivAt_const y x).sub (hasDerivAt_id y)).ofReal_comp.add
      ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
    convert hh using 1
    · rfl
    · simp only [zero_sub, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofRealCLM_apply, one_mul]
  have hp := not_gamma_pole (z := z y) (Or.inr (by simpa [z] using hy'.ne'))
  obtain ⟨hs, hd⟩ := hasDerivAt_phase_series hx hd hp
  simp only [z, ray_summand x y _ hx hy] at hs hd
  refine ⟨_, ?_, hd⟩
  obtain ⟨h₃, hl, _⟩ := inv_power_sum x hx 3 (by decide)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] at hl
  -- Bound the negative series uniformly for every ray height using the integral test.
  have hle (n : ℕ) : -(2 * y ^ 2 / (a n * D n)) ≤
      -(2 * x ^ 2 / 3) * ((a n) ^ 3)⁻¹ := by
    have ha : 0 < a n := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n)
    have hD : 0 < D n := by dsimp [D]; positivity
    have hxD : x ^ 2 * D n ≤ 3 * (a n) ^ 2 * y ^ 2 := by
      have hxy := pow_le_pow_left₀ hx.le hy 2
      have hxa : x ^ 2 ≤ (a n) ^ 2 := pow_le_pow_left₀ hx.le (by dsimp [a]; exact le_add_of_nonneg_right (Nat.cast_nonneg n)) 2
      dsimp [D]
      nlinarith only [mul_nonneg (sq_nonneg (a n)) (sub_nonneg.mpr hxy),
        mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hxa),
        mul_nonneg (sq_nonneg x) (mul_nonneg ha.le hy'.le)]
    rw [show -(2 * x ^ 2 / 3) * ((a n) ^ 3)⁻¹ = -((2 * x ^ 2 / 3) / (a n) ^ 3) by ring,
      neg_le_neg_iff]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hxD)]
  calc
    _ ≤ ∑' n, -(2 * x ^ 2 / 3) * ((a n) ^ 3)⁻¹ :=
      hs.tsum_le_tsum hle (h₃.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      have hm := mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr (by positivity : 0 ≤ 2 * x ^ 2 / 3))
      convert hm using 1
      field_simp [hx.ne']

private theorem arc_summand (x t : ℝ) (n : ℕ) (hx : 0 < x) (ht : t ∈ Icc 0 (Real.pi / 2)) :
    let z : ℂ := (x * Real.cos t : ℝ) + (x * Real.sin t : ℝ) * Complex.I
    let v : ℂ := (-x * Real.sin t : ℝ) + (x * Real.cos t : ℝ) * Complex.I
    let a : ℝ := x + n
    let D : ℝ := x ^ 2 + 2 * n * x * Real.cos t + (n : ℝ) ^ 2
    ((((x : ℂ) + n)⁻¹ - (z + n)⁻¹ -
      (z - x) * (((x : ℂ) + n) ^ 2)⁻¹) * v).re =
      -(2 * x ^ 3 * Real.sin t * (1 - Real.cos t) * (2 * n * Real.cos t + x) /
        (D * a ^ 2)) := by
  intro z v a D
  have ha : 0 < a := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n)
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht.1, Real.pi_pos], ht.2⟩
  have hD : 0 < D := by dsimp [D]; positivity
  have hcast : (x : ℂ) + n = (a : ℂ) := by simp [a]
  have hzadd : z + (n : ℂ) = (a : ℂ) + (z - x) := by rw [← hcast]; ring
  rw [hcast, hzadd, phase_summand_re]
  simp only [z, v, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, add_zero, zero_add, sub_zero]
  have hD' : (a + (x * Real.cos t - x)) ^ 2 + (x * Real.sin t) ^ 2 = D := by
    dsimp [a, D]
    linear_combination x ^ 2 * Real.sin_sq_add_cos_sq t
  rw [hD']
  field_simp [ha.ne', hD.ne']
  dsimp [D, a]
  ring

private theorem arc_phase_slope (x t : ℝ) (hx : 0 < x) (ht : t ∈ Icc 0 (Real.pi / 2)) :
    ∃ d ≤ -(x / 2 * Real.sin t * (1 - Real.cos t)),
      HasDerivAt (fun u : ℝ => phase(x,
        ((x * Real.cos u : ℝ) + (x * Real.sin u : ℝ) * Complex.I : ℂ))) d t := by
  let z (u : ℝ) : ℂ := (x * Real.cos u : ℝ) + (x * Real.sin u : ℝ) * Complex.I
  let v : ℂ := (-x * Real.sin t : ℝ) + (x * Real.cos t : ℝ) * Complex.I
  let a (n : ℕ) : ℝ := x + n
  let D (n : ℕ) : ℝ := x ^ 2 + 2 * n * x * Real.cos t + (n : ℝ) ^ 2
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht.1, Real.pi_pos], ht.2⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith only [ht.2, Real.pi_pos])
  have hcos := Real.cos_le_one t
  have hd : HasDerivAt z v t := by
    have hh := ((Real.hasDerivAt_cos t).const_mul x).ofReal_comp.add
      (((Real.hasDerivAt_sin t).const_mul x).ofReal_comp.mul_const Complex.I)
    convert hh using 1
    simp only [v, mul_neg, neg_mul]
  have hp : ∀ m : ℕ, z t ≠ -m := by
    apply not_gamma_pole
    rcases ht.1.eq_or_lt with h | h
    · subst t
      left
      simpa [z] using hx
    · right
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add]
      exact (mul_pos hx (Real.sin_pos_of_pos_of_lt_pi h
        (by linarith only [ht.2, Real.pi_pos]))).ne'
  obtain ⟨hS, hd⟩ := hasDerivAt_phase_series hx hd hp
  simp only [z, v, arc_summand x t _ hx ht] at hS hd
  refine ⟨_, ?_, hd⟩
  obtain ⟨h₄, hl, _⟩ := inv_power_sum x hx 4 (by decide)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] at hl
  have hcoef : 0 ≤ 2 * x ^ 4 * Real.sin t * (1 - Real.cos t) := by positivity
  -- This is the comparison with inverse fourth powers in BCF PFeq2.34.
  calc
    _ ≤ ∑' n, -(2 * x ^ 4 * Real.sin t * (1 - Real.cos t)) * ((a n) ^ 4)⁻¹ := by
      refine hS.tsum_le_tsum (fun n => ?_) (h₄.mul_left _)
      have ha : 0 < a n := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n)
      have hD : 0 < D n := by dsimp [D]; positivity
      have hDa : D n ≤ (a n) ^ 2 := by
        dsimp [D, a]
        nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.le)
          (sub_nonneg.mpr hcos)]
      rw [show -(2 * x ^ 4 * Real.sin t * (1 - Real.cos t)) * ((a n) ^ 4)⁻¹ =
        -(2 * x ^ 4 * Real.sin t * (1 - Real.cos t) / (a n) ^ 4) by ring, neg_le_neg_iff]
      calc
        _ ≤ (2 * x ^ 3 * Real.sin t * (1 - Real.cos t) * x) / (D n * (a n) ^ 2) := by
          rw [show (a n) ^ 4 = (a n) ^ 2 * (a n) ^ 2 by ring,
            show 2 * x ^ 4 * Real.sin t * (1 - Real.cos t) =
              2 * x ^ 3 * Real.sin t * (1 - Real.cos t) * x by ring]
          gcongr
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
    _ ≤ -(2 * x / 3 * Real.sin t * (1 - Real.cos t)) := by
      rw [tsum_mul_left]
      have hm := mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hcoef)
      convert hm using 1
      field_simp [hx.ne']

    _ ≤ _ := by
      have hpos : 0 ≤ x * Real.sin t * (1 - Real.cos t) := by positivity
      linarith only [hpos]

/-- BCF `PFlemPathWCircle`. Integrating the angular derivative gives
quartic decay in the imaginary height along the saddle circle. -/
theorem bcf_outer_circle_phase (x t : ℝ) (hx : 0 < x) (ht : t ∈ Icc 0 (Real.pi / 2)) :
    phase(x, ((x * Real.cos t : ℝ) + (x * Real.sin t : ℝ) * Complex.I : ℂ)) ≤
      -(x * Real.sin t ^ 4 / 16) := by
  let f (u : ℝ) := phase(x, ((x * Real.cos u : ℝ) + (x * Real.sin u : ℝ) * Complex.I : ℂ))
  let g (u : ℝ) := x * (1 - Real.cos u) ^ 2 / 4
  have hg (u : ℝ) : HasDerivAt g (x / 2 * Real.sin u * (1 - Real.cos u)) u := by
    convert (((Real.hasDerivAt_cos u).const_sub 1).fun_pow 2 |>.const_mul x).div_const 4 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, neg_neg]
    ring
  have hanti : AntitoneOn (f + g) (Icc 0 (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · intro u hu
      obtain ⟨_, _, hd⟩ := arc_phase_slope x u hx hu
      exact ((hd.add (hg u)).continuousAt).continuousWithinAt
    · intro u hu
      obtain ⟨d, _, hd⟩ := arc_phase_slope x u hx (interior_subset hu)
      exact (hd.add (hg u)).differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨d, hle, hd⟩ := arc_phase_slope x u hx (interior_subset hu)
      rw [(hd.add (hg u)).deriv]
      linarith only [hle]
  have h := hanti (show 0 ∈ Icc 0 (Real.pi / 2) from ⟨le_rfl, Real.pi_div_two_pos.le⟩) ht ht.1
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g]
  simp only [Pi.add_apply, hf0, hg0, add_zero] at h
  have hsin : Real.sin t ^ 2 ≤ 2 * (1 - Real.cos t) := by
    nlinarith only [Real.sin_sq_add_cos_sq t, sq_nonneg (1 - Real.cos t)]
  have hpow := pow_le_pow_left₀ (sq_nonneg (Real.sin t)) hsin 2
  dsimp [g] at h
  change f t ≤ _
  nlinarith only [h, mul_nonneg hx.le (sub_nonneg.mpr hpow)]

/-- BCF `PFlemLargeThetaW`. At and beyond the circle junction,
the centered phase decreases along the ray with a uniform negative slope. -/
theorem bcf_outer_ray_phase (x y : ℝ) (hx : 0 < x) (hy : x ≤ y) :
    phase(x, ((x - y : ℝ) + (y : ℂ) * Complex.I : ℂ)) ≤ -x / 16 - (y - x) / 3 := by
  let f (u : ℝ) := phase(x, ((x - u : ℝ) + (u : ℂ) * Complex.I : ℂ))
  let g (u : ℝ) := u / 3
  have hg (u : ℝ) : HasDerivAt g (1 / 3) u := (hasDerivAt_id u).div_const 3
  have hanti : AntitoneOn (f + g) (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro u hu
      obtain ⟨_, _, hd⟩ := ray_phase_slope x u hx hu
      exact (hd.add (hg u)).continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_, _, hd⟩ := ray_phase_slope x u hx (interior_subset hu)
      exact (hd.add (hg u)).differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_, hle, hd⟩ := ray_phase_slope x u hx (interior_subset hu)
      rw [(hd.add (hg u)).deriv]
      linarith only [hle]
  have h := hanti (show x ∈ Ici x from le_rfl) (show y ∈ Ici x from hy) hy
  have hj := bcf_outer_circle_phase x (Real.pi / 2) hx ⟨Real.pi_div_two_pos.le, le_rfl⟩
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, Complex.ofReal_zero,
    zero_add, one_pow] at hj
  have hxj : f x ≤ -x / 16 := by simpa [f, neg_div] using hj
  change f y ≤ _
  change f y + y / 3 ≤ f x + x / 3 at h
  linarith only [h, hxj]


private theorem phase_taylor_upper (x : ℝ) (w : ℂ) (hx : 0 < x) (hw : ‖w‖ ≤ x / 4) :
    phase(x, ((x : ℂ) + w)) ≤ -(w ^ 3).re / 3 * (∑' n : ℕ, ((x + n) ^ 3)⁻¹) +
      ‖w‖ ^ 4 / 3 * (∑' n : ℕ, ((x + n) ^ 4)⁻¹) := by
  let z (u : ℝ) : ℂ := (x : ℂ) + (u : ℂ) * w
  let a (n : ℕ) : ℝ := x + n
  let A := ∑' n, ((a n) ^ 3)⁻¹
  let B := ∑' n, ((a n) ^ 4)⁻¹
  let f (t : ℝ) := phase(x, z t)
  let g (t : ℝ) := -(w ^ 3).re / 3 * A * t ^ 3 + ‖w‖ ^ 4 / 3 * B * t ^ 4
  have h₃ := (inv_power_sum x hx 3 (by decide)).1
  have h₄ := (inv_power_sum x hx 4 (by decide)).1
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ d ≤ -(w ^ 3).re * A * t ^ 2 + (4 / 3) * ‖w‖ ^ 4 * B * t ^ 3,
        HasDerivAt f d t := by
    have htw : ‖(t : ℂ) * w‖ ≤ x / 4 := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
    have hn (n : ℕ) : 3 * a n / 4 ≤ ‖(a n : ℂ) + (t : ℂ) * w‖ := by
      have h := norm_sub_norm_le ((a n : ℝ) : ℂ) (-((t : ℂ) * w))
      rw [norm_neg, sub_neg_eq_add, Complex.norm_of_nonneg (by dsimp [a]; positivity)] at h
      linarith only [h, htw, Nat.cast_nonneg (α := ℝ) n, show a n = x + n from rfl]
    have hpos : 0 < (z t).re := by
      have h := Complex.abs_re_le_norm ((t : ℂ) * w)
      simp only [z, Complex.add_re, Complex.ofReal_re]
      linarith only [htw, h, neg_abs_le (((t : ℂ) * w).re), hx]
    have hdz : HasDerivAt z w t := by
      convert ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add (x : ℂ) using 1
      · rfl
      · rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
    obtain ⟨hS, hd⟩ := hasDerivAt_phase_series hx hdz (not_gamma_pole (Or.inl hpos))
    refine ⟨_, ?_, hd⟩
    -- Expand the compensated inverse through its quadratic term and bound the cubic remainder.
    have hterm (n : ℕ) :
        ((((x : ℂ) + n)⁻¹ - (z t + n)⁻¹ -
          (z t - x) * (((x : ℂ) + n) ^ 2)⁻¹) * w).re ≤
        (-(w ^ 3).re * t ^ 2) * ((a n) ^ 3)⁻¹ +
          ((4 / 3) * ‖w‖ ^ 4 * t ^ 3) * ((a n) ^ 4)⁻¹ := by
      have ha : 0 < a n := by dsimp [a]; positivity
      have hac : (a n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have han : (a n : ℂ) + (t : ℂ) * w ≠ 0 := norm_pos_iff.mp
        ((by positivity : 0 < 3 * a n / 4).trans_le (hn n))
      have he : (((x : ℂ) + n)⁻¹ - (z t + n)⁻¹ -
          (z t - x) * (((x : ℂ) + n) ^ 2)⁻¹) * w =
          (-((t : ℂ) ^ 2) * w ^ 3) / (a n : ℂ) ^ 3 +
            ((t : ℂ) ^ 3 * w ^ 4) / ((a n : ℂ) ^ 3 * ((a n : ℂ) + (t : ℂ) * w)) := by
        have ha' : (a n : ℂ) = (x : ℂ) + n := by simp [a]
        rw [← ha', show z t + (n : ℂ) = (a n : ℂ) + (t : ℂ) * w by rw [ha']; dsimp [z]; ring,
          show z t - (x : ℂ) = (t : ℂ) * w by dsimp [z]; ring]
        field_simp [hac, han]
        ring
      rw [he, Complex.add_re]
      have hlead : ((-((t : ℂ) ^ 2) * w ^ 3) / (a n : ℂ) ^ 3).re =
          (-(w ^ 3).re * t ^ 2) * ((a n) ^ 3)⁻¹ := by
        rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          Complex.neg_im, neg_zero, zero_mul, mul_zero, sub_zero]
        ring
      rw [hlead]
      apply add_le_add_right
      apply (Complex.re_le_norm _).trans
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_mul, norm_pow,
        Complex.norm_of_nonneg ht.1, Complex.norm_of_nonneg ha.le]
      calc
        _ ≤ t ^ 3 * ‖w‖ ^ 4 / ((a n) ^ 3 * (3 * a n / 4)) := by
          apply div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg ht.1 _) (by positivity)) (by positivity)
          exact mul_le_mul_of_nonneg_left (hn n) (by positivity)
        _ = _ := by field_simp [ha.ne']
    have htS := hS.tsum_le_tsum hterm ((h₃.mul_left _).add (h₄.mul_left _))
    rw [(h₃.mul_left _).tsum_add (h₄.mul_left _), tsum_mul_left, tsum_mul_left] at htS
    convert htS using 1
    dsimp [A, B]
    ring
  have hg (t : ℝ) :
      HasDerivAt g (-(w ^ 3).re * A * t ^ 2 + (4 / 3) * ‖w‖ ^ 4 * B * t ^ 3) t := by
    convert (((hasDerivAt_id t).fun_pow 3).const_mul (-(w ^ 3).re / 3 * A)).add
      (((hasDerivAt_id t).fun_pow 4).const_mul (‖w‖ ^ 4 / 3 * B)) using 1
    · rfl
    · simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub]
      ring
  -- Integrate the Taylor slope by comparing with its polynomial antiderivative.
  have hanti : AntitoneOn (f - g) (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · intro t ht
      obtain ⟨_, _, h⟩ := hd t ht
      exact (h.sub (hg t)).continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, _, h⟩ := hd t (interior_subset ht)
      exact (h.sub (hg t)).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hle, h⟩ := hd t (interior_subset ht)
      rw [(h.sub (hg t)).deriv]
      exact sub_nonpos.mpr hle
  have h := hanti (show 0 ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show 1 ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  simpa [f, g, z, A, B] using h

/-- BCF `PFPropBoundKPZ`, Case 1. On the central vertical segment, a cubic
bound gives Gaussian decay with uniform coefficients. The Lean derivation
`phase_taylor_upper` replaces the Taylor input in Case 1 using the digamma
derivative series on the disc of radius `x / 4`. The series underlying the
paper's step requires positive real part, which fails on the outgoing ray past
the junction. -/
theorem bcf_outer_center_phase (x y : ℝ) (hx : 8 ≤ x) (hy : y ^ 2 ≤ x / 2 - 1 / 16) :
    phase(x, ((x - 1 / 4 : ℝ) + (y : ℂ) * Complex.I : ℂ)) ≤ (1 - y ^ 2) / (24 * x ^ 2) := by
  let w : ℂ := (-1 / 4 : ℝ) + (y : ℂ) * Complex.I
  have hx' : 0 < x := by linarith only [hx]
  have hsq : ‖w‖ ^ 2 = y ^ 2 + 1 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [w, ← sq, add_comm]
  have hw : ‖w‖ ≤ x / 4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hsq]
    nlinarith only [hy, mul_nonneg hx'.le (sub_nonneg.mpr hx)]
  have h := phase_taylor_upper x w hx' hw
  have hcube : (w ^ 3).re = 3 / 4 * y ^ 2 - 1 / 64 := by
    norm_num [w, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  rw [hcube] at h
  obtain ⟨_, h₃, h₃'⟩ := inv_power_sum x hx' 3 (by decide)
  obtain ⟨_, _, h₄⟩ := inv_power_sum x hx' 4 (by decide)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] at h₃ h₃'
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] at h₄
  have h₃'' : (∑' n : ℕ, ((x + n) ^ 3)⁻¹) ≤ (x ^ 2)⁻¹ := by
    refine h₃'.trans ?_
    have hxp : (x ^ 3)⁻¹ ≤ (x ^ 2)⁻¹ / 2 := by
      field_simp [hx'.ne']
      nlinarith only [hx, hx']
    linarith only [hxp]
  have h₄' : (∑' n : ℕ, ((x + n) ^ 4)⁻¹) ≤ (x ^ 3)⁻¹ / 2 := by
    refine h₄.trans ?_
    have hxp : (x ^ 4)⁻¹ ≤ (x ^ 3)⁻¹ / 6 := by
      field_simp [hx'.ne']
      nlinarith only [hx, hx']
    linarith only [hxp]
  have hquartic : ‖w‖ ^ 4 ≤ (y ^ 2 + 1 / 16) * (x / 2) := by
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, hsq, pow_two]
    gcongr
    linarith only [hy]
  have he : (x : ℂ) + w = (x - 1 / 4 : ℝ) + (y : ℂ) * Complex.I := by
    simp only [w, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg]
    ring
  rw [he] at h
  refine h.trans ?_
  calc
    _ ≤ -(y ^ 2 / 4) * ((x ^ 2)⁻¹ / 2) + (1 / 192) * (x ^ 2)⁻¹ +
        ((y ^ 2 + 1 / 16) * (x / 2)) / 3 * ((x ^ 3)⁻¹ / 2) := by
      have hneg := mul_le_mul_of_nonpos_left h₃ (neg_nonpos.mpr (by positivity : 0 ≤ y ^ 2 / 4))
      have hpos := mul_le_mul_of_nonneg_left h₃'' (by norm_num : (0 : ℝ) ≤ 1 / 192)
      have hrem : ‖w‖ ^ 4 / 3 * (∑' n : ℕ, ((x + n) ^ 4)⁻¹) ≤
          ((y ^ 2 + 1 / 16) * (x / 2)) / 3 * ((x ^ 3)⁻¹ / 2) := by
        gcongr
      linarith only [hneg, hpos, hrem]
    _ ≤ _ := by
      field_simp [hx'.ne']
      ring_nf
      norm_num

end
end KPZErgodicity.GridTail
