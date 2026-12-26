module
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Polymer.OCY.OcyLaplaceTransform

@[expose] public section

/-! # Phase and residue estimates for the BCF determinant limit -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped Topology

namespace KPZErgodicity.GridTail

/-- BCF `PFeqKPZ`. The Fermi threshold recovers its positive Laplace argument. -/
theorem bcf_exp_neg_scale_mul_threshold (d S : PositiveTime) :
    Real.exp (-(bcfAiryScale d).1 * bcfAiryThreshold d S) = S.1 := by
  rw [bcfAiryThreshold, show -(bcfAiryScale d).1 * (-Real.log S.1 / (bcfAiryScale d).1) =
      Real.log S.1 by field_simp [(bcfAiryScale d).2.ne'], Real.exp_log S.2]

 /-- BCF `kvvprime`. The real-parameter pullback is jointly measurable by `measurable_bcf_ocy_kernel`. -/
theorem bcf_ocy_kernel_measurable (N : ℕ) (τ u : PositiveTime)
    (h : ∀ r r', Integrable (bcfOcyIntegrand N τ u r r')) :
    Measurable (fun p : ℝ × ℝ => bcfOcyKernel N τ u h p.1 p.2) :=
  measurable_bcf_ocy_kernel N τ u h

/-- BCF `PFeqG123` and `PFeqLargeThetaCircle`. The integral test bounds the
inverse-power sums in the phase derivatives with an error of at most the
first summand. -/
theorem bcf_phase_inverse_power_sum_bounds (θ p : ℝ) (hθ : 0 < θ) (hp : 1 < p) :
    Summable (fun n : ℕ => (θ + n) ^ (-p)) ∧
    θ ^ (1 - p) / (p - 1) ≤ ∑' n : ℕ, (θ + n) ^ (-p) ∧
    (∑' n : ℕ, (θ + n) ^ (-p)) ≤ θ ^ (1 - p) / (p - 1) + θ ^ (-p) := by
  let f (x : ℝ) := (θ + x) ^ (-p)
  -- Compare the decreasing positive summand to its integral on the positive ray.
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg hθ hx)
      (by gcongr) (by linarith only [hp])
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg (add_pos hθ hx).le _
  have hsum : Summable (fun n : ℕ => f n) := by
    have hs := (Real.summable_one_div_nat_add_rpow θ p).2 hp
    refine hs.congr fun n => ?_
    have hn : 0 ≤ (n : ℝ) + θ := add_nonneg (Nat.cast_nonneg n) hθ.le
    change 1 / |(n : ℝ) + θ| ^ p = (θ + n) ^ (-p)
    rw [add_comm θ, abs_of_nonneg hn, Real.rpow_neg hn, one_div]
  have hint := hanti.integrableOn_Ioi_zero_of_summable hsum hnonneg
  -- Evaluate the integral by the power antiderivative and its limit at infinity.
  let F (x : ℝ) := (θ + x) ^ (1 - p) / (1 - p)
  have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    have hxθ := add_pos_of_pos_of_nonneg hθ hx
    have hadd : HasDerivAt (fun t : ℝ => θ + t) 1 x := (hasDerivAt_id x).const_add θ
    have hd := (hadd.rpow_const (p := 1 - p) (Or.inl hxθ.ne')).div_const (1 - p)
    rw [one_mul, show 1 - p - 1 = -p by ring] at hd
    change HasDerivAt F ((1 - p) * (θ + x) ^ (-p) / (1 - p)) x at hd
    rwa [mul_comm (1 - p), mul_div_cancel_right₀ _ hp'] at hd
  have hF : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (1 - p)) atTop (𝓝 0) := by
      simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hp))
    have hshift : Tendsto (fun x : ℝ => θ + x) atTop atTop :=
      tendsto_atTop_add_const_left _ θ tendsto_id
    simpa only [F, Function.comp_apply, zero_div] using (hpow.comp hshift).div_const (1 - p)
  have hint_eq : (∫ x in Ioi (0 : ℝ), f x) = θ ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hF]
    change 0 - (θ + 0) ^ (1 - p) / (1 - p) = _
    rw [add_zero, zero_sub, ← div_neg, neg_sub]
  -- The two integral comparisons differ by the term at zero.
  refine ⟨hsum, ?_, ?_⟩
  · rw [← hint_eq]
    exact hanti.integral_le_tsum hsum hnonneg
  · rw [← hint_eq, add_comm]
    simpa only [f, add_zero] using hanti.tsum_le_integral hint hnonneg

/-- BCF `CaCsdef` and `kvvprime`. The distance in the kernel denominator
is uniformly positive on the vertical tails at real part `2 - v.re`
and on the three detour segments with height at most `tan(π/8)/4`,
by `bcf_ocy_contour_denominator_bound`. -/
theorem bcf_ocy_denominator_bound (r r' : ℝ) (s : ℂ)
    (hs : s.re = 2 - (bcfOcyContour r).1.re ∨
      (1 / 2 ≤ s.re ∧ |s.im| ≤ Real.tan (Real.pi / 8) / 4)) :
    Real.sin (Real.pi / 8) / 8 ≤ ‖(bcfOcyContour r).1 + s - (bcfOcyContour r').1‖ := by
  let φ := Real.pi / 8
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith [Real.pi_pos]) (by dsimp [φ]; linarith [Real.pi_pos])
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by dsimp [φ]; linarith [Real.pi_pos], by dsimp [φ]; linarith [Real.pi_pos]⟩
  have hk : 0 < Real.tan φ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have houter (x : ℝ) : (bcfOcyContour x).1.re + |(bcfOcyContour x).1.im| / Real.tan φ = 1 := by
    change ((↑(1 - Real.cos φ * |x|) : ℂ) + ↑(Real.sin φ * x) * Complex.I).re + |((↑(1 - Real.cos φ * |x|) : ℂ) + ↑(Real.sin φ * x) * Complex.I).im| / Real.tan φ = 1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, abs_mul, abs_of_pos hsin]
    change 1 - Real.cos φ * |x| + Real.sin φ * |x| / Real.tan φ = 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsin.ne', hcos.ne']
    ring
  have hb := bcf_ocy_contour_denominator_bound (Real.tan φ) hk _ _ _ (houter r) (houter r') hs
  apply le_trans ?_ hb
  rw [Real.tan_eq_sin_div_cos]
  have hden : 0 < 4 * (1 + 1 / (Real.sin φ / Real.cos φ)) := by positivity
  apply (le_div_iff₀ hden).2
  have hc := Real.cos_le_one φ
  have hsi := Real.sin_le_one φ
  field_simp [hsin.ne', hcos.ne']
  nlinarith [mul_nonneg hsin.le (show 2 - Real.cos φ - Real.sin φ ≥ 0 by linarith)]

/-- BCF `eqnest` bounds the vertical part of `kvvprime` by a Gaussian with
an exponential factor. The vertical tails are integrable by restriction of
`integrable_bcf_ocy_integrand`. -/
theorem bcf_ocy_integrand_integrableOn_vertical (N : ℕ) (τ u : PositiveTime) (r r' : ℝ) :
    IntegrableOn (bcfOcyIntegrand N τ u r r') (Iio 0 ∪ Ici 3) := by
  exact (integrable_bcf_ocy_integrand N τ u r r').integrableOn

/-- BCF `PFeqCwKPZ`. In unscaled coordinates, write the outer contour as a
graph over imaginary height. The real part caps the circle at the vertical
segment and continues it by the two rays. -/
noncomputable def bcfSteepContour (θ : Ici (1 : ℝ)) (y : ℝ) : ℂ :=
  let a := min |y| θ.1
  let x := min (Real.sqrt (θ.1 ^ 2 - a ^ 2)) (θ.1 - 1 / 4) - max (|y| - θ.1) 0
  (x : ℂ) + (y : ℂ) * Complex.I

/-- BCF `PFeqCwKPZ`. At the prescribed joining heights, the real part
of the unscaled contour is the vertical segment, circle, or ray formula. -/
theorem bcf_steepContour_re (θ : Ici (1 : ℝ)) (y : ℝ) :
    (bcfSteepContour θ y).re =
      if |y| ≤ Real.sqrt (θ.1 / 2 - 1 / 16) then θ.1 - 1 / 4
      else if |y| ≤ θ.1 then Real.sqrt (θ.1 ^ 2 - y ^ 2)
      else θ.1 - |y| := by
  let r := Real.sqrt (θ.1 / 2 - 1 / 16)
  have hθ : 1 ≤ θ.1 := θ.2
  have hcap : 0 ≤ θ.1 - 1 / 4 := by linarith only [hθ]
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hcut : θ.1 ^ 2 - r ^ 2 = (θ.1 - 1 / 4) ^ 2 := by
    dsimp only [r]
    rw [Real.sq_sqrt (by linarith only [hθ] : 0 ≤ θ.1 / 2 - 1 / 16)]
    ring
  have hrθ : r ≤ θ.1 :=
    (sq_le_sq₀ hr (zero_le_one.trans hθ)).mp (by linarith only [hcut, sq_nonneg (θ.1 - 1 / 4)])
  -- Before the arc meets the ray, the cap selects the central vertical segment.
  simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
  change min (Real.sqrt (θ.1 ^ 2 - min |y| θ.1 ^ 2)) (θ.1 - 1 / 4) -
    max (|y| - θ.1) 0 = if |y| ≤ r then _ else _
  by_cases hy : |y| ≤ θ.1
  · rw [min_eq_left hy, max_eq_right (sub_nonpos.mpr hy), sub_zero, sq_abs, ite_eq_left hy]
    have hrad : 0 ≤ θ.1 ^ 2 - y ^ 2 := by
      rw [← sq_abs y]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hy 2)
    by_cases hyr : |y| ≤ r
    · rw [ite_eq_left hyr, min_eq_right]
      apply (sq_le_sq₀ hcap (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hrad, ← hcut]
      have h := pow_le_pow_left₀ (abs_nonneg _) hyr 2
      rw [sq_abs] at h
      linarith only [h]
    · rw [ite_eq_right hyr, min_eq_left]
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hcap).mp
      rw [Real.sq_sqrt hrad, ← hcut]
      have h := pow_le_pow_left₀ hr (le_of_not_ge hyr) 2
      rw [sq_abs] at h
      linarith only [h]
  · -- Beyond the circle, only the linear ray contributes.
    have hy' := le_of_not_ge hy
    rw [ite_eq_right (fun hyr => hy (hyr.trans hrθ)), ite_eq_right hy, min_eq_right hy',
      sub_self, Real.sqrt_zero, min_eq_left hcap, max_eq_left (sub_nonneg.mpr hy')]
    ring

/-- BCF `PFPropBoundKPZ`, Cases 1 and 2(a). Each unscaled vertical inner
line stays at least one half away from the outer contour. -/
theorem bcf_vertical_denominator_bound (θ : Ici (1 : ℝ)) (y : ℝ) (z : ℂ)
    (hz : θ.1 + 1 / 4 ≤ z.re) :
    1 / 2 ≤ ‖z - bcfSteepContour θ y‖ := by
  have hv : (bcfSteepContour θ y).re ≤ θ.1 - 1 / 4 := by
    simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    exact (sub_le_self _ (le_max_right _ _)).trans (min_le_right _ _)
  have hre := (le_abs_self (z - bcfSteepContour θ y).re).trans
    (Complex.abs_re_le_norm (z - bcfSteepContour θ y))
  rw [Complex.sub_re] at hre
  linarith only [hz, hv, hre]

private theorem sq_abs_sub_sqrt_le_abs_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
  have ha' := Real.sqrt_nonneg a
  have hb' := Real.sqrt_nonneg b
  have hprod := mul_nonneg ha' hb'
  rw [sq_abs]
  rcases le_total a b with hab | hba
  · have h := mul_nonneg ha' (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith only [h, Real.sq_sqrt ha, Real.sq_sqrt hb]
  · have h := mul_nonneg hb' (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith only [h, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- BCF `PFPropBoundKPZ`, Case 2(b). Shifting a point of the unscaled outer
contour right by a positive integer leaves a distance of at least
`1 / (32 * θ)` from every point of the contour, including at the
junction of the circular arc and the rays. -/
theorem bcf_residue_denominator_bound (θ : Ici (1 : ℝ)) (y y' : ℝ)
    (k : ℕ) (hk : 1 ≤ k) :
    1 / (32 * θ.1) ≤ ‖bcfSteepContour θ y + (k : ℂ) - bcfSteepContour θ y'‖ := by
  let a (t : ℝ) := min |t| θ.1
  let c (t : ℝ) := min (Real.sqrt (θ.1 ^ 2 - a t ^ 2)) (θ.1 - 1 / 4)
  let l (t : ℝ) := max (|t| - θ.1) 0
  let z := bcfSteepContour θ y + (k : ℂ) - bcfSteepContour θ y'
  have hθ : 1 ≤ θ.1 := θ.2
  have hθpos : 0 < θ.1 := zero_lt_one.trans_le hθ
  have hzre : z.re = c y - l y + (k : ℝ) - (c y' - l y') := by
    simp only [z, bcfSteepContour, Complex.sub_re, Complex.add_re, Complex.natCast_re,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, c, a, l]
  have hzim : z.im = y - y' := by
    simp only [z, bcfSteepContour, Complex.sub_im, Complex.add_im, Complex.natCast_im,
      Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, add_zero]
  -- The capped circular arc has a square-root modulus of continuity at the endpoint.
  have ha (t : ℝ) : 0 ≤ a t ∧ a t ≤ θ.1 :=
    ⟨le_min (abs_nonneg t) hθpos.le, min_le_right _ _⟩
  have ha_diff : |a y - a y'| ≤ |y - y'| := by
    have h : |a y - a y'| ≤ |(|y| - |y'|)| := by
      simpa only [a, sub_self, abs_zero, max_eq_left (abs_nonneg (|y| - |y'|))] using
        abs_min_sub_min_le_max |y| θ.1 |y'| θ.1
    exact h.trans (abs_abs_sub_abs_le_abs_sub y y')
  have hs (t : ℝ) : 0 ≤ θ.1 ^ 2 - a t ^ 2 := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ (ha t).1 (ha t).2 2)
  have hrad : |(θ.1 ^ 2 - a y ^ 2) - (θ.1 ^ 2 - a y' ^ 2)| ≤
      2 * θ.1 * |y - y'| := by
    rw [show (θ.1 ^ 2 - a y ^ 2) - (θ.1 ^ 2 - a y' ^ 2) =
      (a y' + a y) * (a y' - a y) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (ha y').1 (ha y).1), abs_sub_comm (a y') (a y)]
    exact mul_le_mul (by linarith only [(ha y).2, (ha y').2]) ha_diff
      (abs_nonneg _) (by positivity)
  have hc_le : |c y - c y'| ≤
      |Real.sqrt (θ.1 ^ 2 - a y ^ 2) - Real.sqrt (θ.1 ^ 2 - a y' ^ 2)| := by
    have h :=
      abs_min_sub_min_le_max (Real.sqrt (θ.1 ^ 2 - a y ^ 2)) (θ.1 - 1 / 4)
        (Real.sqrt (θ.1 ^ 2 - a y' ^ 2)) (θ.1 - 1 / 4)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
    exact h
  have hc_sq : |c y - c y'| ^ 2 ≤ 2 * θ.1 * |y - y'| :=
    (pow_le_pow_left₀ (abs_nonneg _) hc_le 2).trans
      ((sq_abs_sub_sqrt_le_abs_sub _ _ (hs y) (hs y')).trans hrad)
  -- The ray term changes by at most the change in imaginary height.
  have hl_le : |l y - l y'| ≤ |y - y'| := by
    have h := abs_max_sub_max_le_abs (|y| - θ.1) (|y'| - θ.1) 0
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans (abs_abs_sub_abs_le_abs_sub y y')
  -- A smaller norm would put the heights close enough for the integer shift to
  -- dominate both changes in real part.
  by_contra! h
  have hz_lt : ‖z‖ < 1 / (32 * θ.1) := h
  have him : |y - y'| ≤ ‖z‖ := hzim ▸ Complex.abs_im_le_norm z
  have hsmall : 2 * θ.1 * |y - y'| < 1 / 16 := by
    have hmul := mul_lt_mul_of_pos_left (him.trans_lt hz_lt) (show 0 < 2 * θ.1 by positivity)
    calc
      _ < 2 * θ.1 * (1 / (32 * θ.1)) := hmul
      _ = 1 / 16 := by
        field_simp [hθpos.ne']
        norm_num
  have hc_small : |c y - c y'| < 1 / 4 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1 / 4 : ℝ))).mp
    exact (hc_sq.trans_lt hsmall).trans_le (by norm_num)
  have hbound : 1 / (32 * θ.1) ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hθ])
  have hl_small : |l y - l y'| < 1 / 32 :=
    (hl_le.trans him).trans_lt (hz_lt.trans_le hbound)
  have hreal := (le_abs_self z.re).trans_lt ((Complex.abs_re_le_norm z).trans_lt
    (hz_lt.trans_le hbound))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [hzre] at hreal
  linarith only [hreal, hk', neg_abs_le (c y - c y'), hc_small, le_abs_self (l y - l y'),
    hl_small]

/-- BCF `PFeqg1` and `PFPropBoundKPZ`, Case 2(b). At the heights of the
circular arc, each summand in the horizontal phase derivative has a lower
bound along the residue segment to the right of the arc. This is the
termwise estimate for the corrected argument described in
`bcf_arc_residue_phase_gain`. -/
theorem bcf_arc_residue_slope_summand (θ x y : ℝ) (hθ : 4 ≤ θ)
    (hy : θ / 2 - 1 / 16 ≤ y ^ 2) (hyθ : |y| ≤ θ)
    (hx : Real.sqrt (θ ^ 2 - y ^ 2) ≤ x) (hx' : x ≤ θ + 1 / 2) (n : ℕ) :
    θ * y ^ 2 / (16 * (θ + n) ^ 4) ≤
      ((n : ℝ) + 2 * θ - x) / (θ + n) ^ 2 - (x + n) / ((x + n) ^ 2 + y ^ 2) := by
  let B := θ + (n : ℝ)
  let b := θ - x
  let x₀ := Real.sqrt (θ ^ 2 - y ^ 2)
  have hθpos : 0 < θ := by linarith only [hθ]
  have hB : θ ≤ B := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hBpos := hθpos.trans_le hB
  have hy₂ : y ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hyθ 2
  have hx₀ : 0 ≤ x₀ := Real.sqrt_nonneg _
  have hx₀sq : x₀ ^ 2 = θ ^ 2 - y ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hy₂)
  have hx₀θ : x₀ ≤ θ := (sq_le_sq₀ hx₀ hθpos.le).mp (by linarith only [hx₀sq, sq_nonneg y])
  have hxy : b * θ ≤ y ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left hx θ) hθpos.le
    have h₂ := mul_nonneg hx₀ (sub_nonneg.mpr hx₀θ)
    nlinarith only [h₁, h₂, hx₀sq]
  have hb : b ≤ |y| := by
    have h := mul_le_mul_of_nonneg_right hyθ (abs_nonneg y)
    rw [← sq, sq_abs] at h
    exact le_of_mul_le_mul_right (hxy.trans (by simpa only [mul_comm θ] using h)) hθpos
  -- In the numerator, the square of the height controls either the term
  -- with coefficient B or the term with coefficient θ - x.
  have hBy : θ * y ^ 2 ≤ B * y ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg y)
  have hnum : θ * y ^ 2 / 4 ≤ B * (y ^ 2 - b ^ 2) + b * (y ^ 2 + b ^ 2) := by
    by_cases hb₀ : 0 ≤ b
    · have hb₂ : b ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ hb₀ hb 2
      by_cases hhalf : b ≤ |y| / 2
      · have hbs := pow_le_pow_left₀ hb₀ hhalf 2
        rw [div_pow, sq_abs] at hbs
        have h₁ := mul_le_mul_of_nonneg_left (show 3 * y ^ 2 / 4 ≤ y ^ 2 - b ^ 2 by
          linarith only [hbs]) hBpos.le
        have h₂ := mul_nonneg hb₀ (add_nonneg (sq_nonneg y) (sq_nonneg b))
        nlinarith only [hBy, h₁, h₂, mul_nonneg hθpos.le (sq_nonneg y)]
      · have hypos : 0 < |y| := abs_pos.mpr (fun he => by
          rw [he, zero_pow (by decide : 2 ≠ 0)] at hy
          linarith only [hθ, hy])
        have h₁ : θ * |y| ≤ |y| * (2 * |y|) := by
          rw [mul_left_comm, ← sq, sq_abs]
          nlinarith only [hxy, mul_le_mul_of_nonneg_right (lt_of_not_ge hhalf).le hθpos.le]
        have h₂ := le_of_mul_le_mul_left (by simpa only [mul_comm θ] using h₁) hypos
        have h₃ : θ / 4 ≤ b := by linarith only [h₂, lt_of_not_ge hhalf]
        have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg y)
        have h₅ := mul_nonneg hBpos.le (sub_nonneg.mpr hb₂)
        nlinarith only [h₄, h₅, mul_nonneg hb₀ (sq_nonneg b)]
    · have hb' : -1 / 2 ≤ b := by dsimp only [b]; linarith only [hx']
      have hbs := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hb₀))
        (neg_le_neg hb') 2
      have hby : b ^ 2 ≤ y ^ 2 / 4 := by
        rw [neg_pow, show (-1 : ℝ) ^ (2 : ℕ) = 1 by norm_num, one_mul] at hbs
        linarith only [hbs, hy, hθ]
      have h₁ := mul_le_mul_of_nonneg_left (show 3 * y ^ 2 / 4 ≤ y ^ 2 - b ^ 2 by
        linarith only [hby]) hBpos.le
      have h₂ := mul_le_mul_of_nonneg_right hb' (add_nonneg (sq_nonneg y) (sq_nonneg b))
      nlinarith only [hBy, h₁, h₂, hby, mul_nonneg (sub_nonneg.mpr hθ) (sq_nonneg y)]
  -- Use one common denominator and bound it by four inverse-power denominators.
  have hxn : 0 ≤ x + n := add_nonneg (hx₀.trans hx) (Nat.cast_nonneg n)
  have hrad : 0 < (x + n) ^ 2 + y ^ 2 := by
    have : 0 < y ^ 2 := by linarith only [hy, hθ]
    positivity
  have hden : B ^ 2 * ((x + n) ^ 2 + y ^ 2) ≤ 4 * B ^ 4 := by
    have hxB : x + (n : ℝ) ≤ (3 / 2) * B := by dsimp only [B]; nlinarith only
      [hx', hθ, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have hxb := pow_le_pow_left₀ hxn hxB 2
    have hyb := pow_le_pow_left₀ (abs_nonneg y) (hyθ.trans hB) 2
    rw [sq_abs] at hyb
    have h₁ : (x + n) ^ 2 + y ^ 2 ≤ 4 * B ^ 2 := by
      nlinarith only [hxb, hyb, sq_nonneg B]
    calc
      _ ≤ B ^ 2 * (4 * B ^ 2) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = _ := by ring
  have heq :
      ((n : ℝ) + 2 * θ - x) / B ^ 2 - (x + n) / ((x + n) ^ 2 + y ^ 2) =
        (B * (y ^ 2 - b ^ 2) + b * (y ^ 2 + b ^ 2)) / (B ^ 2 * ((x + n) ^ 2 + y ^ 2)) := by
    field_simp [hBpos.ne', hrad.ne']
    dsimp only [B, b]
    ring
  change θ * y ^ 2 / (16 * B ^ 4) ≤ _
  rw [heq, show (16 : ℝ) * B ^ 4 = 4 * (4 * B ^ 4) by ring, div_mul_eq_div_div]
  calc
    _ ≤ (θ * y ^ 2 / 4) / (B ^ 2 * ((x + n) ^ 2 + y ^ 2)) := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)

end KPZErgodicity.GridTail

end
