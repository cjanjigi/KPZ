module

public import PathLaws.Polymer.OCY.OcyClassicalGammaBounds

@[expose] public section

open Set

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem bcf_vertical_segment (R δ t : ℝ) (hδ : 0 < δ)
    (ht : t ∈ Iio (0 : ℝ) ∪ Ici 3) :
    let s := mellinBarnesLine R δ t
    s.1.re = R ∧ δ ≤ |s.1.im| ∧ |s.1.im - t| ≤ δ + 3 ∧ s.2 = Complex.I := by
  intro s
  rcases ht with ht | ht
  · have ht' : t < 0 := ht
    simp only [s, mellinBarnesLine, ite_eq_left ht', Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
      neg_zero, add_zero, zero_add, true_and, and_true]
    rw [abs_of_neg (by linarith only [ht', hδ]), sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    constructor <;> linarith only [ht']
  · have ht' : 3 ≤ t := ht
    simp only [s, mellinBarnesLine, ite_eq_right (show ¬t < 0 by linarith only [ht']),
      ite_eq_right (show ¬t < 1 by linarith only [ht']),
      ite_eq_right (show ¬t < 2 by linarith only [ht']),
      ite_eq_right (not_lt.mpr ht'), Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
      neg_zero, add_zero, zero_add, true_and, and_true]
    rw [abs_of_nonneg (by linarith only [ht', hδ]), show t - 3 + δ - t = δ - 3 by ring, abs_le]
    exact ⟨by linarith only [ht'], by constructor <;> linarith only [hδ]⟩

private theorem bcf_outer_tangent_norm_le (r : ℝ) : ‖(bcfOcyContour r).2‖ ≤ 2 := by
  unfold bcfOcyContour
  dsimp only
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, mul_one]
  by_cases h : r < 0
  all_goals
    simp only [h, ite_true, ite_false, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    linarith only [Real.abs_cos_le_one (Real.pi / 8), Real.abs_sin_le_one (Real.pi / 8)]

private theorem linear_le_quadratic (x P a : ℝ) (ha : 0 < a) :
    P * |x| ≤ a / 4 * x ^ 2 + P ^ 2 / a := by
  apply le_of_mul_le_mul_left ?_ ha
  rw [mul_add, mul_div_cancel₀ _ ha.ne']
  have h := sq_nonneg (a * |x| - 2 * P)
  simp only [sub_sq, mul_pow, sq_abs] at h
  nlinarith only [h]

private theorem bcf_vertical_height_sq (r t : ℝ) (v s : ℂ) (L : ℝ)
    (hshift : |s.im - t| ≤ L) (hvim : v.im = Real.sin (Real.pi / 8) * r) :
    t ^ 2 ≤ 3 * (s.im + v.im) ^ 2 + 6 * L ^ 2 + r ^ 2 / 3 := by
  -- Control the shift by the two vertical chart offsets and the outer height.
  have hsin : Real.sin (Real.pi / 8) ^ 2 ≤ 1 / 6 := by
    have hcos := Real.cos_two_mul_eq_one_sub (x := Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hcos
    have hsqrt : 4 / 3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hcos, hsqrt]
  have hv := mul_le_mul_of_nonneg_right hsin (sq_nonneg r)
  have hv' : v.im ^ 2 ≤ r ^ 2 / 6 := by
    rw [hvim, mul_pow]
    linarith only [hv]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hshift 2
  rw [sq_abs] at hs
  have ht : t ^ 2 ≤ 3 * (s.im + v.im) ^ 2 + 6 * (s.im - t) ^ 2 + 2 * v.im ^ 2 := by
    nlinarith only [sq_nonneg (2 * (s.im + v.im) + (s.im - t) + v.im),
      sq_nonneg (3 * (s.im - t) - v.im)]
  linarith only [ht, hs, hv']

/-- A pointwise strengthening of BCF's integrated vertical estimate in `eqnest`.
Separate Gaussians in the row parameter `r` and the inner chart parameter `t`
majorize the integrand on the two vertical rays. -/
theorem bcf_vertical_row_envelope (N : ℕ) (τ u : PositiveTime) :
    ∃ D ≥ 0, ∀ (r r' t : ℝ), t ∈ Iio (0 : ℝ) ∪ Ici 3 →
      ‖bcfOcyIntegrand N τ u r r' t‖ ≤
        D * Real.exp (-(τ.1 / 16) * r ^ 2) * Real.exp (-(τ.1 / 8) * t ^ 2) := by
  let φ := Real.pi / 8
  let δ := Real.tan φ / 4
  let P : ℝ := (N + 1 : ℕ) * Real.pi
  let B := |Real.log u.1|
  have hτ : 0 < τ.1 := τ.2
  have hφ : 0 < φ := by dsimp only [φ]; positivity
  have hφ' : φ < Real.pi / 2 := by dsimp only [φ]; linarith only [Real.pi_pos]
  have hk : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ hφ'
  have hc : 0 ≤ Real.cos φ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ, Real.pi_pos], hφ'⟩).le
  have hδ : 0 < δ := div_pos hk (by norm_num)
  obtain ⟨C, hC, hΓ⟩ := bcf_outer_gamma_uniform
  obtain ⟨M, hM, _, hMellin⟩ := norm_bcf_mellin_gamma_le δ hδ
  let J : ℂ := (2 * Real.pi * Complex.I) ^ 2
  let gap : ℝ := 1 / (4 * (1 + 1 / Real.tan φ))
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  let E := M * C ^ (N + 1) / gap * 2 / ‖J‖
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let K := B + τ.1 * (7 / 2) + P ^ 2 / (τ.1 / 2) + B ^ 2 / (τ.1 / 12) +
    τ.1 / 8 * (6 * (δ + 3) ^ 2)
  refine ⟨E * Real.exp K, by positivity, fun r r' t ht => ?_⟩
  let v := bcfOcyContour r
  let w := bcfOcyContour r'
  let s := mellinBarnesLine (2 - v.1.re) δ t
  -- The centered height is BCF's y + Im(v), where BCF's y is Im(s).
  let y := s.1.im + v.1.im
  let F := Real.log u.1 * s.1.re + τ.1 * (v.1 * s.1 + s.1 ^ 2 / 2).re
  obtain ⟨hsre, hsim, hshift, hst⟩ := bcf_vertical_segment (2 - v.1.re) δ t hδ ht
  have hvre : v.1.re = 1 - Real.cos φ * |r| := by
    simp only [v, bcfOcyContour, φ, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
  have hvim : v.1.im = Real.sin φ * r := by
    simp only [v, bcfOcyContour, φ, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
  -- BCF's vertical phase and the argument factor for positive real u.
  have hsre₀ : 0 ≤ s.1.re := by
    rw [hsre, hvre]
    linarith only [mul_nonneg hc (abs_nonneg r)]
  have hsre₁ : s.1.re ≤ 1 + |r| := by
    rw [hsre, hvre]
    linarith only [mul_le_of_le_one_left (abs_nonneg r) (Real.cos_le_one φ)]
  have hlog : Real.log u.1 * s.1.re ≤ B * (1 + |r|) :=
    mul_le_mul (le_abs_self _) hsre₁ hsre₀ (abs_nonneg _)
  have hphase := mul_le_mul_of_nonneg_left
    (bcf_ocy_vertical_phase_bound r v.1 s.1 hvre hvim hsre) hτ.le
  -- On real part two, the reciprocal Gamma is bounded by exp(π |y|),
  -- with an exponent linear in the absolute centered height.
  have hG := norm_inv_gamma_of_re_two (z := s.1 + v.1)
    (by rw [Complex.add_re, hsre, sub_add_cancel])
  have hratio : ‖Complex.Gamma v.1 / Complex.Gamma (s.1 + v.1)‖ ^ (N + 1) ≤
      C ^ (N + 1) * Real.exp (P * |y|) := by
    rw [div_eq_mul_inv, norm_mul, mul_pow, show P * |y| = ((N + 1 : ℕ) : ℝ) *
      (Real.pi * |y|) by dsimp only [P]; ring, Real.exp_nat_mul]
    exact mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hΓ r) _)
      (pow_le_pow_left₀ (norm_nonneg _) hG _) (by positivity) (by positivity)
  -- On the two rays, the Mellin product has the decay in BCF `eqnest`.
  let mellin := Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1)
  let A := -Real.pi * |s.1.im|
  have hMbound : ‖mellin‖ ≤ M * Real.exp A := hMellin s.1 (Or.inl hsim)
  have hden : gap ≤ ‖v.1 + s.1 - w.1‖ := bcf_ocy_classical_contour_denominator_bound r r' t
  have hnormExp : ‖Complex.exp ((Real.log u.1 : ℂ) * s.1 +
      (τ.1 : ℂ) * (v.1 * s.1 + s.1 ^ 2 / 2))‖ = Real.exp F := by
    simp only [F, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  -- Put the factors together before absorbing the linear terms.
  have hraw : ‖bcfOcyIntegrand N τ u r r' t‖ ≤ E * Real.exp (A + P * |y| + F) := by
    change ‖mellin * (Complex.Gamma v.1 / Complex.Gamma (s.1 + v.1)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * s.1 + (τ.1 : ℂ) * (v.1 * s.1 + s.1 ^ 2 / 2)) /
      (v.1 + s.1 - w.1) * s.2 * v.2 / J‖ ≤ _
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
      hnormExp, hst, Complex.norm_I, mul_one]
    calc
      _ ≤ (M * Real.exp A * (C ^ (N + 1) * Real.exp (P * |y|)) *
          Real.exp F / gap * 2) / ‖J‖ := by
        gcongr
        exact bcf_outer_tangent_norm_le r
      _ = _ := by
        rw [Real.exp_add (A + P * |y|) F, Real.exp_add A (P * |y|)]
        dsimp only [E]
        ring
  -- Use part of each Gaussian to absorb the corresponding linear exponential.
  have hP := linear_le_quadratic y P (τ.1 / 2) (half_pos hτ)
  have hB := linear_le_quadratic r B (τ.1 / 12) (div_pos hτ (by norm_num))
  -- The extra step for the pointwise estimate is to control the chart shifts.
  -- This converts the centered Gaussian to a separate Gaussian in t.
  have hy := mul_le_mul_of_nonneg_left
    (bcf_vertical_height_sq r t v.1 s.1 (δ + 3) hshift hvim)
    (show 0 ≤ τ.1 / 8 by positivity)
  have hA : A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _)
  have hexp : A + P * |y| + F ≤ K - τ.1 / 16 * r ^ 2 - τ.1 / 8 * t ^ 2 := by
    change τ.1 * (-y ^ 2 / 2 + 7 / 2 - r ^ 2 / 8) ≥ _ at hphase
    change τ.1 / 8 * t ^ 2 ≤ τ.1 / 8 * (3 * y ^ 2 + 6 * (δ + 3) ^ 2 + r ^ 2 / 3) at hy
    dsimp only [F, K]
    nlinarith only [hA, hlog, hphase, hP, hB, hy]
  refine hraw.trans ?_
  calc
    _ ≤ E * Real.exp (K - τ.1 / 16 * r ^ 2 - τ.1 / 8 * t ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hE
    _ = _ := by
      rw [show K - τ.1 / 16 * r ^ 2 - τ.1 / 8 * t ^ 2 =
        K + -(τ.1 / 16) * r ^ 2 + -(τ.1 / 8) * t ^ 2 by ring, Real.exp_add, Real.exp_add]
      ring

end KPZErgodicity.GridTail
