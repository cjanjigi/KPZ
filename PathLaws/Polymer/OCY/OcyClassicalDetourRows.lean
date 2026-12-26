module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import PathLaws.Polymer.OCY.OcyClassicalGammaBounds

@[expose] public section

/-! Exponential bounds for the finite detour in the classical OCY kernel. -/

open Set PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

private theorem bcf_mellin_gamma_uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, δ ≤ |s.im| ∨ s.re = 1 / 2 →
      ‖Complex.Gamma (-s) * Complex.Gamma (1 + s)‖ ≤ C := by
  obtain ⟨C, hC, -, hbound⟩ := norm_bcf_mellin_gamma_le δ hδ
  refine ⟨C, hC, fun s hs => (hbound s hs).trans ?_⟩
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _)))

section

/-- BCF `kuineq1`. The finite detour integrand decays exponentially along the exterior rays. -/
theorem bcf_ray_detour_integrand_bound (N : ℕ) (τ u : PositiveTime) (θ A L δ ρ : ℝ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hρ : 0 < ρ) :
    ∃ Y ≥ 1, ∃ D ≥ 0, ∀ v v' s : ℂ, Y ≤ |v.im| →
      1 - L * |v.im| ≤ v.re → v.re ≤ θ - |v.im| →
      1 / 2 ≤ s.re → s.re ≤ A - v.re →
      |s.im| ≤ δ → (δ ≤ |s.im| ∨ s.re = 1 / 2) → ρ ≤ ‖v + s - v'‖ →
      ‖Complex.Gamma (-s) * Complex.Gamma (1 + s) *
        (Complex.Gamma v / Complex.Gamma (v + s)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2)) /
        (v + s - v')‖ ≤ D * Real.exp (-(τ.1 / 16) * |v.im|) := by
  -- Bound the Mellin pair and the Gamma ratio separately.
  obtain ⟨M, hM, hmellin⟩ := bcf_mellin_gamma_uniform δ hδ
  obtain ⟨C, hC, K, -, hΓ⟩ := bcf_detour_ratio_bound_of_ray L δ hL hδ
  have hτ : 0 < τ.1 := τ.2
  let J := Real.log u.1 + ((N : ℝ) + 1) * K + τ.1 * ((θ + A) / 2)
  let Y := max (max 1 (δ + 1)) (max θ (8 * max J 0 / τ.1))
  let D := M * C ^ (N + 1) / ρ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨Y, (le_max_left _ _).trans (le_max_left _ _), D, hD,
    fun v v' s hy hvlo hvhi hlo hhi him hpole hden => ?_⟩
  let F := ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2)).re
  have hθy : θ ≤ |v.im| := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have hv₁ : v.re ≤ 1 := by linarith only [hθy, hvhi]
  have hr := hΓ v s hvlo hv₁ ((le_max_left _ _).trans hy) hlo him
  have hratio : ‖Complex.Gamma v / Complex.Gamma (v + s)‖ ^ (N + 1) ≤
      C ^ (N + 1) * Real.exp (((N : ℝ) + 1) * K * s.re) := by
    rw [show ((N : ℝ) + 1) * K * s.re = ((N + 1 : ℕ) : ℝ) * (K * s.re) by
      push_cast; ring, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr _
  -- Use the end of the detour to bound the quadratic term, then absorb the imaginary cross term.
  have hs : 0 ≤ s.re := by linarith only [hlo]
  have hre : v.re + s.re / 2 ≤ (θ + A) / 2 - |v.im| / 2 := by
    linarith only [hvhi, hhi]
  have him' : -(v.im * s.im) ≤ |v.im| * (s.re / 4) := calc
    _ ≤ |v.im| * |s.im| := by rw [← abs_mul]; exact neg_le_abs _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [him, hδ', hlo]) (abs_nonneg v.im)
  have hphase : (v * s + s ^ 2 / 2).re ≤ ((θ + A) / 2 - |v.im| / 4) * s.re := by
    simp only [Complex.add_re, Complex.mul_re, pow_two s, Complex.div_ofNat_re]
    nlinarith only [mul_le_mul_of_nonneg_right hre hs, him', sq_nonneg s.im]
  -- Beyond the cutoff the phase absorbs both the Gamma-ratio growth and the argument factor.
  have hj : 8 * max J 0 ≤ |v.im| * τ.1 :=
    (div_le_iff₀ hτ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hy))
  have hj' : J - τ.1 / 4 * |v.im| ≤ -(τ.1 / 8) * |v.im| := by
    linarith only [hj, le_max_left J 0]
  have hexp : ((N : ℝ) + 1) * K * s.re + F ≤ -(τ.1 / 16) * |v.im| := by
    have hF : F = Real.log u.1 * s.re + τ.1 * (v * s + s ^ 2 / 2).re := by
      simp only [F, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hF]
    have hneg := mul_le_mul_of_nonneg_right hj' hs
    dsimp only [J] at hneg
    have hhalf := mul_le_mul_of_nonpos_left hlo
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hτ] : -(τ.1 / 8) ≤ 0) (abs_nonneg v.im))
    nlinarith only [mul_le_mul_of_nonneg_left hphase hτ.le, hneg, hhalf]
  -- Divide by the uniform Cauchy gap and combine the exponentials.
  calc
    _ ≤ D * Real.exp (((N : ℝ) + 1) * K * s.re + F) := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_exp]
      calc
        _ ≤ M * (C ^ (N + 1) * Real.exp (((N : ℝ) + 1) * K * s.re)) *
            Real.exp F / ρ := by gcongr; exact hmellin s hpole
        _ = _ := by rw [Real.exp_add]; dsimp only [D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hD

private theorem bcf_detour_angle_bounds :
    0 < Real.sin (Real.pi / 8) ∧ 0 < Real.cos (Real.pi / 8) ∧
      Real.tan (Real.pi / 8) ≤ 1 / 2 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo (x := Real.pi / 8)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hsin, hcos, ?_⟩
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt₀ := Real.sqrt_nonneg 2
  have hsqrt₁ : 6 / 5 ≤ Real.sqrt 2 := by
    by_contra! h
    nlinarith only [hsqrt, mul_nonneg hsqrt₀ (sub_nonneg.mpr h.le)]
  have hsqrt₂ : Real.sqrt 2 ≤ 2 := by
    apply (sq_le_sq₀ hsqrt₀ (by norm_num)).mp
    rw [hsqrt]
    norm_num
  have hs := Real.sq_sqrt (sub_nonneg.mpr hsqrt₂)
  have hc := Real.sq_sqrt (show 0 ≤ 2 + Real.sqrt 2 by positivity)
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos]
  apply (sq_le_sq₀ hsin.le (by positivity)).mp
  rw [Real.sin_pi_div_eight, Real.cos_pi_div_eight]
  nlinarith only [hs, hc, hsqrt₁]

private theorem bcf_detour_compact_bound (N : ℕ) (τ u : PositiveTime) (B ρ : ℝ)
    (hρ : 0 < ρ) :
    ∃ M ≥ 0, ∀ r : ℝ, ∀ v' s : ℂ, |r| ≤ B →
      1 / 2 ≤ s.re → s.re ≤ 2 - (bcfOcyContour r).1.re →
      |s.im| ≤ Real.tan (Real.pi / 8) / 4 →
      (Real.tan (Real.pi / 8) / 4 ≤ |s.im| ∨ s.re = 1 / 2) →
      ρ ≤ ‖(bcfOcyContour r).1 + s - v'‖ →
      ‖bcfUnparametrizedIntegrand N τ u (bcfOcyContour r).1 v' s‖ ≤ M := by
  let φ := Real.pi / 8
  let δ := Real.tan φ / 4
  obtain ⟨hsin, hcos, -⟩ := bcf_detour_angle_bounds
  have hδ : 0 < δ := by dsimp only [δ]; rw [Real.tan_eq_sin_div_cos]; positivity
  obtain ⟨C, hC, hΓ⟩ := bcf_outer_gamma_uniform
  obtain ⟨E, hE, hmellin⟩ := bcf_mellin_gamma_uniform δ hδ
  -- The reciprocal Gamma is continuous on a fixed box containing every bounded v + s.
  let f (p : ℝ × ℝ) := ‖(Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹‖
  have hf : Continuous f := (Complex.differentiable_one_div_Gamma.continuous.comp
    (show Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) by fun_prop)).norm
  let box := Icc (-B) (2 : ℝ) ×ˢ Icc (-(B + δ)) (B + δ)
  obtain ⟨P, hP⟩ := (show IsCompact box from isCompact_Icc.prod isCompact_Icc).bddAbove_image
    hf.continuousOn
  have hτ : 0 < τ.1 := τ.2
  let M := E * (C * max 0 P) ^ (N + 1) *
    Real.exp (|Real.log u.1| * (1 + B) + 6 * τ.1) / ρ
  refine ⟨M, by dsimp only [M]; positivity, fun r v' s hr hs hR him hpole hden => ?_⟩
  let v := (bcfOcyContour r).1
  have hre : v.re = 1 - Real.cos φ * |r| := by simp [v, bcfOcyContour, φ]
  have himv : v.im = Real.sin φ * r := by simp [v, bcfOcyContour, φ]
  have hre₁ : Real.cos φ * |r| ≤ B :=
    (mul_le_of_le_one_left (abs_nonneg _) (Real.cos_le_one _)).trans hr
  have him₁ : |v.im| ≤ B := by
    rw [himv, abs_mul, abs_of_pos hsin]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sin_le_one _)).trans hr
  have hbox : ((s + v).re, (s + v).im) ∈ box := by
    refine ⟨⟨?_, ?_⟩, abs_le.mp ?_⟩
    · rw [Complex.add_re, hre]; linarith only [hs, hre₁]
    · rw [Complex.add_re]; linarith only [hR]
    · rw [Complex.add_im]
      exact (abs_add_le _ _).trans ((add_le_add (show |s.im| ≤ δ from him) him₁).trans_eq
        (add_comm δ B))
  have hrec : ‖(Complex.Gamma (s + v))⁻¹‖ ≤ max 0 P := by
    refine le_trans ?_ (le_max_right _ _)
    simpa only [f, Complex.re_add_im] using hP (mem_image_of_mem f hbox)
  have hratio : ‖Complex.Gamma v / Complex.Gamma (s + v)‖ ≤ C * max 0 P := by
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hΓ r) hrec (norm_nonneg _) (zero_le_one.trans hC)
  -- The fixed-detour phase is bounded above, and the argument factor is bounded on the box.
  have hphase := bcf_ocy_detour_phase_bound r v s hre himv hs hR him
  have hphase' : (v * s + s ^ 2 / 2).re ≤ 6 :=
    hphase.trans (sub_le_self _ (by
      have hs₀ : 0 ≤ s.re := by linarith only [hs]
      positivity))
  have hlog : Real.log u.1 * s.re ≤ |Real.log u.1| * (1 + B) :=
    mul_le_mul (le_abs_self _) (by linarith only [hR, hre, hre₁])
      (by linarith only [hs]) (abs_nonneg _)
  have hexp : ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2)).re ≤
      |Real.log u.1| * (1 + B) + 6 * τ.1 := by
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    linarith only [hlog, mul_le_mul_of_nonneg_left hphase' hτ.le]
  -- The Cauchy gap keeps this compact-region bound uniform in the second outer point.
  rw [bcfUnparametrizedIntegrand, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  change _ ≤ E * (C * max 0 P) ^ (N + 1) *
    Real.exp (|Real.log u.1| * (1 + B) + 6 * τ.1) / ρ
  gcongr
  · exact hmellin s hpole

/-- BCF `kuineq1`, Step 1. The finite detour has an integrable exponential row
envelope, complementing the vertical estimate in `eqnest`. -/
theorem bcf_detour_row_envelope (N : ℕ) (τ u : PositiveTime) :
    ∃ c > 0, ∃ D ≥ 0, ∀ (r r' t : ℝ), t ∈ Ico (0 : ℝ) 3 →
      ‖bcfOcyIntegrand N τ u r r' t‖ ≤ D * Real.exp (-c * |r|) := by
  let φ := Real.pi / 8
  let δ := Real.tan φ / 4
  let ρ := 1 / (4 * (1 + 1 / Real.tan φ))
  obtain ⟨hsin, hcos, htan⟩ := bcf_detour_angle_bounds
  have htan₀ : 0 < Real.tan φ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ ≤ 1 / 8 := by dsimp only [δ, φ]; linarith only [htan]
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hτ : 0 < τ.1 := τ.2
  have hsc : Real.sin φ ≤ Real.cos φ := by
    rw [← div_le_one₀ hcos, ← Real.tan_eq_sin_div_cos]
    exact htan.trans (by norm_num)
  -- Apply the ray bound with the slope and height of the fixed outer contour.
  obtain ⟨Y, -, D, hD, hfar⟩ := bcf_ray_detour_integrand_bound N τ u 1 2
    (Real.cos φ / Real.sin φ) δ ρ (by positivity) hδ hδ' hρ
  let B := Y / Real.sin φ
  obtain ⟨M, hM, hnear⟩ := bcf_detour_compact_bound N τ u B ρ hρ
  let c := τ.1 / 32 * Real.sin φ
  have hc : 0 < c := by dsimp only [c]; positivity
  let E := max D (M * Real.exp (2 * c * B))
  have hE : 0 ≤ E := hD.trans (le_max_left _ _)
  refine ⟨c, hc, E * (1 + 2 * δ + c⁻¹) * 2 /
    ‖(2 * Real.pi * Complex.I : ℂ) ^ 2‖, by positivity, fun r r' t ht => ?_⟩
  let v := bcfOcyContour r
  let R := 2 - v.1.re
  let s := mellinBarnesLine R δ t
  have hre : v.1.re = 1 - Real.cos φ * |r| := by simp [v, bcfOcyContour, φ]
  have him : |v.1.im| = Real.sin φ * |r| := by
    have hi : v.1.im = Real.sin φ * r := by simp [v, bcfOcyContour, φ]
    rw [hi, abs_mul, abs_of_pos hsin]
  have hR_eq : R = 1 + Real.cos φ * |r| := by dsimp only [R]; rw [hre]; ring
  have hR : 1 / 2 ≤ R := by rw [hR_eq]; linarith only [mul_nonneg hcos.le (abs_nonneg r)]
  rcases bcf_ocy_detour_bounds hR hδ ht with ⟨⟨hlo, hhi, hs_im⟩, hpole, htan_s⟩
  have hden : ρ ≤ ‖v.1 + s.1 - (bcfOcyContour r').1‖ :=
    bcf_ocy_classical_contour_denominator_bound r r' t
  -- Join the ray estimate to the bounded-region estimate with a common exponential envelope.
  have hamp : ‖bcfUnparametrizedIntegrand N τ u v.1 (bcfOcyContour r').1 s.1‖ ≤
      E * Real.exp (-(2 * c) * |r|) := by
    by_cases hr : Y ≤ |v.1.im|
    · have hvlo : 1 - Real.cos φ / Real.sin φ * |v.1.im| ≤ v.1.re := by
        rw [him, hre, show Real.cos φ / Real.sin φ * (Real.sin φ * |r|) =
          Real.cos φ * |r| by rw [← mul_assoc, div_mul_cancel₀ _ (show Real.sin φ ≠ 0 from hsin.ne')]]
      have hvhi : v.1.re ≤ 1 - |v.1.im| := by
        rw [hre, him]
        linarith only [mul_le_mul_of_nonneg_right hsc (abs_nonneg r)]
      have h := hfar v.1 (bcfOcyContour r').1 s.1 hr hvlo hvhi hlo hhi hs_im hpole hden
      rw [him,
        show -(τ.1 / 16) * (Real.sin φ * |r|) = -(2 * c) * |r| by dsimp only [c]; ring] at h
      simpa only [bcfUnparametrizedIntegrand, add_comm s.1 v.1] using
        h.trans (mul_le_mul_of_nonneg_right (le_max_left D (M * Real.exp (2 * c * B)))
          (Real.exp_pos _).le)
    · have hrB : |r| ≤ B := (le_div_iff₀ hsin).mpr (by
        rw [mul_comm, ← him]; exact (lt_of_not_ge hr).le)
      have h := hnear r (bcfOcyContour r').1 s.1 hrB hlo hhi hs_im hpole hden
      refine h.trans ?_
      calc
        M = (M * Real.exp (2 * c * B)) * Real.exp (-(2 * c) * B) := by
          rw [mul_assoc, ← Real.exp_add, show 2 * c * B + -(2 * c) * B = 0 by ring,
            Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hrB (by linarith only [hc]))) (Real.exp_pos _).le hE
  -- The outer tangent is bounded, and the inner tangent grows at most linearly.
  have hv_tan : ‖v.2‖ ≤ 2 := by
    dsimp only [v, bcfOcyContour]
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp only [norm_mul, norm_neg, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcos, abs_of_pos hsin] <;>
      linarith only [Real.cos_le_one (Real.pi / 8), Real.sin_le_one (Real.pi / 8)]
  have hs_tan : ‖s.2‖ ≤ (1 + 2 * δ + c⁻¹) * Real.exp (c * |r|) := by
    have hR' : R ≤ 1 + |r| := by
      rw [hR_eq]
      linarith only [mul_le_of_le_one_left (abs_nonneg r) (Real.cos_le_one φ)]
    have hlin : |r| ≤ c⁻¹ * Real.exp (c * |r|) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      linarith only [Real.add_one_le_exp (c * |r|)]
    have hconst := le_mul_of_one_le_right (show 0 ≤ 1 + 2 * δ by positivity)
      (Real.one_le_exp (by positivity : 0 ≤ c * |r|))
    rw [add_mul]
    linarith only [hconst, hlin, htan_s, hR']
  -- Spend half of the exponential decay on the inner tangent.
  change ‖bcfUnparametrizedIntegrand N τ u v.1 (bcfOcyContour r').1 s.1 *
    s.2 * v.2 / (2 * Real.pi * Complex.I) ^ 2‖ ≤ _
  rw [norm_div, norm_mul, norm_mul]
  calc
    _ ≤ E * Real.exp (-(2 * c) * |r|) *
        ((1 + 2 * δ + c⁻¹) * Real.exp (c * |r|)) * 2 /
        ‖(2 * Real.pi * Complex.I : ℂ) ^ 2‖ := by gcongr
    _ = _ := by
      rw [show -c * |r| = -(2 * c) * |r| + c * |r| by ring, Real.exp_add]
      ring

end

end KPZErgodicity.GridTail
