module

public import PathLaws.Polymer.OCY.OcySteepOuterBoundsAux
public import PathLaws.Polymer.OCY.OcyChainDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # Uniform phase decay on the BCF outer contour -/

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY Set Filter
open scoped Topology ComplexConjugate

noncomputable section

local notation "phase(" x ", " z ")" =>
  (Real.log ‖Complex.Gamma z‖ - Real.log ‖Complex.Gamma (x : ℂ)‖ -
    Complex.re (Complex.digamma (x : ℂ) * (z - (x : ℂ)) +
      deriv Complex.digamma (x : ℂ) * ((z - (x : ℂ)) ^ 2 / 2)))

private theorem gamma_ne_zero_of_im_pos {z : ℂ} (h : 0 < z.im) : Complex.Gamma z ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n he
  rw [he, Complex.neg_im, Complex.natCast_im, neg_zero] at h
  exact (lt_irrefl _) h

private theorem outer_chart_phase (θ : Ici (1 : ℝ)) (d m : ℝ) (hd : 0 < d)
    (hx : 8 ≤ θ.1) (hm₁ : d / 2 * θ.1 ^ 2 ≤ m) (hm₂ : m ≤ 2 * d * θ.1 ^ 2)
    (r : ℝ) (hr : 0 ≤ r) :
    let z := bcfSteepChart θ r
    let y := z.im
    r ≤ 2 * y ∧ |z.re - θ.1| ≤ y + 1 / 4 ∧ Complex.Gamma z ≠ 0 ∧
      (m * phase(θ.1, z) ≤ d / 12 - d / 128 * y ^ 2 ∨
        m * phase(θ.1, z) ≤ -(m / 16) * y) := by
  let x := θ.1
  let h := Real.sqrt (x / 2 - 1 / 16)
  let t₀ := Real.arcsin (h / x)
  let j := h + x * (Real.pi / 2 - t₀)
  have hx' : 0 < x := by linarith only [hx]
  have hm : 0 < m := (by positivity : 0 < d / 2 * x ^ 2).trans_le hm₁
  have hh : 0 < h := Real.sqrt_pos.mpr (by linarith only [hx])
  have hsq : h ^ 2 = x / 2 - 1 / 16 := Real.sq_sqrt (by linarith only [hx])
  have hhx : h < x := by
    apply (sq_lt_sq₀ hh.le hx'.le).mp
    rw [hsq]
    nlinarith only [hx, mul_nonneg hx'.le (show 0 ≤ x - 8 from sub_nonneg.mpr hx)]
  have ht₀ : 0 ≤ t₀ := Real.arcsin_nonneg.mpr (by positivity)
  have ht₀' : t₀ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : x * Real.sin t₀ = h := by
    dsimp only [t₀]
    rw [Real.sin_arcsin (by linarith only [div_nonneg hh.le hx'.le]) ((div_le_one hx').mpr hhx.le)]
    field_simp
  have hhangle : h ≤ x * t₀ := by
    rw [← hsin]
    gcongr
    exact Real.sin_le ht₀
  have hj : j ≤ 2 * x := by
    have hpi := Real.pi_lt_four
    have h := mul_le_mul_of_nonneg_left (show Real.pi / 2 ≤ 2 by linarith only [hpi]) hx'.le
    dsimp only [j]
    linarith only [hhangle, h, show x * (Real.pi / 2 - t₀) = x * (Real.pi / 2) - x * t₀ by ring]
  have hmil : d / 2 ≤ m / x ^ 2 := (le_div_iff₀ (by positivity)).mpr hm₁
  have hmih : m / x ^ 2 ≤ 2 * d := (div_le_iff₀ (by positivity)).mpr hm₂
  intro z y
  by_cases hc : r ≤ h
  · -- The central vertical segment has imaginary height equal to the chart parameter.
    have hz : z = (x - 1 / 4 : ℝ) + (r : ℂ) * Complex.I := by
      simp only [z, bcfSteepChart, x, h, abs_of_nonneg hr, ite_eq_left hc]
    have hre : z.re = x - 1 / 4 := by simp [hz]
    have him : y = r := by simp [y, hz]
    have hyr : r ^ 2 ≤ x / 2 - 1 / 16 := by
      rw [← hsq]
      exact pow_le_pow_left₀ hr hc 2
    refine ⟨by rw [him]; linarith only [hr], ?_, ?_, Or.inl ?_⟩
    · rw [hre, him, show x - 1 / 4 - x = -1 / 4 by ring]
      norm_num
      linarith only [hr]
    · exact Complex.Gamma_ne_zero_of_re_pos (by rw [hre]; linarith only [hx])
    · have hp := mul_le_mul_of_nonneg_left (bcf_outer_center_phase x r hx hyr) hm.le
      rw [← hz] at hp
      rw [him]
      have hu := mul_le_mul_of_nonneg_right hmih (by norm_num : (0 : ℝ) ≤ 1 / 24)
      have hl := mul_le_mul_of_nonneg_right hmil (show 0 ≤ r ^ 2 / 24 by positivity)
      calc
        _ ≤ m * ((1 - r ^ 2) / (24 * x ^ 2)) := hp
        _ = m / x ^ 2 * (1 / 24) - m / x ^ 2 * (r ^ 2 / 24) := by ring
        _ ≤ _ := by nlinarith only [hu, hl, mul_nonneg hd.le (sq_nonneg r)]
  by_cases ha : r ≤ j
  · -- The sine bound on the quarter circle compares the height to the arc-length parameter.
    let t := t₀ + (r - h) / x
    have ht : t ∈ Icc 0 (Real.pi / 2) := by
      refine ⟨add_nonneg ht₀ (div_nonneg (sub_nonneg.mpr (le_of_not_ge hc)) hx'.le), ?_⟩
      have hh := (div_le_iff₀ hx').mpr (show r - h ≤ (Real.pi / 2 - t₀) * x by
        dsimp only [j] at ha
        linarith only [ha, mul_comm x (Real.pi / 2 - t₀)])
      dsimp only [t]
      linarith only [hh]
    have hz : z = (x * Real.cos t : ℝ) + (x * Real.sin t : ℝ) * Complex.I := by
      simp only [z, bcfSteepChart, abs_of_nonneg hr, ite_eq_right hc, ite_eq_left (show r ≤ h + x * (Real.pi / 2 - t₀) from ha), ite_eq_right hr.not_gt,
        one_mul, Complex.exp_ofReal_mul_I, mul_add, ← mul_assoc, ← Complex.ofReal_mul, t, t₀, h, x]
    have hre : z.re = x * Real.cos t := by
      simp only [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    have him : y = x * Real.sin t := by
      simp only [y, hz, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    have hhy : h ≤ y := by
      rw [him, ← hsin]
      gcongr
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith only [ht₀, Real.pi_pos], ht₀'⟩
        ⟨by linarith only [ht.1, Real.pi_pos], ht.2⟩
        (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (le_of_not_ge hc)) hx'.le))
    have hy : 0 < y := hh.trans_le hhy
    have hrt : r ≤ x * t := by
      dsimp only [t]
      rw [mul_add, mul_div_cancel₀ _ hx'.ne']
      linarith only [hhangle]
    have hty : x * t ≤ 2 * y := by
      rw [him]
      have hs := Real.mul_le_sin ht.1 ht.2
      have hs' := (div_le_iff₀ Real.pi_pos).mp (by simpa only [div_mul_eq_mul_div]
        using hs : 2 * t / Real.pi ≤ Real.sin t)
      have hπ := Real.pi_lt_four
      have hsin' : 0 ≤ Real.sin t := by
        exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1
          (by linarith only [ht.2, Real.pi_pos])
      have ht' : t ≤ 2 * Real.sin t := by
        nlinarith only [hs', mul_nonneg hsin' (sub_nonneg.mpr hπ.le)]
      calc
        _ ≤ x * (2 * Real.sin t) := mul_le_mul_of_nonneg_left ht' hx'.le
        _ = _ := by ring
    refine ⟨hrt.trans hty, ?_, gamma_ne_zero_of_im_pos hy, Or.inl ?_⟩
    · have hc₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht.1, Real.pi_pos], ht.2⟩
      have hc₁ := Real.cos_le_one t
      have hs₀ : 0 ≤ Real.sin t := by
        exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith only [ht.2, Real.pi_pos])
      have hsc : 1 - Real.cos t ≤ Real.sin t := by
        apply (sq_le_sq₀ (sub_nonneg.mpr hc₁) hs₀).mp
        nlinarith only [Real.sin_sq_add_cos_sq t, mul_nonneg hc₀ (sub_nonneg.mpr hc₁)]
      rw [hre, him, abs_of_nonpos (by nlinarith only [mul_nonneg hx'.le (sub_nonneg.mpr hc₁)])]
      nlinarith only [mul_le_mul_of_nonneg_left hsc hx'.le]
    · have hp := mul_le_mul_of_nonneg_left (bcf_outer_circle_phase x t hx' ht) hm.le
      rw [← hz] at hp
      have hysq : x / 4 ≤ y ^ 2 := by
        have h := pow_le_pow_left₀ hh.le hhy 2
        rw [hsq] at h
        linarith only [h, hx]
      have hquartic : d / 128 * y ^ 2 ≤ m * (x * Real.sin t ^ 4 / 16) := calc
        _ ≤ d / 32 * (y ^ 4 / x) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hx').mpr
          nlinarith only [mul_nonneg (mul_nonneg hd.le (sq_nonneg y)) (sub_nonneg.mpr hysq)]
        _ = d / 2 * x ^ 2 * (x * Real.sin t ^ 4 / 16) := by
          rw [him]
          field_simp [hx'.ne']
          ring
        _ ≤ _ := by gcongr
      linarith only [hp, hquartic, hd]
  · -- Beyond the junction the height increases at unit speed.
    let Y := x + r - j
    have hY : x ≤ Y := by dsimp [Y]; linarith only [lt_of_not_ge ha]
    have hz : z = (x - Y : ℝ) + (Y : ℂ) * Complex.I := by
      have he : x - Y = j - r := by dsimp [Y]; ring
      simp only [z, bcfSteepChart, abs_of_nonneg hr, ite_eq_right hc, ite_eq_right ha, ite_eq_right hr.not_gt,
        one_mul, Y, j, t₀, h, x, he]
    have hre : z.re = x - Y := by simp [hz]
    have him : y = Y := by simp [y, hz]
    have hy := hx'.trans_le hY
    refine ⟨?_, ?_, gamma_ne_zero_of_im_pos (show 0 < y from him.symm ▸ hy), Or.inr ?_⟩
    · rw [him]
      dsimp only [Y] at *
      linarith only [hj, hY]
    · rw [hre, him, show x - Y - x = -Y by ring, abs_neg, abs_of_nonneg hy.le]
      linarith
    · have hp := bcf_outer_ray_phase x Y hx' hY
      rw [← hz] at hp
      have hp' : phase(x, z) ≤ -Y / 16 := by linarith only [hp, hY]
      rw [him]
      simpa only [neg_div] using (show m * phase(x, z) ≤ -(m / 16) * Y from
        (mul_le_mul_of_nonneg_left hp' hm.le).trans_eq (by ring))

private theorem saddle_coefficients_real (x : ℝ) (hx : 0 < x) :
    (Complex.digamma x).im = 0 ∧ (deriv Complex.digamma x).im = 0 := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  obtain ⟨hs, he⟩ := bcf_digamma_series hxr
  have h₂r := (bcf_phase_inverse_power_sum_bounds x 2 hx (by norm_num)).1
  have h₂ : Summable (fun n : ℕ => (((x : ℂ) + n) ^ 2)⁻¹) := by
    have hnon (n : ℕ) : 0 ≤ x + n := by positivity
    simp only [Real.rpow_neg (hnon _), Real.rpow_two] at h₂r
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast] using Complex.ofRealCLM.summable h₂r
  constructor
  · rw [he, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]
    change Complex.imCLM _ = 0
    rw [hs.map_tsum Complex.imCLM Complex.imCLM.continuous]
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.inv_im, Complex.add_im,
      Complex.ofReal_im, Complex.natCast_im, Complex.one_im, add_zero, neg_zero, zero_div,
      sub_zero, tsum_zero]
  · rw [(bcf_digamma_derivatives hxr).1.deriv]
    change Complex.imCLM _ = 0
    rw [h₂.map_tsum Complex.imCLM Complex.imCLM.continuous]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.imCLM_apply, Complex.ofReal_im, tsum_zero]

private theorem norm_steep_weight (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ)) (z : ℂ)
    (hz : Complex.Gamma z ≠ 0)
    (hc : τ.1 = ((N : ℝ) + 1) * (deriv Complex.digamma θ.1).re) :
    let x := θ.1
    let f := x * (deriv Complex.digamma x).re - (Complex.digamma x).re
    ‖bcfSteepWeight N τ u θ z‖ =
      Real.exp (((N : ℝ) + 1) * phase(x, z) -
        (Real.log u.1 + ((N : ℝ) + 1) * f) * (z.re - x)) := by
  intro x f
  have hx : 0 < x := zero_lt_one.trans_le θ.2
  have hxΓ : Complex.Gamma x ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
  have hq : 0 < ‖Complex.Gamma z‖ / ‖Complex.Gamma x‖ := by
    exact div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hxΓ)
  obtain ⟨hψ, hκ⟩ := saddle_coefficients_real x hx
  rw [bcfSteepWeight, norm_mul, norm_pow, norm_div, Complex.norm_exp,
    ← Real.exp_log hq, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hxΓ)]
  congr 1
  rw [hc]
  simp only [f, x, Nat.cast_add, Nat.cast_one, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, hψ, hκ, zero_mul, mul_zero, sub_zero,
    add_zero, neg_zero, pow_two]
  ring

private theorem norm_steep_weight_chart_neg (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ))
    (r : ℝ) : ‖bcfSteepWeight N τ u θ (bcfSteepChart θ (-r))‖ =
      ‖bcfSteepWeight N τ u θ (bcfSteepChart θ r)‖ := by
  have hchart : bcfSteepChart θ (-r) = conj (bcfSteepChart θ r) := by
    simp only [bcfSteepChart, abs_neg]
    split
    · simp [map_add, map_mul, Complex.conj_I, map_ofNat]
    have hs : (if -r < 0 then (-1 : ℝ) else 1) = -(if r < 0 then -1 else 1) := by
      rcases lt_trichotomy r 0 with hr | hr | hr
      · simp [hr, (neg_pos.mpr hr).not_gt]
      · subst r
        simp [Real.sqrt_nonneg] at *
      · simp [hr.not_gt, neg_neg_of_pos hr]
    rw [hs]
    split
    · simp [neg_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg]
    · simp [neg_mul, map_add, map_mul, Complex.conj_I, map_ofNat]
  rw [hchart, ← Complex.norm_conj (bcfSteepWeight N τ u θ (bcfSteepChart θ r))]
  simp only [bcfSteepWeight, map_mul, map_div₀, map_pow, map_sub, map_neg, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.Gamma_conj, Complex.Gamma_ofReal, map_ofNat]

/-- BCF `PFeqCwKPZ` and `PFPropBoundKPZ`, Cases 1 and 2(a). The centered
phase decays along the vertical, arc and ray pieces. `PFlemPathWCircle`
provides the arc argument and `PFlemLargeThetaW` (1952–1968) the ray argument.
For the central estimate, the Lean derivative-series derivation replaces the
Taylor input of `PFPropBoundKPZ`, Case 1: the digamma series behind the paper's
step requires positive real part, which fails on the outgoing ray past the
junction. The uniform ray slope, bounded-speed real-chart comparison and finite
argument correction are derived here. -/
theorem bcf_steep_outer_weight_bound (d S : PositiveTime) (θ : ℕ → Ici (1 : ℝ))
    (hθ : Tendsto (fun N => (θ N).1) atTop atTop)
    (hscale : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (θ N).1 ^ 2) atTop (𝓝 d.1))
    (hcritical : ∀ᶠ N : ℕ in atTop,
      (bcfTime d N).1 = ((N : ℝ) + 1) * (deriv Complex.digamma (θ N).1).re)
    (harg : ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      let x := (θ N).1
      let κ := (deriv Complex.digamma x).re
      let f := x * κ - (Complex.digamma x).re
      |Real.log (bcfArgument d S N).1 + ((N : ℝ) + 1) * f - Real.log S.1| ≤ C / x ^ 2) :
    ∃ C > (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ r : ℝ,
      ‖bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N)
        (bcfSteepChart (θ N) r)‖ ≤ C * Real.exp (-a * |r|) := by
  obtain ⟨C, hC, harg⟩ := harg
  let b := |Real.log S.1| + C
  let k := d.1 / 128
  let B := d.1 / 12 + b / 4 + (b + 1) ^ 2 / (4 * k)
  have hd : 0 < d.1 := d.2
  have hk : 0 < k := by dsimp [k]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hB : b / 4 ≤ B := by dsimp [B]; linarith only [hd,
    show 0 ≤ (b + 1) ^ 2 / (4 * k) by positivity]
  refine ⟨Real.exp B, Real.exp_pos _, 1 / 2, by norm_num, ?_⟩
  have h₁ := hscale.eventually (eventually_ge_nhds (show d.1 / 2 < d.1 by linarith only [hd]))
  have h₂ := hscale.eventually (eventually_le_nhds (show d.1 < 2 * d.1 by linarith only [hd]))
  have hx := hθ.eventually_ge_atTop 8
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16 * (b + 1))
  filter_upwards [h₁, h₂, hx, hm, hcritical, harg] with N h₁ h₂ hx hm hc hu
  let x := (θ N).1
  let m := (N : ℝ) + 1
  let f := x * (deriv Complex.digamma x).re - (Complex.digamma x).re
  let δ := Real.log (bcfArgument d S N).1 + m * f
  have hx' : 0 < x := by linarith only [hx]
  have hm₁ : d.1 / 2 * x ^ 2 ≤ m := (le_div_iff₀ (by positivity)).mp h₁
  have hm₂ : m ≤ 2 * d.1 * x ^ 2 := (div_le_iff₀ (by positivity)).mp h₂
  -- The finite argument correction is retained as a bounded linear term.
  have hδ : |δ| ≤ b := by
    have herr : |δ - Real.log S.1| ≤ C / x ^ 2 := hu
    have hb' : C / x ^ 2 ≤ C := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact le_mul_of_one_le_right hC.le (by nlinarith only [hx, sq_nonneg (x - 1)])
    calc
      _ = |δ - Real.log S.1 + Real.log S.1| := by rw [sub_add_cancel]
      _ ≤ |δ - Real.log S.1| + |Real.log S.1| := abs_add_le _ _
      _ ≤ _ := by dsimp [b]; linarith only [herr, hb']
  have hpos (r : ℝ) (hr : 0 ≤ r) :
      ‖bcfSteepWeight N (bcfTime d N) (bcfArgument d S N) (θ N)
        (bcfSteepChart (θ N) r)‖ ≤ Real.exp B * Real.exp (-(1 / 2 : ℝ) * r) := by
    let z := bcfSteepChart (θ N) r
    let y := z.im
    obtain ⟨hry, hshift, hΓ, hphase⟩ := outer_chart_phase (θ N) d.1 m hd hx hm₁ hm₂ r hr
    have hy : 0 ≤ y := by linarith only [hry, hr]
    have hcorr : -δ * (z.re - x) ≤ b * (y + 1 / 4) := calc
      _ ≤ |(-δ) * (z.re - x)| := le_abs_self _
      _ = |δ| * |z.re - x| := by rw [abs_mul, abs_neg]
      _ ≤ _ := by gcongr
    rw [norm_steep_weight N _ _ _ _ hΓ hc, ← Real.exp_add, Real.exp_le_exp]
    change m * phase(x, z) - δ * (z.re - x) ≤ B + -(1 / 2 : ℝ) * r
    change r ≤ 2 * y at hry
    rcases hphase with hquad | hlin
    · -- Complete the square for the central and circular pieces.
      have hs : (b + 1) * y - k * y ^ 2 ≤ (b + 1) ^ 2 / (4 * k) := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith only [sq_nonneg (2 * k * y - (b + 1))]
      change m * phase(x, z) ≤ d.1 / 12 - k * y ^ 2 at hquad
      dsimp only [B]
      linarith only [hquad, hcorr, hs, hry]
    · change m * phase(x, z) ≤ -(m / 16) * y at hlin
      have hmass : b + 1 ≤ m / 16 := by dsimp [m]; linarith only [hm]
      have h := mul_le_mul_of_nonneg_right hmass hy
      linarith only [hlin, h, hcorr, hB, hry]
  intro r
  rcases le_total 0 r with hr | hr
  · simpa only [abs_of_nonneg hr] using hpos r hr
  · rw [← norm_steep_weight_chart_neg N _ _ _ r]
    simpa only [abs_of_nonpos hr] using hpos (-r) (neg_nonneg.mpr hr)

end
end KPZErgodicity.GridTail
