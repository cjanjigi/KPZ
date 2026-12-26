module

public import PathLaws.Polymer.OCY.OcySteepContourCharts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # Horizontal phase gain and chart estimates for BCF's residue rows -/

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

local notation "horizontalPhase(" θ ", " y ")" =>
  (fun t : ℝ => Real.log ‖Complex.Gamma ((t : ℂ) + (y : ℂ) * Complex.I)‖ -
    Complex.re (deriv Complex.digamma (θ : ℂ)) / 2 * (t - θ) ^ 2 -
      Complex.re (Complex.digamma (θ : ℂ)) * t)

private theorem horizontal_phase_derivative (θ y t : ℝ) (hθ : 0 < θ) (hy : y ≠ 0) :
    let F (n : ℕ) :=
      let a := θ + (n : ℝ)
      let q := θ - t
      (a * (y ^ 2 - q ^ 2) + q * (q ^ 2 + y ^ 2)) / (a ^ 2 * ((a - q) ^ 2 + y ^ 2))
    Summable F ∧ HasDerivAt horizontalPhase(θ, y) (∑' n, F n) t := by
  intro F
  let z (u : ℝ) : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have hz (n : ℕ) : z t ≠ -(n : ℂ) := by
    intro he
    exact hy (by simpa [z] using congrArg Complex.im he)
  have hθp (n : ℕ) : (θ : ℂ) ≠ -(n : ℂ) := by
    intro he
    have hre : θ = -(n : ℝ) := by simpa using congrArg Complex.re he
    linarith only [hre, hθ, Nat.cast_nonneg (α := ℝ) n]
  have ht : 0 < (θ : ℂ).re := by simpa using hθ
  obtain ⟨hs, he⟩ := digamma_difference hz hθp
  have h₂r := (bcf_phase_inverse_power_sum_bounds θ 2 hθ (by norm_num)).1
  have h₂ : Summable (fun n : ℕ => (((θ : ℂ) + n) ^ 2)⁻¹) := by
    have hnon (n : ℕ) : 0 ≤ θ + n := by positivity
    simp only [Real.rpow_neg (hnon _), Real.rpow_two] at h₂r
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast] using Complex.ofRealCLM.summable h₂r
  let A (n : ℕ) := ((θ : ℂ) + n)⁻¹ - (z t + n)⁻¹ +
    ((θ - t : ℝ) : ℂ) * (((θ : ℂ) + n) ^ 2)⁻¹
  have hA : Summable A := hs.add (h₂.mul_left _)
  -- Combine the series before taking real parts, keeping the horizontal displacement.
  have hF (n : ℕ) : (A n).re = F n := by
    have ha : 0 < θ + (n : ℝ) := by positivity
    have hD : 0 < (t + (n : ℝ)) ^ 2 + y ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    have hc : (θ : ℂ) + n = ((θ + n : ℝ) : ℂ) := by push_cast; rfl
    have hv : θ + (n : ℝ) - (θ - t) = t + n := by ring
    simp only [A, F, hc, hv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero,
      add_zero, zero_add, ← sq]
    field_simp [ha.ne', hD.ne']
    ring
  refine ⟨(Complex.reCLM.summable hA).congr hF, ?_⟩
  have hsum : ∑' n, F n = (Complex.digamma (z t)).re - (Complex.digamma θ).re +
      (θ - t) * (deriv Complex.digamma θ).re := by
    simp_rw [← hF]
    rw [← Complex.re_tsum hA]
    change ((∑' n, A n)).re = _
    rw [show (∑' n, A n) = _ from hs.tsum_add (h₂.mul_left _),
      ← he, tsum_mul_left, ← (bcf_digamma_derivatives ht).1.deriv]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hline : HasDerivAt z 1 t := by
    simpa [z] using Complex.ofRealCLM.hasDerivAt (x := t) |>.add_const ((y : ℂ) * Complex.I)
  rw [hsum]
  convert ((hasDerivAt_log_norm_gamma hline hz).sub
    ((((hasDerivAt_id t).sub_const θ).fun_pow 2).const_mul
      ((deriv Complex.digamma θ).re / 2))).sub
        ((hasDerivAt_id t).const_mul (Complex.digamma θ).re) using 1
  · rfl
  · simp only [z, mul_one, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

private theorem ray_slope_summand_nonneg (a y q : ℝ) (ha : 4 ≤ a) (hy : 4 ≤ |y|)
    (hq₁ : -(3 / 8) ≤ q) (hq₂ : q ≤ |y|) :
    0 ≤ (a * (y ^ 2 - q ^ 2) + q * (q ^ 2 + y ^ 2)) /
      (a ^ 2 * ((a - q) ^ 2 + y ^ 2)) := by
  apply div_nonneg _ (by positivity)
  by_cases hq : 0 ≤ q
  · have hs := pow_le_pow_left₀ hq hq₂ 2
    rw [sq_abs] at hs
    exact add_nonneg (mul_nonneg (by linarith only [ha]) (sub_nonneg.mpr hs))
      (mul_nonneg hq (by positivity))
  · -- In the last three eighths, the positive height term dominates the overshoot.
    have hqabs : |q| ≤ |y| / 2 := by rw [abs_of_nonpos (le_of_not_ge hq)]; linarith
    have hs := pow_le_pow_left₀ (abs_nonneg q) hqabs 2
    rw [sq_abs, div_pow, sq_abs] at hs
    have hp := mul_nonneg (show 0 ≤ a / 2 from by linarith only [ha])
      (show 0 ≤ y ^ 2 - 4 * q ^ 2 from by linarith only [hs])
    have hp₁ := mul_nonneg (show 0 ≤ a / 2 + q from by linarith only [ha, hq₁]) (sq_nonneg y)
    have hp₂ := mul_nonneg (show 0 ≤ a + q from by linarith only [ha, hq₁]) (sq_nonneg q)
    nlinarith only [hp, hp₁, hp₂]

private theorem ray_first_summand_lower (θ y q : ℝ) (hθ : 4 ≤ θ) (hy : θ ≤ |y|)
    (hq₁ : |y| / 3 ≤ q) (hq₂ : q ≤ |y|) :
    |y| / (9 * θ ^ 2) ≤ (θ * (y ^ 2 - q ^ 2) + q * (q ^ 2 + y ^ 2)) /
      (θ ^ 2 * ((θ - q) ^ 2 + y ^ 2)) := by
  have hq : 0 ≤ q := (by positivity : 0 ≤ |y| / 3).trans hq₁
  have hs := pow_le_pow_left₀ hq hq₂ 2
  rw [sq_abs] at hs
  have hy' : 0 < |y| := by linarith only [hθ, hy]
  have hD : 0 < (θ - q) ^ 2 + y ^ 2 := by
    rw [← sq_abs y]
    positivity
  have hθ' : 0 < θ ^ 2 := sq_pos_of_pos (by linarith only [hθ])
  have habs : |θ - q| ≤ |y| := by
    rw [abs_le]
    constructor <;> linarith only [hy, hθ, hq, hq₂]
  have hD' : (θ - q) ^ 2 + y ^ 2 ≤ 3 * y ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (θ - q)) habs 2
    rw [sq_abs, sq_abs] at h
    linarith only [h, sq_nonneg y]
  rw [div_le_div_iff₀ (by positivity) (mul_pos hθ' hD)]
  have hp : |y| * ((θ - q) ^ 2 + y ^ 2) ≤
      9 * (θ * (y ^ 2 - q ^ 2) + q * (q ^ 2 + y ^ 2)) := by
    nlinarith only [mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hD'),
      mul_nonneg (sq_nonneg y) (show 0 ≤ 3 * q - |y| by linarith only [hq₁]),
      mul_nonneg (show 0 ≤ θ by linarith only [hθ]) (sub_nonneg.mpr hs),
      mul_nonneg hq (sq_nonneg q)]
  convert mul_le_mul_of_nonneg_right hp hθ'.le using 1 <;> ring

private theorem horizontal_ray_increment (θ y l u c : ℝ) (hθ : 0 < θ) (hy : y ≠ 0)
    (hlu : l ≤ u)
    (hslope : ∀ t ∈ Icc l u, c ≤ deriv horizontalPhase(θ, y) t) :
    c * (u - l) ≤ horizontalPhase(θ, y) u - horizontalPhase(θ, y) l := by
  have hd (t : ℝ) := (horizontal_phase_derivative θ y t hθ hy).2
  exact (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => hslope t (interior_subset ht)) l ⟨le_rfl, hlu⟩ u ⟨hlu, le_rfl⟩ hlu

/-- BCF `PFlemPoles` and `PFlemLargeThetaPoles`. The printed zero-displacement
asymptotic does not control the whole shift. Integrating the horizontal digamma
series from `bcf_digamma_series` and the Gamma recurrence, a lower bound on the
first half and nonnegativity on the full interval give a gain for every selected
ray shift, including the possible overshoot of the saddle. -/
theorem bcf_ray_residue_phase_gain (θ y k : ℝ) (hθ : 4 ≤ θ) (hy : θ ≤ |y|)
    (hk : 0 ≤ k) (hk' : k ≤ |y| + 3 / 8) :
    let κ := (deriv Complex.digamma θ).re
    let ψ := (Complex.digamma θ).re
    let f := fun t : ℝ => Real.log ‖Complex.Gamma ((t : ℂ) + (y : ℂ) * Complex.I)‖ -
      κ / 2 * (t - θ) ^ 2 - ψ * t
    |y| * k / (18 * θ ^ 2) ≤ f (θ - |y| + k) - f (θ - |y|) := by
  intro κ ψ f
  let l := θ - |y|
  have hθ' : 0 < θ := by linarith only [hθ]
  have hy' : 4 ≤ |y| := hθ.trans hy
  have hyn : y ≠ 0 := by intro e; rw [e, abs_zero] at hy'; norm_num at hy'
  have hslope (t : ℝ) (ht : t ∈ Icc l (l + k)) :
      0 ≤ deriv horizontalPhase(θ, y) t ∧
        (t ≤ l + k / 2 → |y| / (9 * θ ^ 2) ≤ deriv horizontalPhase(θ, y) t) := by
    obtain ⟨hs, hd⟩ := horizontal_phase_derivative θ y t hθ' hyn
    rw [hd.deriv]
    have hq₁ : -(3 / 8) ≤ θ - t := by dsimp [l] at ht; linarith only [ht.2, hk']
    have hq₂ : θ - t ≤ |y| := by dsimp [l] at ht; linarith only [ht.1]
    have hn (n : ℕ) := ray_slope_summand_nonneg (θ + n) y (θ - t)
      (hθ.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))) hy' hq₁ hq₂
    refine ⟨tsum_nonneg hn, fun ht' => ?_⟩
    have hq₃ : |y| / 3 ≤ θ - t := by dsimp [l] at ht'; linarith only [ht', hk', hy']
    exact (ray_first_summand_lower θ y (θ - t) hθ hy hq₃ hq₂).trans
      (by simpa only [Nat.cast_zero, add_zero] using hs.le_tsum 0 (fun n _ => hn n))
  -- The first half gains at a uniform slope, and the remaining half has nonnegative slope.
  have hmid : l ≤ l + k / 2 := by linarith only [hk]
  have hend : l + k / 2 ≤ l + k := by linarith only [hk]
  have hfirst := horizontal_ray_increment θ y l (l + k / 2) _ hθ' hyn hmid
    (fun t ht => (hslope t ⟨ht.1, ht.2.trans hend⟩).2 ht.2)
  have hlast := horizontal_ray_increment θ y (l + k / 2) (l + k) 0 hθ' hyn hend
    (fun t ht => (hslope t ⟨hmid.trans ht.1, ht.2⟩).1)
  change _ ≤ horizontalPhase(θ, y) (l + k) - horizontalPhase(θ, y) l
  calc
    _ = |y| / (9 * θ ^ 2) * ((l + k / 2) - l) := by ring
    _ ≤ _ := hfirst.trans (by linarith only [hlast])

/-- BCF `PFeqCwKPZ`. The chart in `bcf_steep_chart_geometry` uses at most
twice the absolute height as its real parameter. -/
theorem bcf_steep_chart_abs_le_twice_height (θ : Ici (1 : ℝ)) (r : ℝ) :
    |r| ≤ 2 * |(bcfSteepChart θ r).im| := by
  let x := θ.1
  let h := Real.sqrt (x / 2 - 1 / 16)
  let t₀ := Real.arcsin (h / x)
  let j := h + x * (Real.pi / 2 - t₀)
  let s : ℝ := if r < 0 then -1 else 1
  have hx : 1 ≤ x := θ.2
  have hx' : 0 < x := by linarith only [hx]
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hsq : h ^ 2 = x / 2 - 1 / 16 := Real.sq_sqrt (by linarith only [hx])
  have hhx : h ≤ x := by
    apply (sq_le_sq₀ hh hx'.le).mp
    rw [hsq]
    nlinarith only [hx, mul_nonneg hx'.le (sub_nonneg.mpr hx)]
  have ht₀ : 0 ≤ t₀ := Real.arcsin_nonneg.mpr (by positivity)
  have hsin : x * Real.sin t₀ = h := by
    dsimp only [t₀]
    rw [Real.sin_arcsin (by linarith only [div_nonneg hh hx'.le]) ((div_le_one hx').mpr hhx), mul_div_cancel₀ _ hx'.ne']
  have hhangle : h ≤ x * t₀ := by
    rw [← hsin]
    exact mul_le_mul_of_nonneg_left (Real.sin_le ht₀) hx'.le
  have hj : j ≤ 2 * x := by
    dsimp only [j]
    nlinarith only [hhangle, mul_nonneg hx'.le (sub_nonneg.mpr Real.pi_lt_four.le)]
  have hs : |s| = 1 := by dsimp only [s]; split <;> norm_num
  by_cases hc : |r| ≤ h
  · simp only [bcfSteepChart, show Real.sqrt (θ.1 / 2 - 1 / 16) = h from rfl, ite_eq_left hc,
      Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    linarith only [abs_nonneg r]
  by_cases ha : |r| ≤ j
  · let t := t₀ + (|r| - h) / x
    have ht : 0 ≤ t := add_nonneg ht₀ (div_nonneg (sub_nonneg.mpr (le_of_not_ge hc)) hx'.le)
    have ht' : t ≤ Real.pi / 2 := by
      have hm := (div_le_iff₀ hx').mpr (show |r| - h ≤ (Real.pi / 2 - t₀) * x by
        dsimp only [j] at ha
        linarith only [ha, mul_comm x (Real.pi / 2 - t₀)])
      dsimp only [t]
      linarith only [hm]
    have hsin₀ := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith only [ht', Real.pi_pos])
    have hst : |Real.sin (s * t)| = Real.sin t := by
      by_cases hr : r < 0 <;> simp [s, hr, abs_of_nonneg hsin₀]
    have him : |(bcfSteepChart θ r).im| = x * Real.sin t := by
      change |(if |r| ≤ h then _ else if |r| ≤ j then
        (x : ℂ) * Complex.exp ((s * t : ℝ) * Complex.I) else _ : ℂ).im| = _
      rw [ite_eq_right hc, ite_eq_left ha, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, mul_one, zero_mul, add_zero, zero_add, abs_mul, abs_of_nonneg hx'.le, hst]
    rw [him]
    have hrt : |r| ≤ x * t := by
      dsimp only [t]
      rw [mul_add, mul_div_cancel₀ _ hx'.ne']
      linarith only [hhangle]
    have hsinlin : 2 * t ≤ Real.sin t * Real.pi := by
      exact (div_le_iff₀ Real.pi_pos).mp (by simpa only [div_mul_eq_mul_div] using Real.mul_le_sin ht ht')
    have hts : t ≤ 2 * Real.sin t := by
      nlinarith only [hsinlin, mul_nonneg hsin₀ (sub_nonneg.mpr Real.pi_lt_four.le)]
    exact hrt.trans (by linarith only [mul_le_mul_of_nonneg_left hts hx'.le])
  · have hY : x ≤ x + |r| - j := by linarith only [le_of_not_ge ha]
    have him : |(bcfSteepChart θ r).im| = x + |r| - j := by
      change |(if |r| ≤ h then _ else if |r| ≤ j then _
        else ((j - |r| : ℝ) : ℂ) + ((s * (x + |r| - j) : ℝ) : ℂ) * Complex.I : ℂ).im| = _
      rw [ite_eq_right hc, ite_eq_right ha]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add, abs_mul, hs, one_mul, abs_of_nonneg (hx'.le.trans hY)]
    rw [him]
    linarith only [hj, hY]

end
end KPZErgodicity.GridTail
