module

public import PathLaws.Polymer.OCY.OcyHomotopyKernel
public import PathLaws.Polymer.OCY.OcyClassicalDetourRows

@[expose] public section

open Set Filter MeasureTheory
open PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

/-- In BCF `kuineq1` and `eqnest`, the Mellin factor from
`norm_bcf_mellin_gamma_le` and a positive Cauchy gap bound the full integrand
by the Gamma-ratio and phase amplitude. -/
private theorem bcf_homotopy_integrand_le_amplitude (N : ℕ) (τ u : PositiveTime)
    (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ M > 0, ∀ v v' s : ℂ, (δ ≤ |s.im| ∨ s.re = 1 / 2) →
      ρ ≤ ‖v + s - v'‖ →
      ‖bcfUnparametrizedIntegrand N τ u v v' s‖ ≤ M *
        ‖(Complex.Gamma v / Complex.Gamma (v + s)) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2))‖ := by
  obtain ⟨E, hE, _, hMellin⟩ := norm_bcf_mellin_gamma_le δ hδ
  refine ⟨E / ρ, div_pos hE hρ, fun v v' s hs hg => ?_⟩
  have hm := (hMellin s hs).trans (mul_le_of_le_one_right hE.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _))))
  rw [bcfUnparametrizedIntegrand, add_comm s v,
    mul_assoc (Complex.Gamma (-s) * Complex.Gamma (1 + s)), norm_div, norm_mul]
  calc
    _ ≤ E * ‖(Complex.Gamma v / Complex.Gamma (v + s)) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2))‖ / ρ := by
      gcongr
    _ = _ := by ring

private theorem continuousOn_bcf_row_gamma {B : Set ℂ}
    (hpole : ∀ v ∈ B, v.im ≠ 0 ∨ 0 < v.re) : ContinuousOn Complex.Gamma B := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  apply Complex.differentiableAt_Gamma
  intro n hn
  have hp := hpole v hv
  rw [hn, Complex.neg_im, Complex.natCast_im, neg_zero, Complex.neg_re,
    Complex.natCast_re] at hp
  exact hp.elim (fun hi => hi rfl) (fun hr => (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hr)

/-- BCF `kuineq1`, Step 3. On compact sets of pole-free first entries and
bounded shifts, the amplitude is bounded independently of the second entry.
Apply `bcf_homotopy_integrand_le_amplitude` to include the Cauchy gap. -/
private theorem bcf_homotopy_compact_detour_amplitude (N : ℕ) (τ u : PositiveTime)
    {B : Set ℂ} (hB : IsCompact B) (hpole : ∀ v ∈ B, v.im ≠ 0 ∨ 0 < v.re) (S : ℝ) :
    ∃ E ≥ 0, ∀ v ∈ B, ∀ s : ℂ, ‖s‖ ≤ S →
      ‖(Complex.Gamma v / Complex.Gamma (v + s)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2))‖ ≤ E := by
  let F (p : ℂ × ℂ) :=
    (Complex.Gamma p.1 / Complex.Gamma (p.1 + p.2)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * p.2 + (τ.1 : ℂ) * (p.1 * p.2 + p.2 ^ 2 / 2))
  let K := B ×ˢ Metric.closedBall (0 : ℂ) S
  have hΓ := (continuousOn_bcf_row_gamma hpole).comp continuous_fst.continuousOn
    (fun _ (hp : _ ∈ K) => hp.1)
  have hrec : Continuous (fun p : ℂ × ℂ => (Complex.Gamma (p.1 + p.2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (continuous_fst.add continuous_snd)
  have hF : ContinuousOn F K := by
    simp only [F, div_eq_mul_inv]
    exact ((hΓ.mul hrec.continuousOn).pow _).mul (by fun_prop)
  obtain ⟨E, hE⟩ := (hB.prod (isCompact_closedBall 0 S)).exists_bound_of_continuousOn hF
  refine ⟨max E 0, le_max_right _ _, fun v hv s hs => (hE (v, s) ⟨hv, ?_⟩).trans
    (le_max_left _ _)⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hs

/-- BCF `eqnest`, Step 3. With the first entry in a compact pole-free set,
`PathLaws.Whittaker.reciprocal_gamma_strip` and the centered quadratic phase
bound the amplitude by an integrable Gaussian on the common vertical line. -/
private theorem bcf_homotopy_compact_vertical_amplitude (N : ℕ) (τ u : PositiveTime)
    {B : Set ℂ} (hB : IsCompact B) (hpole : ∀ v ∈ B, v.im ≠ 0 ∨ 0 < v.re) (A : ℝ) :
    ∃ D ≥ 0, Integrable (fun y : ℝ => D * Real.exp (-(τ.1 / 4) * y ^ 2)) ∧
      ∀ v ∈ B, ∀ z : ℂ, z.re = A →
        ‖(Complex.Gamma v / Complex.Gamma z) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * (z - v) +
            (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2))‖ ≤
          D * Real.exp (-(τ.1 / 4) * z.im ^ 2) := by
  let F (v : ℂ) := Complex.Gamma v ^ (N + 1) *
    Complex.exp (-((Real.log u.1 : ℂ) * v + (τ.1 : ℂ) * v ^ 2 / 2))
  have hF : ContinuousOn F B :=
    ((continuousOn_bcf_row_gamma hpole).pow _).mul (by fun_prop)
  obtain ⟨E, hE⟩ := hB.exists_bound_of_continuousOn hF
  obtain ⟨C, k, hC, hΓ⟩ := PathLaws.Whittaker.reciprocal_gamma_strip A A
  let P := ((N + 1 : ℕ) : ℝ) * ((k : ℝ) + Real.pi / 2)
  let J := Real.log u.1 * A + τ.1 * A ^ 2 / 2 + P ^ 2 / τ.1
  let D := max E 0 * C ^ (N + 1) * Real.exp J
  have hτ : 0 < τ.1 := τ.2
  refine ⟨D, by dsimp only [D]; positivity,
    (integrable_exp_neg_mul_sq (div_pos hτ (by norm_num))).const_mul _, ?_⟩
  intro v hv z hz
  -- Center the phase at z and isolate all dependence on the compact first entry.
  have hfactor :
      (Complex.Gamma v / Complex.Gamma z) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * (z - v) +
            (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2)) =
      F v * ((Complex.Gamma z)⁻¹ ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * z + (τ.1 : ℂ) * z ^ 2 / 2)) := by
    rw [show (Real.log u.1 : ℂ) * (z - v) +
      (τ.1 : ℂ) * (v * (z - v) + (z - v) ^ 2 / 2) =
        -((Real.log u.1 : ℂ) * v + (τ.1 : ℂ) * v ^ 2 / 2) +
          ((Real.log u.1 : ℂ) * z + (τ.1 : ℂ) * z ^ 2 / 2) by ring,
      Complex.exp_add, div_eq_mul_inv, mul_pow]
    unfold F
    ring
  -- Absorb the strip's polynomial factor and then the resulting linear exponent.
  have hpoly : (1 + |z.im|) ^ k ≤ Real.exp ((k : ℝ) * |z.im|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  have hinv : ‖(Complex.Gamma z)⁻¹‖ ^ (N + 1) ≤ C ^ (N + 1) * Real.exp (P * |z.im|) := by
    rw [show P * |z.im| = ((N + 1 : ℕ) : ℝ) * (((k : ℝ) + Real.pi / 2) * |z.im|) by
      unfold P; ring, Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    have hh := hΓ z hz.ge hz.le
    rw [show ((k : ℝ) + Real.pi / 2) * |z.im| =
      (k : ℝ) * |z.im| + Real.pi * |z.im| / 2 by ring, Real.exp_add, ← mul_assoc]
    exact hh.trans (by gcongr)
  have hphase : ((Real.log u.1 : ℂ) * z + (τ.1 : ℂ) * z ^ 2 / 2).re =
      Real.log u.1 * A + τ.1 * (A ^ 2 - z.im ^ 2) / 2 := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero,
      pow_two z, Complex.mul_re, hz]
    ring
  have hlin : P * |z.im| ≤ τ.1 / 4 * z.im ^ 2 + P ^ 2 / τ.1 := by
    apply le_of_mul_le_mul_left ?_ hτ
    rw [mul_add, mul_div_cancel₀ _ hτ.ne']
    have hh := sq_nonneg (τ.1 * |z.im| - 2 * P)
    simp only [sub_sq, mul_pow, sq_abs] at hh
    nlinarith only [hh]
  rw [hfactor, norm_mul (F v), norm_mul ((Complex.Gamma z)⁻¹ ^ (N + 1)),
    norm_pow, Complex.norm_exp, hphase]
  calc
    _ ≤ max E 0 * (C ^ (N + 1) * Real.exp (P * |z.im|) *
          Real.exp (Real.log u.1 * A + τ.1 * (A ^ 2 - z.im ^ 2) / 2)) := by
      gcongr
      exact (hE v hv).trans (le_max_left _ _)
    _ = max E 0 * C ^ (N + 1) *
        Real.exp (P * |z.im| + (Real.log u.1 * A + τ.1 * (A ^ 2 - z.im ^ 2) / 2)) := by
      rw [Real.exp_add (P * |z.im|)]
      ring
    _ ≤ max E 0 * C ^ (N + 1) * Real.exp (J + -(τ.1 / 4) * z.im ^ 2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      dsimp only [J]
      linarith only [hlin]
    _ = _ := by rw [Real.exp_add]; unfold D; ring

private theorem bcf_chart_parameter_le_height (θ : Ici (1 : ℝ)) :
    ∃ J ≥ 0, ∀ r : ℝ, |r| ≤ |(bcfSteepChart θ r).im| + J := by
  have hθ : 1 ≤ θ.1 := θ.2
  let h := Real.sqrt (θ.1 / 2 - 1 / 16)
  let j := h + θ.1 * (Real.pi / 2 - Real.arcsin (h / θ.1))
  refine ⟨max h |j|, (Real.sqrt_nonneg _).trans (le_max_left _ _), fun r => ?_⟩
  by_cases hh : |r| ≤ h
  · linarith only [hh, le_max_left h |j|, abs_nonneg (bcfSteepChart θ r).im]
  by_cases hj : |r| ≤ j
  · linarith only [hj, le_abs_self j, le_max_right h |j|, abs_nonneg (bcfSteepChart θ r).im]
  have hy : |(bcfSteepChart θ r).im| = θ.1 + |r| - j := by
    have hh' : ¬ |r| ≤ Real.sqrt (θ.1 / 2 - 1 / 16) := hh
    have hj' := hj
    dsimp only [j, h] at hj'
    simp only [bcfSteepChart, ite_eq_right hh', ite_eq_right hj', Complex.add_im,
      Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add, abs_mul]
    rw [show |(if r < 0 then -1 else 1 : ℝ)| = 1 by split_ifs <;> norm_num, one_mul,
      abs_of_nonneg (by linarith only [hθ, lt_of_not_ge hj'])]
  rw [hy]
  linarith only [hθ, le_abs_self j, le_max_right h |j|]

private theorem bcf_cutoff_ray_bounds (θ : Ici (1 : ℝ)) {a y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hy : θ.1 ≤ |y|) :
    let k := Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8)
    1 - k * |y| ≤ (bcfCutoffHomotopy θ a y).re ∧
      (bcfCutoffHomotopy θ a y).re ≤ θ.1 - |y| := by
  intro k
  have hθ : 1 ≤ θ.1 := θ.2
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  have hcs : Real.sin (Real.pi / 8) ≤ Real.cos (Real.pi / 8) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
      (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  have hk : 1 ≤ k := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hcs)
  have hc : (bcfSteepContour θ y).re = θ.1 - |y| := by
    have hz : 0 ≤ θ.1 - 1 / 4 := by linarith only [hθ]
    simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, min_eq_right hy, sub_self, Real.sqrt_zero,
      min_eq_left hz, max_eq_left (sub_nonneg.mpr hy), zero_sub, neg_sub]
  have hl : 1 - k * |y| ≤ θ.1 - |y| := by
    linarith only [hθ, mul_le_mul_of_nonneg_right hk (abs_nonneg y)]
  simp only [bcfCutoffHomotopy, hc, Complex.add_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  exact ⟨by nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr hl)],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hl)]⟩

private theorem bcf_row_local_coordinates (θ : Ici (1 : ℝ)) (a r ρ : ℝ) (v : ℂ)
    (hv : ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ) :
    let y := (bcfSteepChart θ r).im
    abs (|v.im| - |y|) ≤ ρ ∧ |v.re - (bcfCutoffHomotopy θ a y).re| ≤ ρ := by
  intro y
  rw [bcf_steep_chart_homotopy_eq_cutoff] at hv
  have hi := (Complex.abs_im_le_norm _).trans hv
  have hr := (Complex.abs_re_le_norm _).trans hv
  simp only [Complex.sub_im, bcfCutoffHomotopy, Complex.add_im, Complex.ofReal_im,
    Complex.mul_I_im, Complex.ofReal_re, zero_add] at hi
  exact ⟨(abs_abs_sub_abs_le_abs_sub _ _).trans hi, by
    simpa only [Complex.sub_re] using hr⟩

private theorem bcf_row_ray_region (θ : Ici (1 : ℝ)) {a r ρ : ℝ} {v : ℂ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hρ : ρ ≤ 1 / 8)
    (hv : ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ)
    (hy : θ.1 + ρ ≤ |v.im|)
    (hL : (Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) + 1) * ρ ≤ |v.im|) :
    1 - (Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) + 1) * |v.im| ≤ v.re ∧
      v.re ≤ θ.1 + 1 - |v.im| := by
  let y := (bcfSteepChart θ r).im
  let k := Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8)
  have hk : 0 ≤ k := by
    apply div_nonneg
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos],
        by linarith only [Real.pi_pos]⟩).le
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith only [Real.pi_pos])
        (by linarith only [Real.pi_pos])).le
  have ⟨hi, hr⟩ := bcf_row_local_coordinates θ a r ρ v hv
  have hiy : θ.1 ≤ |y| := by linarith only [(abs_le.mp hi).2, hy]
  obtain ⟨hlo, hhi⟩ := bcf_cutoff_ray_bounds θ ha hiy
  change 1 - k * |y| ≤ _ at hlo
  have hmul := mul_le_mul_of_nonneg_left
    (show |y| ≤ |v.im| + ρ by linarith only [(abs_le.mp hi).1]) hk
  change (k + 1) * ρ ≤ |v.im| at hL
  exact ⟨by nlinarith only [hlo, hmul, hL, (abs_le.mp hr).1],
    by linarith only [hhi, (abs_le.mp hi).2, (abs_le.mp hr).2, hρ]⟩

private theorem bcf_gaussian_tail_integral (F : ℝ → ℂ) (g : ℝ → ℝ) (b : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) (hF : IntegrableOn F S) (hg : Integrable g)
    (hg₀ : ∀ y, 0 ≤ g y) (hbound : ∀ y ∈ S, ‖F y‖ ≤ g (y + b)) :
    ‖∫ y in S, F y‖ ≤ ∫ y, g y := by
  -- Translate the Gaussian into the vertical parameter, then enlarge the integration set.
  have ht := (measurePreserving_add_right volume b).integrable_comp_of_integrable hg
  have hloc : ∀ᵐ y ∂volume.restrict S, ‖F y‖ ≤ g (y + b) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    exact hbound y hy
  have hn := (norm_integral_le_integral_norm F).trans (integral_mono_ae hF.norm ht.restrict hloc)
  refine hn.trans ?_
  exact (setIntegral_le_integral ht (Eventually.of_forall fun y => hg₀ (y + b))).trans_eq
    (integral_add_right_eq_self g b)

section

/-- BCF `kuineq1`, `eqnest` and Astra §6. The contour kernel has a common
exponential row bound and retains the strip separation from
`bcf_homotopy_kernel_analytic_with_gap` for the same detour height. -/
theorem bcf_homotopy_kernel_row_bound_with_gap (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ)) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 8), ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ a ∈ Icc (0 : ℝ) 1,
        let U := ⋃ r : ℝ, Metric.ball (bcfSteepChartHomotopy θ a r) ρ
        (∀ r r' : ℝ, ∀ v v' : ℂ,
          ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ →
          ‖v' - bcfSteepChartHomotopy θ a r'‖ ≤ ρ →
          ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → ρ ≤ ‖v + s - v'‖) ∧
        ∃ h : ∀ v ∈ U, ∀ v' ∈ U, Integrable (bcfHomotopyIntegrand N τ u θ δ v v'),
          let K := bcfHomotopyKernel N τ u θ δ U h
          ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U) ∧
          (∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
            DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0) ∧
          ∀ (r : ℝ) (v v' : ℂ), v ∈ Metric.ball (bcfSteepChartHomotopy θ a r) ρ →
            v' ∈ U → ‖bcfHomotopyKernel N τ u θ δ U h v v'‖ ≤
              C * Real.exp (-c * |r|) := by
  obtain ⟨δ, hδ, ρ, hρ, hρmax, han⟩ := bcf_homotopy_kernel_analytic_with_gap N τ u θ
  have hτ : 0 < τ.1 := τ.2
  have hθ : 1 ≤ θ.1 := θ.2
  have hδ₀ : 0 < δ := hδ.1
  let A := θ.1 + 1
  let L := Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) + 1
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hθ]
  have hL : 0 ≤ L := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8)
      (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / 8)
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    dsimp only [L]
    positivity
  -- The two exterior estimates use the same enlarged ray inequalities.
  obtain ⟨Yd, _, Dd, hDd, hdet⟩ :=
    bcf_ray_detour_integrand_bound N τ u A A L δ ρ hL hδ.1 hδ.2 hρ
  obtain ⟨Yt, _, Dt, hDt, _, htail⟩ :=
    bcf_ray_vertical_amplitude_bound N τ u A A L hA le_rfl hL
  let Y := max (max Yd Yt) (max (θ.1 + ρ) (L * ρ))
  have hYd' : Yd ≤ Y := (le_max_left _ _).trans (le_max_left _ _)
  have hYt' : Yt ≤ Y := (le_max_right _ _).trans (le_max_left _ _)
  let c := min (τ.1 / 32) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcd : 2 * c ≤ τ.1 / 16 := by linarith only [min_le_left (τ.1 / 32) (1 / 2)]
  have hct : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨J, _, hJr⟩ := bcf_chart_parameter_le_height θ
  obtain ⟨M, hM, hmellin⟩ := bcf_homotopy_integrand_le_amplitude N τ u δ ρ hδ.1 hρ
  -- The bounded-height first entries all lie in one compact set, over the full homotopy.
  let P := (Icc (0 : ℝ) 1 ×ˢ Icc (-(Y + ρ)) (Y + ρ)) ×ˢ Metric.closedBall (0 : ℂ) ρ
  let f (p : (ℝ × ℝ) × ℂ) := bcfCutoffHomotopy θ p.1.1 p.1.2 + p.2
  let B := f '' P
  have hB : IsCompact B := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall 0 ρ)).image (by unfold f bcfCutoffHomotopy bcfSteepContour; fun_prop)
  have hBp (v : ℂ) (hv : v ∈ B) : v.im ≠ 0 ∨ 0 < v.re := by
    obtain ⟨⟨⟨a, y⟩, e⟩, hp, rfl⟩ := hv
    obtain ⟨r, hr⟩ := (bcf_steep_chart_geometry θ).2.1 y
    have he : ‖f ((a, y), e) - bcfSteepChartHomotopy θ a r‖ ≤ ρ := by
      rw [bcf_steep_chart_homotopy_eq_cutoff, hr]
      simpa only [f, add_sub_cancel_left, Metric.mem_closedBall, dist_zero_right] using hp.2
    exact ((han a hp.1.1).1 r _ he).1
  have hnearB (a r : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (v : ℂ)
      (hv : ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ) (hy : |v.im| ≤ Y) : v ∈ B := by
    let y := (bcfSteepChart θ r).im
    let e := v - bcfSteepChartHomotopy θ a r
    have hi := (bcf_row_local_coordinates θ a r ρ v hv).1
    refine ⟨((a, y), e), ⟨⟨ha, abs_le.mp ?_⟩, ?_⟩, ?_⟩
    · change |y| ≤ Y + ρ
      linarith only [(abs_le.mp hi).1, hy]
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    · simp only [f, e, bcf_steep_chart_homotopy_eq_cutoff, y, add_sub_cancel]
  obtain ⟨V, hV⟩ := hB.exists_bound_of_continuousOn continuousOn_id
  let Q := max V 0
  have hQ : 0 ≤ Q := le_max_right _ _
  obtain ⟨Ed, _, hnearDet⟩ :=
    bcf_homotopy_compact_detour_amplitude N τ u hB hBp (A + Q + δ)
  obtain ⟨Et, hEt, _, hnearTail⟩ := bcf_homotopy_compact_vertical_amplitude N τ u hB hBp A
  -- Join the two regimes with a single finite-detour bound and a single Gaussian.
  let D := max Dd (M * Ed * Real.exp (2 * c * Y))
  let E := max Dt (Et * Real.exp (c * Y))
  have hD : 0 ≤ D := hDd.trans (le_max_left _ _)
  have hE : 0 ≤ E := hDt.trans (le_max_left _ _)
  let g (x : ℝ) := M * E * Real.exp (-(τ.1 / 4) * x ^ 2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (div_pos hτ (by norm_num))).const_mul _
  have hg₀ (x : ℝ) : 0 ≤ g x := by dsimp only [g]; positivity
  let G := ∫ x, g x
  have hG : 0 ≤ G := integral_nonneg hg₀
  let BLen := 2 * (A + Q + L + δ + 1)
  have hBLen : 0 ≤ BLen := by
    dsimp only [BLen]
    linarith only [hA, hQ, hL, hδ₀]
  let C₀ := (1 + D * BLen * (1 + c⁻¹) + 2 * G) / ‖(2 * Real.pi * Complex.I : ℂ)‖
  have hnorm : 0 < ‖(2 * Real.pi * Complex.I : ℂ)‖ := by
    rw [norm_pos_iff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨δ, hδ, ρ, hρ, C₀ * Real.exp (c * (J + ρ)), by positivity, c, hc, ?_⟩
  intro a ha U
  obtain ⟨hfirst, hgap, h, hcont, hdiff⟩ := han a ha
  refine ⟨hgap, h, hcont, hdiff, ?_⟩
  intro r v v' hv hv'
  obtain ⟨r', hr'⟩ := mem_iUnion.mp hv'
  have hvr : ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ :=
    (dist_eq_norm v _ ▸ Metric.mem_ball.mp hv).le
  have hvr' : ‖v' - bcfSteepChartHomotopy θ a r'‖ ≤ ρ :=
    (dist_eq_norm v' _ ▸ Metric.mem_ball.mp hr').le
  let R := A - v.re
  let y := |v.im|
  have hy₀ : 0 ≤ y := abs_nonneg _
  have hR : 1 / 2 < R := by dsimp only [R, A]; linarith only [(hfirst r v hvr).2]
  have hv'line : v'.re < A := by dsimp only [A]; linarith only [(hfirst r' v' hvr').2]
  have hstrip (s : ℂ) (hs : 1 / 2 ≤ s.re) (hi : |s.im| ≤ δ) :=
    hgap r r' v v' hvr hvr' s hs hi
  have hfar (hy : Y ≤ y) :
      1 - L * y ≤ v.re ∧ v.re ≤ A - y :=
    bcf_row_ray_region θ ha hρmax hvr
      ((le_max_left _ _).trans ((le_max_right _ _).trans hy))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hy))
  -- Split the original integral into the three detour segments and the two tails.
  obtain ⟨_, hilo, _, _, _, hihi, hsplit⟩ :=
    bcf_homotopy_integral_eq_fixed_detour N τ u θ δ R v v'
      hδ.1 hR hR (by dsimp only [R]; linarith only [hv'line]) hv'line
      (fun s hs hi => norm_pos_iff.mp (hρ.trans_le (hstrip s hs hi)))
  let F (x t : ℝ) :=
    bcfUnparametrizedIntegrand N τ u v v' ((x : ℂ) + (t : ℂ) * Complex.I)
  -- Step 1: bound the finite detour by one exponential times its length.
  let d := D * Real.exp (-(2 * c) * y)
  have hdetour (s : ℂ) (hs : 1 / 2 ≤ s.re) (hsR : s.re ≤ R)
      (hi : |s.im| ≤ δ) (hsM : δ ≤ |s.im| ∨ s.re = 1 / 2) :
      ‖bcfUnparametrizedIntegrand N τ u v v' s‖ ≤ d := by
    have hgapS := hstrip s hs hi
    by_cases hy : Y ≤ y
    · have hb := hdet v v' s (hYd'.trans hy) (hfar hy).1 (hfar hy).2 hs hsR hi hsM hgapS
      simp only [bcfUnparametrizedIntegrand, add_comm s v] at hb ⊢
      exact hb.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hcd hy₀])) (Real.exp_pos _).le hD)
    · have hb := hnearB a r ha v hvr (le_of_not_ge hy)
      have hvQ : ‖v‖ ≤ Q := (hV v hb).trans (le_max_left _ _)
      have hre : |v.re| ≤ Q := (Complex.abs_re_le_norm v).trans hvQ
      have hsn : ‖s‖ ≤ A + Q + δ := by
        conv_lhs => rw [← Complex.re_add_im s]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hs])]
        dsimp only [R] at hsR
        linarith only [hi, hsR, (abs_le.mp hre).1]
      calc
        _ ≤ M * Ed :=
          (hmellin v v' s hsM hgapS).trans
            (mul_le_mul_of_nonneg_left (hnearDet v hb s hsn) hM.le)
        _ = (M * Ed * Real.exp (2 * c * Y)) * Real.exp (-(2 * c) * Y) := by
          rw [mul_assoc (M * Ed), ← Real.exp_add, show 2 * c * Y + -(2 * c) * Y = 0 by ring,
            Real.exp_zero, mul_one]
        _ ≤ d := mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hy)
            (by linarith only [hc]))) (Real.exp_pos _).le hD
  have hhor (t : ℝ) (ht : |t| = δ) : ‖∫ x in (1 / 2 : ℝ)..R, F x t‖ ≤ d * (R - 1 / 2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d) ?_).trans_eq ?_
    · intro x hx
      have hx' := uIoc_subset_uIcc hx
      rw [uIcc_of_le hR.le] at hx'
      exact hdetour _ (by simpa using hx'.1) (by simpa using hx'.2)
        (by simpa using ht.le) (Or.inl (by simpa using ht.ge))
    · rw [abs_of_nonneg (sub_nonneg.mpr hR.le)]
  have hmid : ‖∫ t in (-δ)..δ, F (1 / 2) t‖ ≤ d * (2 * δ) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d) ?_).trans_eq ?_
    · intro t ht
      have ht' := uIoc_subset_uIcc ht
      rw [uIcc_of_le (neg_le_self hδ.1.le)] at ht'
      exact hdetour _ (by simp) (by simpa using hR.le)
        (by simpa using abs_le.mpr ht') (Or.inr (by simp))
    · rw [abs_of_nonneg (by linarith only [hδ.1])]
      ring
  have hlen : 2 * (R - 1 / 2) + 2 * δ ≤ BLen * (1 + y) := by
    have hBly := mul_nonneg hBLen hy₀
    by_cases hy : Y ≤ y
    · dsimp only [R, BLen] at ⊢ hBly
      have hh := mul_nonneg (show 0 ≤ A + Q + δ + 1 by linarith only [hA, hQ, hδ₀]) hy₀
      nlinarith only [(hfar hy).1, hQ, hL, hh]
    · have hb := hnearB a r ha v hvr (le_of_not_ge hy)
      have hvQ : ‖v‖ ≤ Q := (hV v hb).trans (le_max_left _ _)
      have hre := (abs_le.mp ((Complex.abs_re_le_norm v).trans hvQ)).1
      dsimp only [R, BLen] at ⊢ hBly
      nlinarith only [hre, hBly, hL]
  have hfinite : d * (2 * (R - 1 / 2) + 2 * δ) ≤
      D * BLen * (1 + c⁻¹) * Real.exp (-c * y) := by
    have hlin : c * y ≤ Real.exp (c * y) := by linarith only [Real.add_one_le_exp (c * y)]
    have hyexp : y ≤ c⁻¹ * Real.exp (c * y) := by
      rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hlin
    have h1exp := Real.one_le_exp (mul_nonneg hc.le hy₀)
    calc
      _ ≤ d * (BLen * (1 + y)) := mul_le_mul_of_nonneg_left hlen (by dsimp only [d]; positivity)
      _ ≤ d * (BLen * ((1 + c⁻¹) * Real.exp (c * y))) := by
        gcongr
        rw [add_mul, one_mul]
        exact add_le_add h1exp hyexp
      _ = _ := by
        dsimp only [d]
        rw [show -c * y = -(2 * c) * y + c * y by ring, Real.exp_add]
        ring
  -- Step 2: multiply the vertical amplitude by the uniform Mellin and Cauchy bounds.
  have hvert (t : ℝ) (ht : δ ≤ |t|) : ‖F R t‖ ≤ Real.exp (-c * y) * g (t + v.im) := by
    let s : ℂ := (R : ℂ) + (t : ℂ) * Complex.I
    let z := v + s
    have hz : z.re = A := by simp [z, s, R]
    have hzi : z.im = t + v.im := by simp [z, s, add_comm]
    have hs : z - v = s := by simp [z]
    have hgapS : ρ ≤ ‖v + s - v'‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re, hz]
      dsimp only [A]
      linarith only [hρmax, (hfirst r' v' hvr').2]
    have hm := hmellin v v' s (Or.inl (by simpa [s] using ht)) hgapS
    have hamp :
        ‖(Complex.Gamma v / Complex.Gamma (v + s)) ^ (N + 1) *
          Complex.exp ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2))‖ ≤
          Real.exp (-c * y) * (E * Real.exp (-(τ.1 / 4) * (t + v.im) ^ 2)) := by
      by_cases hy : Y ≤ y
      · have hh := htail v z (hYt'.trans hy) (hfar hy).1 (hfar hy).2 hz
        rw [hs, hzi] at hh
        refine hh.trans ?_
        exact mul_le_mul (Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_right hct hy₀]))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      · have hh := hnearTail v (hnearB a r ha v hvr (le_of_not_ge hy)) z hz
        rw [hs, hzi] at hh
        have hEtE : Et ≤ Real.exp (-c * y) * E := by
          calc
            Et = Real.exp (-c * Y) * (Et * Real.exp (c * Y)) := by
              rw [← mul_assoc, mul_comm (Real.exp (-c * Y)) Et, mul_assoc,
                ← Real.exp_add, show -c * Y + c * Y = 0 by ring, Real.exp_zero, mul_one]
            _ ≤ Real.exp (-c * y) * E := mul_le_mul
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hy) (neg_nonpos.mpr hc.le)))
              (le_max_right _ _) (by positivity) (Real.exp_pos _).le
        exact hh.trans ((mul_le_mul_of_nonneg_right hEtE (Real.exp_pos _).le).trans_eq
          (mul_assoc _ _ _))
    calc
      _ ≤ M * (Real.exp (-c * y) * (E * Real.exp (-(τ.1 / 4) * (t + v.im) ^ 2))) :=
        hm.trans (mul_le_mul_of_nonneg_left hamp hM.le)
      _ = _ := by dsimp only [g]; ring
  have htbound (S : Set ℝ) (hS : MeasurableSet S)
      (hFS : IntegrableOn (F R) S) (hδS : ∀ t ∈ S, δ ≤ |t|) :
      ‖∫ t in S, F R t‖ ≤ Real.exp (-c * y) * G := by
    have hb := bcf_gaussian_tail_integral (F R) (fun t => Real.exp (-c * y) * g t) v.im
      hS hFS (hg.const_mul _) (fun t => mul_nonneg (Real.exp_pos _).le (hg₀ t))
      (fun t ht => hvert t (hδS t ht))
    rwa [integral_const_mul] at hb
  have hlow := htbound _ measurableSet_Iic hilo
    (fun t ht => (by linarith only [mem_Iic.mp ht] : δ ≤ -t).trans (neg_le_abs _))
  have hupp := htbound _ measurableSet_Ioi hihi (fun t ht => (mem_Ioi.mp ht).le.trans (le_abs_self _))
  -- Restore the orientations and normalization, then convert height decay to chart decay.
  change ‖∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t‖ ≤ _
  rw [hsplit, norm_div]
  change ‖Complex.I * (∫ t in Iic (-δ), F R t) - (∫ x in (1 / 2 : ℝ)..R, F x (-δ)) +
      Complex.I * (∫ t in (-δ)..δ, F (1 / 2) t) + (∫ x in (1 / 2 : ℝ)..R, F x δ) +
      Complex.I * (∫ t in Ioi δ, F R t)‖ / _ ≤ _
  have hsum :
      ‖Complex.I * (∫ t in Iic (-δ), F R t) - (∫ x in (1 / 2 : ℝ)..R, F x (-δ)) +
        Complex.I * (∫ t in (-δ)..δ, F (1 / 2) t) + (∫ x in (1 / 2 : ℝ)..R, F x δ) +
        Complex.I * (∫ t in Ioi δ, F R t)‖ ≤
        d * (2 * (R - 1 / 2) + 2 * δ) + 2 * (Real.exp (-c * y) * G) := by
    calc
      _ ≤ ‖Complex.I * (∫ t in Iic (-δ), F R t)‖ + ‖∫ x in (1 / 2 : ℝ)..R, F x (-δ)‖ +
          ‖Complex.I * (∫ t in (-δ)..δ, F (1 / 2) t)‖ + ‖∫ x in (1 / 2 : ℝ)..R, F x δ‖ +
          ‖Complex.I * (∫ t in Ioi δ, F R t)‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := by
        simp only [norm_mul, Complex.norm_I, one_mul]
        linarith only [hlow, hupp, hmid, hhor (-δ) (by rw [abs_neg, abs_of_pos hδ.1]),
          hhor δ (abs_of_pos hδ.1)]
  have hchart : |r| ≤ y + (J + ρ) := by
    have hi := (bcf_row_local_coordinates θ a r ρ v hvr).1
    linarith only [hJr r, (abs_le.mp hi).1]
  calc
    _ ≤ C₀ * Real.exp (-c * y) := by
      dsimp only [C₀]
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hnorm.le
      calc
        _ ≤ D * BLen * (1 + c⁻¹) * Real.exp (-c * y) + 2 * (Real.exp (-c * y) * G) :=
          hsum.trans (add_le_add hfinite le_rfl)
        _ ≤ _ := by
          rw [add_mul, add_mul, one_mul]
          linarith only [Real.exp_pos (-c * y)]
    _ ≤ C₀ * Real.exp (c * (J + ρ)) * Real.exp (-c * |r|) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left hchart hc.le])) hC₀.le

/-- BCF `kuineq1`, `eqnest` and Astra §6. The contour kernel has a common
exponential row bound on a tube around each member of the homotopy. -/
theorem bcf_homotopy_kernel_row_bound (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ)) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 8), ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ a ∈ Icc (0 : ℝ) 1,
        let U := ⋃ r : ℝ, Metric.ball (bcfSteepChartHomotopy θ a r) ρ
        ∃ h : ∀ v ∈ U, ∀ v' ∈ U, Integrable (bcfHomotopyIntegrand N τ u θ δ v v'),
          let K := bcfHomotopyKernel N τ u θ δ U h
          ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U) ∧
          (∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
            DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0) ∧
          ∀ (r : ℝ) (v v' : ℂ), v ∈ Metric.ball (bcfSteepChartHomotopy θ a r) ρ →
            v' ∈ U → ‖bcfHomotopyKernel N τ u θ δ U h v v'‖ ≤
              C * Real.exp (-c * |r|) := by
  obtain ⟨δ, hδ, ρ, hρ, C, hC, c, hc, h⟩ :=
    bcf_homotopy_kernel_row_bound_with_gap N τ u θ
  exact ⟨δ, hδ, ρ, hρ, C, hC, c, hc, fun a ha => (h a ha).2⟩

end

end KPZErgodicity.GridTail
