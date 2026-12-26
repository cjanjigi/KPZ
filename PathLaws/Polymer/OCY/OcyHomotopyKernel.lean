module

public import PathLaws.Polymer.OCY.OcySteepContourCharts
public import PathLaws.Polymer.OCY.OcyOuterHomotopyBounds
public import PathLaws.Polymer.OCY.OcyInnerRightShift
public import PathLaws.Polymer.OCY.OcyQDetourShift
public import PathLaws.Polymer.OCY.OcyOuterKernelAnalytic

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

/-- The two parametrizations of the homotopy agree at the same height, by
`bcf_steep_chart_geometry` and the contour formula in BCF `CaCsdef`. -/
theorem bcf_steep_chart_homotopy_eq_cutoff (θ : Ici (1 : ℝ)) (a r : ℝ) :
    bcfSteepChartHomotopy θ a r = bcfCutoffHomotopy θ a (bcfSteepChart θ r).im := by
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hw := (bcf_steep_chart_geometry θ).1 r
  have habs : |(bcfSteepChart θ r).im / Real.sin (Real.pi / 8)| =
      |(bcfSteepChart θ r).im| / Real.sin (Real.pi / 8) := by
    rw [abs_div, abs_of_pos hs]
  apply Complex.ext <;> simp only [bcfSteepChartHomotopy, bcfCutoffHomotopy, bcfOcyContour,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, mul_one, habs]
  · rw [← hw]
    ring
  · field_simp
    ring

/-- The chart transfer of the uniform Cauchy gap from
`bcf_open_homotopy_uniform_gap` is a derived step of the approved Astra §6 route. -/
theorem bcf_chart_homotopy_uniform_gap (θ : Ici (1 : ℝ)) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ ∃ ρ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ r r' : ℝ, ∀ v v' : ℂ,
      ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ →
      ‖v' - bcfSteepChartHomotopy θ a r'‖ ≤ ρ →
      (v.im ≠ 0 ∨ 0 < v.re) ∧
      ∀ s : ℂ, ((bcfSteepChartHomotopy θ a r + s).re = θ.1 + 1 ∨
        (1 / 2 ≤ s.re ∧ |s.im| ≤ δ)) → ρ ≤ ‖v + s - v'‖ := by
  obtain ⟨δ, hδ, hδmax, ρ, hρ, hgap⟩ := bcf_open_homotopy_uniform_gap θ
  refine ⟨δ, hδ, hδmax, ρ, hρ, ?_⟩
  intro a ha r r' v v' hv hv'
  rw [bcf_steep_chart_homotopy_eq_cutoff] at hv hv' ⊢
  exact hgap a ha (bcfSteepChart θ r).im (bcfSteepChart θ r').im v v' hv hv'


/-- The five-piece contour of BCF `CaCsdef` and the line and residue geometry of
`eq5.11` motivate this derived pole-free local right shift in the approved Astra §6 route.
The proof uses `bcf_mellinBarnes_integral_segments` and `bcf_detour_right_shift`. -/
theorem bcf_homotopy_integral_eq_fixed_detour (N : ℕ) (τ u : PositiveTime)
    (θ : Ici (1 : ℝ)) (δ R : ℝ) (v v' : ℂ) (hδ : 0 < δ)
    (hR : 1 / 2 < R) (hA : 1 / 2 < θ.1 + 1 - v.re)
    (hline : v'.re < v.re + R) (hcommon : v'.re < θ.1 + 1)
    (hstrip : ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → v + s - v' ≠ 0) :
    let F (x y : ℝ) :=
      bcfUnparametrizedIntegrand N τ u v v' ((x : ℂ) + (y : ℂ) * Complex.I)
    Integrable (bcfHomotopyIntegrand N τ u θ δ v v') ∧
      IntegrableOn (F R) (Iic (-δ)) ∧
      IntervalIntegrable (fun x => F x (-δ)) volume (1 / 2) R ∧
      IntervalIntegrable (F (1 / 2)) volume (-δ) δ ∧
      IntervalIntegrable (fun x => F x δ) volume (1 / 2) R ∧
      IntegrableOn (F R) (Ioi δ) ∧
      (∫ t, bcfHomotopyIntegrand N τ u θ δ v v' t) =
        (Complex.I * (∫ y in Iic (-δ), F R y) - (∫ x in (1 / 2 : ℝ)..R, F x (-δ)) +
          Complex.I * (∫ y in (-δ)..δ, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..R, F x δ) +
          Complex.I * (∫ y in Ioi δ, F R y)) / (2 * Real.pi * Complex.I) := by
  intro F
  let A := θ.1 + 1 - v.re
  let D (r : ℝ) :=
    Complex.I * (∫ y in Iic (-δ), F r y) - (∫ x in (1 / 2 : ℝ)..r, F x (-δ)) +
      Complex.I * (∫ y in (-δ)..δ, F (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..r, F x δ) +
      Complex.I * (∫ y in Ioi δ, F r y)
  -- Both candidate right edges are beyond the Cauchy pole.
  have hmin : 0 < v.re + min R A - v'.re := by
    rcases le_total R A with h | h
    · rw [min_eq_left h]
      linarith only [hline]
    · rw [min_eq_right h]
      dsimp only [A]
      linarith only [hcommon]
  have hδstrip (s : ℂ) (hs : s.re ∈ Icc (1 / 2) (max R A))
      (hi : s.im ∈ Icc (-δ) δ) : v + s - v' ≠ 0 :=
    hstrip s hs.1 (abs_le.mpr hi)
  -- Shift between the two edges in their increasing order.
  have hs := bcf_detour_right_shift N τ u v v' (min R A) (max R A) δ
    (le_min hR.le hA.le) ((min_le_left _ _).trans (le_max_left _ _)) hδ hmin hδstrip
  have hRint := hs.1 R ⟨min_le_left _ _, le_max_left _ _⟩
  have hAint := hs.1 A ⟨min_le_right _ _, le_max_right _ _⟩
  have heq : D A = D R := by
    have h := hs.2
    change D (max R A) = D (min R A) at h
    rcases le_total R A with hl | hr
    · rwa [max_eq_right hl, min_eq_left hl] at h
    · rw [max_eq_left hr, min_eq_right hr] at h
      exact h.symm
  -- Pull the five pieces back to the real parameter of the Mellin–Barnes chart.
  obtain ⟨hi, hsum⟩ := bcf_mellinBarnes_integral_segments
    (bcfUnparametrizedIntegrand N τ u v v') A δ hA hδ
    hAint.1 hAint.2.2.2.2 hAint.2.1.symm (by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using hAint.2.2.1) hAint.2.2.2.1
  refine ⟨hi.div_const _, hRint.1, hRint.2.1, hRint.2.2.1,
    hRint.2.2.2.1, hRint.2.2.2.2, ?_⟩
  change (∫ t, bcfUnparametrizedIntegrand N τ u v v' (mellinBarnesLine A δ t).1 *
    (mellinBarnesLine A δ t).2 / (2 * Real.pi * Complex.I)) =
    D R / (2 * Real.pi * Complex.I)
  rw [integral_div, ← heq, hsum]
  simp only [D, F, intervalIntegral.integral_symm (a := A) (b := (1 / 2 : ℝ))]
  ring

private theorem bcf_chart_homotopy_re_le (θ : Ici (1 : ℝ)) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    (bcfSteepChartHomotopy θ a r).re ≤ θ.1 := by
  rw [bcf_steep_chart_homotopy_eq_cutoff]
  let y := (bcfSteepChart θ r).im
  have hφ : Real.pi / 8 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  have hL := div_nonneg (Real.cos_pos_of_mem_Ioo hφ).le hsin.le
  have hl : 1 - Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) * |y| ≤ θ.1 := by
    have hθ : 1 ≤ θ.1 := θ.2
    linarith only [hθ, mul_nonneg hL (abs_nonneg y)]
  have hr : (bcfSteepContour θ y).re ≤ θ.1 := by
    simp only [bcfSteepContour, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    linarith only [min_le_right (Real.sqrt (θ.1 ^ 2 - min |y| θ.1 ^ 2)) (θ.1 - 1 / 4),
      le_max_right (|y| - θ.1) (0 : ℝ)]
  simp only [bcfCutoffHomotopy, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left hr ha.1]

private theorem bcf_homotopy_Gamma_differentiable {z : ℂ}
    (hz : z.im ≠ 0 ∨ 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  rw [hn, Complex.neg_im, Complex.natCast_im, neg_zero, Complex.neg_re,
    Complex.natCast_re] at hz
  exact hz.elim (fun hi => hi rfl) (fun hr => (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hr)

private theorem bcf_homotopy_sin_ne_zero {s : ℂ}
    (hs : s.im ≠ 0 ∨ s.re = 1 / 2) : Complex.sin (Real.pi * s) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  rcases hs with hi | hr
  · have he := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.intCast_im, mul_zero] at he
    exact hi ((mul_eq_zero.mp he).resolve_left Real.pi_ne_zero)
  · have he := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.intCast_im, mul_zero, Complex.intCast_re, hr] at he
    have hk' : (k : ℝ) = 1 / 2 :=
      (mul_left_cancel₀ Real.pi_ne_zero (he.trans (mul_comm _ _))).symm
    have hzero : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by rw [hk']; norm_num)
    have hone : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by rw [hk']; norm_num)
    omega

private theorem bcf_homotopy_piece_continuous (N : ℕ) (τ u : PositiveTime)
    {B : Set (ℂ × ℂ)} {S : Set ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hΓ : ∀ q ∈ B, q.1.im ≠ 0 ∨ 0 < q.1.re)
    (hs : ∀ y ∈ S, Complex.sin (Real.pi * γ y) ≠ 0)
    (hden : ∀ q ∈ B, ∀ y ∈ S, q.1 + γ y - q.2 ≠ 0) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ =>
      bcfUnparametrizedIntegrand N τ u q.1.1 q.1.2 (γ q.2)) (B ×ˢ S) := by
  intro q hq
  have hMellin (s : ℂ) :
      Complex.Gamma (-s) * Complex.Gamma (1 + s) =
        -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
    rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg, div_neg,
      neg_div]
  -- Reflection and the entire reciprocal Gamma remove the spurious Gamma poles.
  have hnum : ContinuousAt (fun p : (ℂ × ℂ) × ℝ => Complex.Gamma p.1.1) q :=
    (bcf_homotopy_Gamma_differentiable (hΓ q.1 hq.1)).continuousAt.comp'
      (f := fun p : (ℂ × ℂ) × ℝ => p.1.1) (by fun_prop)
  have hinv := (Complex.differentiable_one_div_Gamma.continuous.comp
    ((hγ.comp continuous_snd).add (continuous_fst.comp continuous_fst))).continuousAt (x := q)
  have hmellin : ContinuousAt (fun p : (ℂ × ℂ) × ℝ =>
      -(Real.pi : ℂ) / Complex.sin (Real.pi * γ p.2)) q :=
    continuousAt_const.div (by fun_prop) (hs q.2 hq.2)
  have hexp : ContinuousAt (fun p : (ℂ × ℂ) × ℝ =>
      Complex.exp ((Real.log u.1 : ℂ) * γ p.2 +
        (τ.1 : ℂ) * (p.1.1 * γ p.2 + γ p.2 ^ 2 / 2))) q := by fun_prop
  have hd : ContinuousAt (fun p : (ℂ × ℂ) × ℝ => p.1.1 + γ p.2 - p.1.2) q := by fun_prop
  have hc := (((hmellin.mul ((hnum.mul hinv).pow (N + 1))).mul hexp).div hd
    (hden q.1 hq.1 q.2 hq.2)).continuousWithinAt (s := B ×ˢ S)
  simpa only [bcfUnparametrizedIntegrand, hMellin, div_eq_mul_inv, Pi.mul_def, Pi.pow_def,
    Pi.inv_def, Pi.add_apply, Function.comp_def] using hc

private theorem bcf_homotopy_piece_slice (N : ℕ) (τ u : PositiveTime)
    (p d : ℂ × ℂ) (s : ℂ) (z : ℂ)
    (hΓ : (p.1 + z * d.1).im ≠ 0 ∨ 0 < (p.1 + z * d.1).re)
    (hd : p.1 + z * d.1 + s - (p.2 + z * d.2) ≠ 0) :
    DifferentiableAt ℂ (fun t : ℂ =>
      bcfUnparametrizedIntegrand N τ u (p.1 + t * d.1) (p.2 + t * d.2) s) z := by
  -- With s fixed, the Mellin factor is constant along the slice.
  have hv : Differentiable ℂ (fun t : ℂ => p.1 + t * d.1) := by fun_prop
  have hnum := (bcf_homotopy_Gamma_differentiable hΓ).comp z (hv z)
  have hinv := Complex.differentiable_one_div_Gamma.comp (hv.const_add s)
  have hexp : DifferentiableAt ℂ (fun t : ℂ =>
    Complex.exp ((Real.log u.1 : ℂ) * s +
      (τ.1 : ℂ) * ((p.1 + t * d.1) * s + s ^ 2 / 2))) z := by fun_prop
  have hden : DifferentiableAt ℂ (fun t : ℂ =>
      p.1 + t * d.1 + s - (p.2 + t * d.2)) z := by fun_prop
  have h := ((((hnum.mul (hinv z)).pow (N + 1)).const_mul
    (Complex.Gamma (-s) * Complex.Gamma (1 + s))).mul hexp).div hden hd
  simpa only [bcfUnparametrizedIntegrand, div_eq_mul_inv, Pi.mul_def, Pi.pow_def, Pi.inv_def,
    Function.comp_def] using h

private theorem bcf_homotopy_piece_integral_continuous
    {F : (ℂ × ℂ) → ℝ → ℂ} {W : Set (ℂ × ℂ)} {S : Set ℝ} (hS : MeasurableSet S)
    (hF : ContinuousOn (Function.uncurry F) (W ×ˢ S))
    {g : ℝ → ℝ} (hg : IntegrableOn g S)
    (hbound : ∀ q ∈ W, ∀ y ∈ S, ‖F q y‖ ≤ g y) :
    (∀ q ∈ W, IntegrableOn (F q) S) ∧
      ContinuousOn (fun q => ∫ y in S, F q y) W := by
  -- Restrict Lebesgue measure to this piece and apply dominated convergence.
  have hm (q : ℂ × ℂ) (hq : q ∈ W) : AEStronglyMeasurable (F q) (volume.restrict S) :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hq, hy⟩)).aestronglyMeasurable hS
  have hb (q : ℂ × ℂ) (hq : q ∈ W) : ∀ᵐ y ∂volume.restrict S, ‖F q y‖ ≤ g y := by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with y hy
    exact hbound q hq y hy
  refine ⟨fun q hq => hg.mono' (hm q hq) (hb q hq),
    continuousOn_of_dominated hm hb hg ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) hS] with y hy
  exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun q hq => ⟨hq, hy⟩)

private theorem bcf_homotopy_finite_piece (N : ℕ) (τ u : PositiveTime)
    {B W : Set (ℂ × ℂ)} (hB : IsCompact B) (hWB : W ⊆ B)
    (p : ℂ × ℂ) (hp : p ∈ B) (γ : ℝ → ℂ) (a b : ℝ) (hγ : Continuous γ)
    (hΓ : ∀ q ∈ B, q.1.im ≠ 0 ∨ 0 < q.1.re)
    (hs : ∀ y ∈ uIcc a b, Complex.sin (Real.pi * γ y) ≠ 0)
    (hden : ∀ q ∈ B, ∀ y ∈ uIcc a b, q.1 + γ y - q.2 ≠ 0) :
    let F (q : ℂ × ℂ) (y : ℝ) := bcfUnparametrizedIntegrand N τ u q.1 q.2 (γ y)
    (∀ q ∈ B, IntervalIntegrable (F q) volume a b) ∧
      ContinuousOn (fun q => ∫ y in a..b, F q y) W ∧
      ∀ d : ℂ × ℂ, DifferentiableAt ℂ
        (fun z : ℂ => ∫ y in a..b, F (p.1 + z * d.1, p.2 + z * d.2) y) 0 := by
  intro F
  have hF : ContinuousOn (Function.uncurry F) (B ×ˢ uIcc a b) :=
    bcf_homotopy_piece_continuous N τ u γ hγ hΓ hs hden
  -- Compactness provides one bound for joint continuity on the finite segment.
  obtain ⟨M, hM⟩ := (hB.prod isCompact_uIcc).exists_bound_of_continuousOn hF
  have hC := bcf_homotopy_piece_integral_continuous (F := F) measurableSet_uIoc
    (hF.mono (prod_mono hWB uIoc_subset_uIcc))
    (intervalIntegrable_iff.mp (intervalIntegrable_const (c := M)))
    (fun q hq y hy => hM (q, y) ⟨hWB hq, uIoc_subset_uIcc hy⟩)
  refine ⟨fun q hq => ?_, ?_, fun d => ?_⟩
  · exact (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hq, hy⟩)).intervalIntegrable
  · simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hC.2.const_smul _
  -- Apply the established finite-segment Morera argument to the affine slice.
  obtain ⟨V, hV, h0, _, han⟩ :=
    bcf_finite_inner_segment_analytic N τ u p.1 p.2 d.1 d.2 1 γ a b hγ (hΓ p hp) hs (hden p hp)
  simpa only [F, bcfUnparametrizedIntegrand, mul_one] using (han 0 h0).differentiableAt

private theorem bcf_homotopy_dominated_slice (N : ℕ) (τ u : PositiveTime)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (p d : ℂ × ℂ) (hp : p ∈ W)
    (γ : ℝ → ℂ) {S : Set ℝ} (hS : MeasurableSet S)
    (hΓ : ∀ q ∈ W, q.1.im ≠ 0 ∨ 0 < q.1.re)
    (hden : ∀ q ∈ W, ∀ y ∈ S, q.1 + γ y - q.2 ≠ 0)
    {g : ℝ → ℝ} (hg : IntegrableOn g S) :
    let F (q : ℂ × ℂ) (y : ℝ) := bcfUnparametrizedIntegrand N τ u q.1 q.2 (γ y)
    ContinuousOn (Function.uncurry F) (W ×ˢ S) →
    (∀ q ∈ W, ∀ y ∈ S, ‖F q y‖ ≤ g y) →
    DifferentiableAt ℂ
      (fun z : ℂ => ∫ y in S, F (p.1 + z * d.1, p.2 + z * d.2) y) 0 := by
  intro F hF hbound
  -- Pull the fixed piece back along the affine slice and apply dominated Morera.
  let P (z : ℂ) := (p.1 + z * d.1, p.2 + z * d.2)
  have hP : Continuous P := by unfold P; fun_prop
  let V := P ⁻¹' W
  have h0V : (0 : ℂ) ∈ V := by change P 0 ∈ W; simpa [P] using hp
  have hFV : ContinuousOn (Function.uncurry (fun z => F (P z))) (V ×ˢ S) :=
    hF.comp ((hP.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨hq.1, hq.2⟩)
  have hd (y : ℝ) (hy : y ∈ S) : DifferentiableOn ℂ (fun z => F (P z) y) V := by
    intro z hz
    have hzW : P z ∈ W := hz
    exact (bcf_homotopy_piece_slice N τ u p d (γ y) z (hΓ (P z) hzW)
      (hden (P z) hzW y hy)).differentiableWithinAt
  have hm := analyticOnNhd_setIntegral_of_dominated_inner (fun z => F (P z))
    (hW.preimage hP) hS hFV hd g hg (fun z hz y hy => hbound (P z) hz y hy)
  exact (hm.2 0 h0V).differentiableAt

private theorem bcf_homotopy_vertical_piece (N : ℕ) (τ u : PositiveTime)
    {B W : Set (ℂ × ℂ)} (hB : IsCompact B) (hW : IsOpen W) (hWB : W ⊆ B)
    (p : ℂ × ℂ) (hp : p ∈ W) (R δ : ℝ) (hδ : 0 < δ)
    {S : Set ℝ} (hS : IsClosed S) (hyδ : ∀ y ∈ S, δ ≤ |y|)
    (hΓ : ∀ q ∈ B, q.1.im ≠ 0 ∨ 0 < q.1.re)
    (hline : ∀ q ∈ B, q.2.re < q.1.re + R) :
    let F (q : ℂ × ℂ) (y : ℝ) :=
      bcfUnparametrizedIntegrand N τ u q.1 q.2 ((R : ℂ) + y * Complex.I)
    (∀ q ∈ W, IntegrableOn (F q) S) ∧
      ContinuousOn (fun q => ∫ y in S, F q y) W ∧
      ∀ d : ℂ × ℂ, DifferentiableAt ℂ
        (fun z : ℂ => ∫ y in S, F (p.1 + z * d.1, p.2 + z * d.2) y) 0 := by
  intro F
  let γ (y : ℝ) : ℂ := (R : ℂ) + y * Complex.I
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hs (y : ℝ) (hy : y ∈ S) : Complex.sin (Real.pi * γ y) ≠ 0 := by
    apply bcf_homotopy_sin_ne_zero
    left
    simpa [γ] using abs_pos.mp (hδ.trans_le (hyδ y hy))
  have hden (q : ℂ × ℂ) (hq : q ∈ B) (y : ℝ) : q.1 + γ y - q.2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [γ, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero, Complex.zero_re] at he
    linarith only [he, hline q hq]
  have hF : ContinuousOn (Function.uncurry F) (B ×ˢ S) :=
    bcf_homotopy_piece_continuous N τ u γ hγ hΓ hs (fun q hq y _ => hden q hq y)
  -- Compactness bounds the outer coordinates and the numerator Gamma.
  obtain ⟨M₀, hM₀⟩ := hB.exists_bound_of_continuousOn continuousOn_id
  have hGc : ContinuousOn (fun q : ℂ × ℂ => Complex.Gamma q.1) B :=
    fun q hq => ((bcf_homotopy_Gamma_differentiable (hΓ q hq)).continuousAt.comp'
      continuous_fst.continuousAt).continuousWithinAt
  obtain ⟨G₀, hG₀⟩ := hB.exists_bound_of_continuousOn hGc
  let M := max 0 M₀
  let Y := 1 + 2 * M
  have hM : 0 ≤ M := le_max_left _ _
  have hb (q : ℂ × ℂ) (hq : q ∈ B) : ‖q‖ ≤ M := (hM₀ q hq).trans (le_max_right _ _)
  obtain ⟨D, hD, hi, htail⟩ := bcf_vertical_inner_tail_uniform N τ u (-M) M R M (max 0 G₀)
    hM (le_max_left _ _)
  have hfar (q : ℂ × ℂ) (hq : q ∈ B) (y : ℝ) (hy : Y ≤ |y|) :
      ‖F q y‖ ≤ D * Real.exp (-(τ.1 / 4) * y ^ 2) := by
    have hq₁ : ‖q.1‖ ≤ M := (le_max_left _ _ : ‖q.1‖ ≤ ‖q‖).trans (hb q hq)
    have hq₂ : ‖q.2‖ ≤ M := (le_max_right _ _ : ‖q.2‖ ≤ ‖q‖).trans (hb q hq)
    exact htail q.1 q.2 y (abs_le.mp ((Complex.abs_re_le_norm _).trans hq₁))
      ((Complex.abs_im_le_norm _).trans hq₁) ((Complex.abs_im_le_norm _).trans hq₂)
      ((hG₀ q hq).trans (le_max_right _ _)) hy
  -- Use a constant on the compact remainder and the Gaussian on the far ends.
  obtain ⟨C, hC⟩ := (hB.prod ((isCompact_Icc (a := -Y) (b := Y)).inter_right hS)).exists_bound_of_continuousOn
    (hF.mono (prod_mono Subset.rfl inter_subset_right))
  let g (y : ℝ) := (Icc (-Y) Y).indicator (fun _ => max 0 C) y +
    D * Real.exp (-(τ.1 / 4) * y ^ 2)
  have hi₀ : IntegrableOn (fun _ : ℝ => max 0 C) (Icc (-Y) Y) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hg : IntegrableOn g S := ((hi₀.integrable_indicator measurableSet_Icc).add hi).restrict
  have hbound (q : ℂ × ℂ) (hq : q ∈ B) (y : ℝ) (hy : y ∈ S) : ‖F q y‖ ≤ g y := by
    by_cases hy' : y ∈ Icc (-Y) Y
    · dsimp only [g]
      rw [indicator_of_mem hy']
      exact ((hC (q, y) ⟨hq, hy', hy⟩).trans (le_max_right _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg hD (Real.exp_pos _).le))
    · dsimp only [g]
      rw [indicator_of_notMem hy', zero_add]
      exact hfar q hq y (le_of_lt (lt_of_not_ge (fun h => hy' (abs_le.mp h))))
  have hFW := hF.mono (prod_mono hWB Subset.rfl)
  have hC := bcf_homotopy_piece_integral_continuous hS.measurableSet hFW hg
    (fun q hq => hbound q (hWB hq))
  refine ⟨hC.1, hC.2, fun d => ?_⟩
  exact (bcf_homotopy_dominated_slice N τ u hW p d hp γ hS.measurableSet
    (fun q hq => hΓ q (hWB hq)) (fun q hq y _ => hden q (hWB hq) y) hg hFW
    (fun q hq => hbound q (hWB hq)))

private theorem bcf_homotopy_fixed_detour (N : ℕ) (τ u : PositiveTime)
    {B W : Set (ℂ × ℂ)} (hB : IsCompact B) (hW : IsOpen W) (hWB : W ⊆ B)
    (p : ℂ × ℂ) (hp : p ∈ W) (R δ : ℝ) (hR : 1 / 2 ≤ R) (hδ : 0 < δ)
    (hΓ : ∀ q ∈ B, q.1.im ≠ 0 ∨ 0 < q.1.re)
    (hline : ∀ q ∈ B, q.2.re < q.1.re + R)
    (hstrip : ∀ q ∈ B, ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → q.1 + s - q.2 ≠ 0) :
    let F (q : ℂ × ℂ) (x y : ℝ) :=
      bcfUnparametrizedIntegrand N τ u q.1 q.2 ((x : ℂ) + (y : ℂ) * Complex.I)
    let D (q : ℂ × ℂ) :=
      (Complex.I * (∫ y in Iic (-δ), F q R y) - (∫ x in (1 / 2 : ℝ)..R, F q x (-δ)) +
        Complex.I * (∫ y in (-δ)..δ, F q (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..R, F q x δ) +
        Complex.I * (∫ y in Ioi δ, F q R y)) / (2 * Real.pi * Complex.I)
    ContinuousOn D W ∧ ∀ d : ℂ × ℂ,
        DifferentiableAt ℂ (fun z : ℂ => D (p.1 + z * d.1, p.2 + z * d.2)) 0 := by
  intro F D
  -- The vertical tails share the fixed right edge and the same positive real gap.
  have hlo := bcf_homotopy_vertical_piece N τ u hB hW hWB p hp R δ hδ (S := Iic (-δ)) isClosed_Iic
    (fun y hy => (by linarith only [mem_Iic.mp hy] : δ ≤ -y).trans (neg_le_abs y)) hΓ hline
  have hhi := bcf_homotopy_vertical_piece N τ u hB hW hWB p hp R δ hδ (S := Ici δ) isClosed_Ici
    (fun y hy => (mem_Ici.mp hy).trans (le_abs_self y)) hΓ hline
  -- Both horizontal connectors have nonzero imaginary part.
  have hhor (y : ℝ) (hy : |y| = δ) :=
    bcf_homotopy_finite_piece N τ u hB hWB p (hWB hp)
      (fun x : ℝ => (x : ℂ) + y * Complex.I) (1 / 2) R (by fun_prop) hΓ
      (fun x _ => bcf_homotopy_sin_ne_zero (Or.inl (by
        simpa using abs_pos.mp (hy ▸ hδ))))
      (fun q hq x hx => hstrip q hq _
        (by simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero] using (uIcc_of_le hR ▸ hx).1) (by simpa using hy.le))
  have hb := hhor (-δ) (by rw [abs_neg, abs_of_pos hδ])
  have ht := hhor δ (abs_of_pos hδ)
  -- The middle vertical segment lies at real part 1/2, between adjacent poles.
  have hm := bcf_homotopy_finite_piece N τ u hB hWB p (hWB hp)
    (fun y : ℝ => ((1 / 2 : ℝ) : ℂ) + y * Complex.I) (-δ) δ (by fun_prop) hΓ
    (fun y _ => bcf_homotopy_sin_ne_zero (Or.inr (by simp)))
    (fun q hq y hy => hstrip q hq _ (by simp)
      (by
        rw [uIcc_of_le (neg_le_self hδ.le)] at hy
        simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
          Complex.ofReal_re, zero_add] using abs_le.mpr hy))
  -- Restore the orientation and the normalization of the five-piece integral.
  simp_rw [D, F, ← integral_Ici_eq_integral_Ioi]
  refine ⟨(((((hlo.2.1.const_mul Complex.I).sub hb.2.1).add
    (hm.2.1.const_mul Complex.I)).add ht.2.1).add
    (hhi.2.1.const_mul Complex.I)).div_const _, fun d => ?_⟩
  exact (((((hlo.2.2 d).const_mul Complex.I).sub (hb.2.2 d)).add
    ((hm.2.2 d).const_mul Complex.I)).add (ht.2.2 d)).add
    ((hhi.2.2 d).const_mul Complex.I) |>.div_const _

/-- BCF `TWprop1` and Astra §6. The analytic kernel uses the detour height
and tube of `bcf_chart_homotopy_uniform_gap`, with the finite-strip Cauchy gap
and first-entry bounds valid up to the tube boundary. -/
theorem bcf_homotopy_kernel_analytic_with_gap (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ)) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 8), ∃ ρ > (0 : ℝ),
      ρ ≤ 1 / 8 ∧
      ∀ a ∈ Icc (0 : ℝ) 1,
        let U := ⋃ r : ℝ, Metric.ball (bcfSteepChartHomotopy θ a r) ρ
        (∀ r : ℝ, ∀ v : ℂ, ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ →
          (v.im ≠ 0 ∨ 0 < v.re) ∧ v.re ≤ θ.1 + 1 / 8) ∧
        (∀ r r' : ℝ, ∀ v v' : ℂ,
          ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ →
          ‖v' - bcfSteepChartHomotopy θ a r'‖ ≤ ρ →
          ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → ρ ≤ ‖v + s - v'‖) ∧
        ∃ h : ∀ v ∈ U, ∀ v' ∈ U, Integrable (bcfHomotopyIntegrand N τ u θ δ v v'),
          let K := bcfHomotopyKernel N τ u θ δ U h
          ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U) ∧
          ∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
            DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0 := by
  obtain ⟨δ, hδ, hδmax, η, hη, hgap⟩ := bcf_chart_homotopy_uniform_gap θ
  let ρ := min η (1 / 8)
  have hρ : 0 < ρ := lt_min hη (by norm_num)
  have hρη : ρ ≤ η := min_le_left _ _
  have hρmax : ρ ≤ 1 / 8 := min_le_right _ _
  refine ⟨δ, ⟨hδ, hδmax⟩, ρ, hρ, hρmax, ?_⟩
  intro a ha U
  have hU : IsOpen U := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  -- Retain the gap and first-entry bounds on the closed balls of the smaller tube.
  have hfirst (r : ℝ) (v : ℂ) (hv : ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ) :
      (v.im ≠ 0 ∨ 0 < v.re) ∧ v.re ≤ θ.1 + 1 / 8 := by
    have he := (Complex.re_le_norm _).trans (hv.trans hρmax)
    rw [Complex.sub_re] at he
    exact ⟨(hgap a ha r r v v (hv.trans hρη) (hv.trans hρη)).1,
      by linarith only [he, bcf_chart_homotopy_re_le θ ha r]⟩
  have hstrip (r r' : ℝ) (v v' : ℂ) (hv : ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ)
      (hv' : ‖v' - bcfSteepChartHomotopy θ a r'‖ ≤ ρ) (s : ℂ) (hs : 1 / 2 ≤ s.re)
      (hi : |s.im| ≤ δ) : ρ ≤ ‖v + s - v'‖ :=
    hρη.trans ((hgap a ha r r' v v' (hv.trans hρη) (hv'.trans hρη)).2 s (Or.inr ⟨hs, hi⟩))
  refine ⟨hfirst, hstrip, ?_⟩
  have hclose {v : ℂ} (hv : v ∈ U) : ∃ r, ‖v - bcfSteepChartHomotopy θ a r‖ ≤ ρ := by
    obtain ⟨r, hr⟩ := mem_iUnion.mp hv
    exact ⟨r, (dist_eq_norm v _ ▸ Metric.mem_ball.mp hr).le⟩
  have hsafe (q : ℂ × ℂ) (hq : q ∈ U ×ˢ U) :
      (q.1.im ≠ 0 ∨ 0 < q.1.re) ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → q.1 + s - q.2 ≠ 0 := by
    obtain ⟨r, hr⟩ := hclose hq.1
    obtain ⟨r', hr'⟩ := hclose hq.2
    exact ⟨(hfirst r q.1 hr).1, fun s hs hi =>
      norm_pos_iff.mp (hρ.trans_le (hstrip r r' q.1 q.2 hr hr' s hs hi))⟩
  have hre (v : ℂ) (hv : v ∈ U) : v.re ≤ θ.1 + 1 / 8 := by
    obtain ⟨r, hr⟩ := hclose hv
    exact (hfirst r v hr).2
  -- On the moving detour the right edge has v + s on the common global line.
  have h (v : ℂ) (hv : v ∈ U) (v' : ℂ) (hv' : v' ∈ U) :
      Integrable (bcfHomotopyIntegrand N τ u θ δ v v') := by
    have hR : 1 / 2 < θ.1 + 1 - v.re := by linarith only [hre v hv]
    have hline : v'.re < θ.1 + 1 := by linarith only [hre v' hv']
    exact (bcf_homotopy_integral_eq_fixed_detour N τ u θ δ _ v v' hδ hR hR
      (by linarith only [hline]) hline (hsafe (v, v') ⟨hv, hv'⟩).2).1
  refine ⟨h, ?_⟩
  let K (q : ℂ × ℂ) := bcfHomotopyKernel N τ u θ δ U h q.1 q.2
  have hlocal (p : ℂ × ℂ) (hp : p ∈ U ×ˢ U) :
      ContinuousAt K p ∧ ∀ d : ℂ × ℂ,
        DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1, p.2 + t * d.2)) 0 := by
    -- Freeze the right coordinate of the detour at this pair of outer arguments.
    let R := θ.1 + 1 - p.1.re
    have hR : 1 / 2 < R := by dsimp only [R]; linarith only [hre p.1 hp.1]
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.prod hU) p hp
    let b := min (ε / 2) (1 / 8)
    have hb : 0 < b := lt_min (half_pos hε) (by norm_num)
    let B := Metric.closedBall p b
    let W := Metric.ball p b
    have hWB : W ⊆ B := Metric.ball_subset_closedBall
    have hBU : B ⊆ U ×ˢ U := (Metric.closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hεU
    have hpW : p ∈ W := Metric.mem_ball_self hb
    have hline (q : ℂ × ℂ) (hq : q ∈ B) : q.2.re < q.1.re + R := by
      have hd := (Metric.mem_closedBall.mp hq).trans (min_le_right (ε / 2) (1 / 8))
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
      have h₁ := (Complex.abs_re_le_norm (q.1 - p.1)).trans
        ((le_max_left _ _).trans hd)
      rw [Complex.sub_re] at h₁
      dsimp only [R]
      linarith only [hre q.2 (hBU hq).2, neg_le_of_abs_le h₁]
    let F (q : ℂ × ℂ) (x y : ℝ) :=
      bcfUnparametrizedIntegrand N τ u q.1 q.2 ((x : ℂ) + (y : ℂ) * Complex.I)
    let D (q : ℂ × ℂ) :=
      (Complex.I * (∫ y in Iic (-δ), F q R y) - (∫ x in (1 / 2 : ℝ)..R, F q x (-δ)) +
        Complex.I * (∫ y in (-δ)..δ, F q (1 / 2) y) + (∫ x in (1 / 2 : ℝ)..R, F q x δ) +
        Complex.I * (∫ y in Ioi δ, F q R y)) / (2 * Real.pi * Complex.I)
    have heq (q : ℂ × ℂ) (hq : q ∈ W) : K q = D q := by
      have hqB := hWB hq
      have hqU := hBU hqB
      have hA : 1 / 2 < θ.1 + 1 - q.1.re := by linarith only [hre q.1 hqU.1]
      have hc : q.2.re < θ.1 + 1 := by linarith only [hre q.2 hqU.2]
      exact (bcf_homotopy_integral_eq_fixed_detour N τ u θ δ R q.1 q.2
        hδ hR hA (hline q hqB) hc (hsafe q hqU).2).2.2.2.2.2.2
    obtain ⟨hcont, hdiff⟩ := bcf_homotopy_fixed_detour N τ u (isCompact_closedBall p b) Metric.isOpen_ball
        hWB p hpW R δ hR.le hδ (fun q hq => (hsafe q (hBU hq)).1) hline
        (fun q hq => (hsafe q (hBU hq)).2)
    -- Equality on the local ball transfers continuity and the affine derivatives.
    refine ⟨((hcont.congr heq) p hpW).continuousAt
      (Metric.isOpen_ball.mem_nhds hpW), fun d => ?_⟩
    have hc : Continuous (fun t : ℂ => (p.1 + t * d.1, p.2 + t * d.2)) := by fun_prop
    have hm : ∀ᶠ t : ℂ in 𝓝 0, (p.1 + t * d.1, p.2 + t * d.2) ∈ W :=
      hc.continuousAt.eventually_mem (by simpa using Metric.isOpen_ball.mem_nhds hpW)
    exact (hdiff d).congr_of_eventuallyEq (hm.mono fun t ht => heq _ ht)
  exact ⟨fun p hp => (hlocal p hp).1.continuousWithinAt, fun p hp => (hlocal p hp).2⟩

/-- The approved Astra §6 route supplies the regularity premise of BCF `TWprop1`
for neighboring truncated contours in the open-contour argument. The same inner
kernel serves their mixed entries, including diagonal entries. -/
theorem bcf_homotopy_kernel_analytic (N : ℕ) (τ u : PositiveTime) (θ : Ici (1 : ℝ)) :
    ∃ δ ∈ Ioc (0 : ℝ) (1 / 8), ∃ ρ > (0 : ℝ),
      ∀ a ∈ Icc (0 : ℝ) 1,
        let U := ⋃ r : ℝ, Metric.ball (bcfSteepChartHomotopy θ a r) ρ
        ∃ h : ∀ v ∈ U, ∀ v' ∈ U, Integrable (bcfHomotopyIntegrand N τ u θ δ v v'),
          let K := bcfHomotopyKernel N τ u θ δ U h
          ContinuousOn (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U) ∧
          ∀ p ∈ U ×ˢ U, ∀ d : ℂ × ℂ,
            DifferentiableAt ℂ (fun t : ℂ => K (p.1 + t * d.1) (p.2 + t * d.2)) 0 := by
  obtain ⟨δ, hδ, ρ, hρ, _, h⟩ := bcf_homotopy_kernel_analytic_with_gap N τ u θ
  exact ⟨δ, hδ, ρ, hρ, fun a ha => (h a ha).2.2⟩

end KPZErgodicity.GridTail
