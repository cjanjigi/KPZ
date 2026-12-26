module

public import PathLaws.Polymer.OCY.OcyChainDefs
public import PathLaws.Polymer.OCY.OcyLaplaceTransform
public import PathLaws.Whittaker.GammaStrip
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

/-!
The shared fixed-strip pointwise estimate supplies the bound used before BCF
`eqnest`. BCF then integrates on a contour whose position depends on v; its
`6.12` estimate and Step 3 entire-contour bound are outside this module.
The full-tail integrability and vanishing connector results here supply the
scalar cutoff details for the LTAIL and LSHIFT route in Astra §6.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
private theorem bcf_mellin_reflection (s : ℂ) :
    Complex.Gamma (-s) * Complex.Gamma (1 + s) = -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
  rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg, div_neg, neg_div]

private theorem bcf_amplitude_differentiableAt (N : ℕ) (τ u : PositiveTime) {v v' s : ℂ}
    (hden : v + s - v' ≠ 0) :
    DifferentiableAt ℂ (fun w => (Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
      Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')) s := by
  simp only [div_eq_mul_inv]
  have hInv := Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const v)
  have hpart := ((differentiable_const (c := Complex.Gamma v)).mul hInv).pow (N + 1)
  have hden' : DifferentiableAt ℂ (fun w => (v + w - v')⁻¹) s := by fun_prop (disch := exact hden)
  exact ((hpart s).mul (by fun_prop)).mul hden'

private theorem bcf_unparametrized_differentiableAt (N : ℕ) (τ u : PositiveTime) {v v' s : ℂ}
    (hden : v + s - v' ≠ 0) (hsin : Complex.sin (Real.pi * s) ≠ 0) :
    DifferentiableAt ℂ (bcfUnparametrizedIntegrand N τ u v v') s := by
  have hrel (w : ℂ) : bcfUnparametrizedIntegrand N τ u v v' w =
      (-(Real.pi : ℂ) / Complex.sin (Real.pi * w)) *
       ((Complex.Gamma v / Complex.Gamma (w + v)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * w + (τ.1 : ℂ) * (v * w + w ^ 2 / 2)) / (v + w - v')) := by
    rw [bcfUnparametrizedIntegrand, bcf_mellin_reflection]; ring
  rw [show bcfUnparametrizedIntegrand N τ u v v' = _ from funext hrel]
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => -(Real.pi : ℂ) / Complex.sin (Real.pi * w)) s := by
    fun_prop (disch := exact hsin)
  exact h₁.mul (bcf_amplitude_differentiableAt N τ u hden)


private theorem bcf_sin_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) :
    Complex.sin (Real.pi * s) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hi := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.intCast_im, mul_zero] at hi
  exact hs ((mul_eq_zero.mp hi).resolve_left Real.pi_ne_zero)

private theorem bcf_abs_re_le_of_mem_Icc {L U x : ℝ} (hx : x ∈ Icc L U) :
    |x| ≤ max |L| |U| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le L).trans hx.1),
    hx.2.trans ((le_abs_self U).trans (le_max_right _ _))⟩

private theorem bcf_inner_tail_on_strips (N : ℕ) (τ u : PositiveTime)
    (L U a b M G : ℝ) (hM : 0 ≤ M) (hG : 0 ≤ G) :
    ∃ D ≥ 0, ∀ (v v' s : ℂ), v.re ∈ Icc L U → s.re ∈ Icc a b →
      |v.im| ≤ M → |v'.im| ≤ M → ‖Complex.Gamma v‖ ≤ G → 1 + 2 * M ≤ |s.im| →
      ‖bcfUnparametrizedIntegrand N τ u v v' s‖ ≤ D * Real.exp (-(τ.1 / 4) * s.im ^ 2) := by
  obtain ⟨A, k, hA, hΓinv⟩ := PathLaws.Whittaker.reciprocal_gamma_strip (a + L) (b + U)
  obtain ⟨C, hC, _, hMellin⟩ := norm_bcf_mellin_gamma_le 1 zero_lt_one
  let X := max |L| |U|
  let H := max |a| |b|
  let p := (k : ℝ) + Real.pi / 2
  let P := ((N + 1 : ℕ) : ℝ) * p
  let K := |Real.log u.1| * H + τ.1 * (X * H + H ^ 2 / 2 + 2 * M ^ 2)
  let E := K + P * M + 2 * P ^ 2 / τ.1
  have hτ : 0 < τ.1 := τ.2
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  refine ⟨C * (G * A) ^ (N + 1) * Real.exp E, by positivity,
    fun v v' s hv hs hvi hv'i hΓ hy => ?_⟩
  let y := s.im
  let x := s.re
  -- The pointwise Mellin bound preceding BCF eqnest contributes the negative linear term.
  have hy₁ : 1 ≤ |s.im| := by linarith only [hy, hM]
  have hmel := hMellin s (Or.inl hy₁)
  -- The imaginary separation supplies the bound for the Cauchy factor.
  have hden : 1 ≤ ‖v + s - v'‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.add_im,
      show v.im + s.im - v'.im = s.im + (v.im - v'.im) by ring]
    have h := abs_add_le (s.im + (v.im - v'.im)) (-(v.im - v'.im))
    rw [add_neg_cancel_right, abs_neg] at h
    linarith only [h, hy, hvi, hv'i, abs_sub v.im v'.im]
  -- Use the reciprocal Gamma strip estimate at rate π/2 with a polynomial factor.
  have hstrip := hΓinv (s + v)
    (by simpa only [Complex.add_re] using add_le_add hs.1 hv.1)
    (by simpa only [Complex.add_re] using add_le_add hs.2 hv.2)
  have him : |(s + v).im| ≤ |y| + M := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hvi)
  have hpoly : (1 + |(s + v).im|) ^ k ≤ Real.exp ((k : ℝ) * |(s + v).im|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  have hinv : ‖(Complex.Gamma (s + v))⁻¹‖ ≤ A * Real.exp (p * (|y| + M)) := by
    calc
      _ ≤ A * (1 + |(s + v).im|) ^ k * Real.exp (Real.pi * |(s + v).im| / 2) := hstrip
      _ ≤ A * Real.exp ((k : ℝ) * |(s + v).im|) *
          Real.exp (Real.pi * |(s + v).im| / 2) := by gcongr
      _ = A * Real.exp (p * |(s + v).im|) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        congr 1
        dsimp only [p]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him hp)) hA.le
  have hratio : ‖Complex.Gamma v / Complex.Gamma (s + v)‖ ^ (N + 1) ≤
      (G * A) ^ (N + 1) * Real.exp (P * (|y| + M)) := by
    rw [div_eq_mul_inv, norm_mul, show P * (|y| + M) =
      ((N + 1 : ℕ) : ℝ) * (p * (|y| + M)) by dsimp only [P]; ring,
      Real.exp_nat_mul, ← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul hΓ hinv (norm_nonneg _) hG) _
  -- Expand the same shifted square as in the phase estimate leading to BCF eqnest.
  let F := ((Real.log u.1 : ℂ) * s + (τ.1 : ℂ) * (v * s + s ^ 2 / 2)).re
  have hshift : F = Real.log u.1 * x +
      τ.1 * (v.re * x + x ^ 2 / 2 + v.im ^ 2 / 2 - (y + v.im) ^ 2 / 2) := by
    simp only [F, x, y, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, pow_two s, zero_mul, sub_zero]
    ring
  have hx : |x| ≤ H := bcf_abs_re_le_of_mem_Icc hs
  have hvre : |v.re| ≤ X := bcf_abs_re_le_of_mem_Icc hv
  have hlog : Real.log u.1 * x ≤ |Real.log u.1| * H :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hvx : v.re * x ≤ X * H :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hxx := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hvii := pow_le_pow_left₀ (abs_nonneg _) hvi 2
  rw [sq_abs] at hxx hvii
  -- With bounded real coordinates and bounded shift, keep three eighths of the quadratic.
  have hquad : v.re * x + x ^ 2 / 2 + v.im ^ 2 / 2 - (y + v.im) ^ 2 / 2 ≤
      X * H + H ^ 2 / 2 + 2 * M ^ 2 - 3 / 8 * y ^ 2 := by
    nlinarith only [hvx, hxx, hvii, sq_nonneg (y + 4 * v.im)]
  have hF : F ≤ K - 3 * τ.1 / 8 * y ^ 2 := by
    rw [hshift]
    dsimp only [K]
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hquad hτ.le]
  -- Absorb the positive linear term uniformly and discard the nonpositive Mellin term.
  have hlinear : P * |y| ≤ τ.1 / 8 * y ^ 2 + 2 * P ^ 2 / τ.1 := by
    apply le_of_mul_le_mul_left ?_ hτ
    rw [mul_add, mul_div_cancel₀ _ hτ.ne']
    have hsq := sq_nonneg (τ.1 * |y| - 4 * P)
    simp only [sub_sq, mul_pow, sq_abs] at hsq
    nlinarith only [hsq]
  have hexp : -Real.pi * |y| + P * (|y| + M) + F ≤ E - τ.1 / 4 * y ^ 2 := by
    dsimp only [E]
    nlinarith only [hlinear, hF, mul_nonneg Real.pi_pos.le (abs_nonneg y)]
  calc
    ‖bcfUnparametrizedIntegrand N τ u v v' s‖ ≤
        (C * Real.exp (-Real.pi * |y|)) *
          ((G * A) ^ (N + 1) * Real.exp (P * (|y| + M))) * Real.exp F / 1 := by
      rw [bcfUnparametrizedIntegrand, norm_div, norm_mul, norm_mul, norm_pow,
        Complex.norm_exp]
      gcongr
    _ = C * (G * A) ^ (N + 1) * Real.exp (-Real.pi * |y| + P * (|y| + M) + F) := by
      rw [div_one, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc (C * (G * A) ^ (N + 1)), ← Real.exp_add,
        neg_mul (τ.1 / 4), ← sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

/-- The pointwise estimates leading to BCF `eqnest` give one integrable
Gaussian majorant on bounded sets of outer arguments with bounded numerator Gamma. -/
theorem bcf_vertical_inner_tail_uniform (N : ℕ) (τ u : PositiveTime) (L U R M G : ℝ)
    (hM : 0 ≤ M) (hG : 0 ≤ G) :
    ∃ D ≥ 0, Integrable (fun y : ℝ => D * Real.exp (-(τ.1 / 4) * y ^ 2)) ∧
      ∀ (v v' : ℂ) (y : ℝ), v.re ∈ Icc L U → |v.im| ≤ M → |v'.im| ≤ M →
        ‖Complex.Gamma v‖ ≤ G → 1 + 2 * M ≤ |y| →
        ‖bcfUnparametrizedIntegrand N τ u v v' ((R : ℂ) + y * Complex.I)‖ ≤
          D * Real.exp (-(τ.1 / 4) * y ^ 2) := by
  obtain ⟨D, hD, hbound⟩ := bcf_inner_tail_on_strips N τ u L U R R M G hM hG
  -- The fixed line inherits the strip estimate and its Gaussian is integrable.
  refine ⟨D, hD, (integrable_exp_neg_mul_sq (div_pos τ.2 (by norm_num))).const_mul _,
    fun v v' y hv hvi hv'i hΓ hy => ?_⟩
  simpa using hbound v v' ((R : ℂ) + y * Complex.I) hv (by simp) hvi hv'i hΓ (by simpa using hy)

private theorem bcf_horizontal_inner_connector_bound (N : ℕ) (τ u : PositiveTime)
    (v v' : ℂ) (L R : ℝ) (hLR : L ≤ R) :
    ∃ Y ≥ 0, ∃ D ≥ 0, ∀ y : ℝ, Y ≤ |y| →
      let f := fun x : ℝ => bcfUnparametrizedIntegrand N τ u v v' (x + y * Complex.I)
      IntervalIntegrable f volume L R ∧
      ‖∫ x in L..R, f x‖ ≤ D * Real.exp (-(τ.1 / 4) * y ^ 2) := by
  let M := max |v.im| |v'.im|
  let Y := 1 + 2 * M
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨D, hD, hbound⟩ := bcf_inner_tail_on_strips N τ u v.re v.re L R M ‖Complex.Gamma v‖
    hM (norm_nonneg _)
  refine ⟨Y, by dsimp only [Y]; positivity, D * (R - L),
    mul_nonneg hD (sub_nonneg.mpr hLR), fun y hy => ?_⟩
  let f (x : ℝ) := bcfUnparametrizedIntegrand N τ u v v' (x + y * Complex.I)
  have hpoint (x : ℝ) (hx : x ∈ Icc L R) :
      ‖f x‖ ≤ D * Real.exp (-(τ.1 / 4) * y ^ 2) := by
    simpa [f] using hbound v v' ((x : ℂ) + y * Complex.I) ⟨le_rfl, le_rfl⟩
      (by simpa using hx) (le_max_left _ _) (le_max_right _ _) le_rfl (by simpa using hy)
  -- At these heights the connector misses both types of poles.
  have hcont : ContinuousOn f (uIcc L R) := by
    intro x _
    let s : ℂ := x + y * Complex.I
    have hsim : s.im = y := by simp [s]
    have hy₁ : 1 ≤ |y| := by dsimp only [Y] at hy; linarith only [hy, hM]
    have hsin : Complex.sin (Real.pi * s) ≠ 0 := bcf_sin_ne_zero_of_im_ne_zero
      (by rw [hsim]; exact abs_pos.mp (zero_lt_one.trans_le hy₁))
    have hden : v + s - v' ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.add_im, Complex.zero_im, hsim] at him
      have heq : y = v'.im - v.im := by linarith only [him]
      have habs := (abs_sub v'.im v.im).trans (add_le_add (le_max_right |v.im| |v'.im|)
        (le_max_left |v.im| |v'.im|))
      rw [← heq] at habs
      dsimp only [Y] at hy
      linarith only [hy, habs]
    exact ((bcf_unparametrized_differentiableAt N τ u hden hsin).continuousAt.comp
      (f := fun x : ℝ => x + y * Complex.I) (by fun_prop)).continuousWithinAt
  -- Integrate the pointwise estimate over the finite width of the connector.
  refine ⟨hcont.intervalIntegrable, ?_⟩
  have hint : ‖∫ x in L..R, f x‖ ≤ (D * Real.exp (-(τ.1 / 4) * y ^ 2)) * |R - L| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hpoint x
      (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hLR] using hx))
  exact hint.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hLR)]; ring)

/-- In the deformation to the contour in BCF `eq5.11`, the two horizontal
connectors disappear by the pointwise Gaussian estimates leading to `eqnest`. -/
theorem bcf_horizontal_inner_connector_vanishes (N : ℕ) (τ u : PositiveTime)
    (v v' : ℂ) (L R : ℝ) (hLR : L ≤ R) :
    let f (y x : ℝ) := bcfUnparametrizedIntegrand N τ u v v' (x + y * Complex.I)
    ∃ Y ≥ 0, (∀ y, Y ≤ |y| → IntervalIntegrable (f y) volume L R) ∧
      Tendsto (fun y => ∫ x in L..R, f y x) atTop (𝓝 0) ∧
      Tendsto (fun y => ∫ x in L..R, f y x) atBot (𝓝 0) := by
  intro f
  obtain ⟨Y, hY, D, -, h⟩ := bcf_horizontal_inner_connector_bound N τ u v v' L R hLR
  have hτ : 0 < τ.1 := τ.2
  -- The connector bound squeezes both cutoff limits to zero.
  have hg (l : Filter ℝ) (hp : Tendsto (fun y : ℝ => y ^ 2) l atTop)
      (hy : ∀ᶠ y in l, Y ≤ |y|) : Tendsto (fun y => ∫ x in L..R, f y x) l (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (hp.const_mul_atTop_of_neg (show -(τ.1 / 4) < 0 by linarith only [hτ]))
    have hmajor : Tendsto (fun y => D * Real.exp (-(τ.1 / 4) * y ^ 2)) l (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using he.const_mul D
    exact squeeze_zero_norm' (hy.mono fun y hy' => (h y hy').2) hmajor
  have hp : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  refine ⟨Y, hY, fun y hy => (h y hy).1, hg atTop hp ?_, hg atBot ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop Y] with y hy
    exact hy.trans (le_abs_self y)
  · exact (hp.comp tendsto_neg_atBot_atTop).congr' (Eventually.of_forall fun y => neg_sq y)
  · filter_upwards [eventually_le_atBot (-Y)] with y hy
    exact (by linarith only [hy] : Y ≤ -y).trans (neg_le_abs y)

/-- For the vertical tails in BCF `eqnest`, the far ends are Gaussian dominated
and the compact remainders are pole-free when the line is right of the Cauchy pole. -/
theorem bcf_inner_vertical_integrable (N : ℕ) (τ u : PositiveTime) (v v' : ℂ)
    (R δ : ℝ) (hδ : 0 < δ) (hline : 0 < v.re + R - v'.re) :
    let f (y : ℝ) := bcfUnparametrizedIntegrand N τ u v v' ((R : ℂ) + y * Complex.I)
    IntegrableOn f (Iic (-δ)) ∧ IntegrableOn f (Ioi δ) := by
  intro f
  let M := max |v.im| |v'.im|
  let Y := 1 + 2 * M
  let S : Set ℝ := {y | δ ≤ |y|}
  let Sfar := S ∩ {y | Y ≤ |y|}
  let Snear := Icc (-Y) Y ∩ S
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨D, -, hD, hDb⟩ := bcf_vertical_inner_tail_uniform N τ u v.re v.re R M
    ‖Complex.Gamma v‖ hM (norm_nonneg _)
  -- The two tails avoid the real Mellin poles, and the real gap excludes the Cauchy pole.
  have hS : IsClosed S := isClosed_le continuous_const continuous_abs
  have hcont : ContinuousOn f S := by
    intro y hy
    let s : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
    have hsr : s.re = R := by simp [s]
    have hsi : s.im = y := by simp [s]
    have hdn : v + s - v' ≠ 0 := by
      apply norm_pos_iff.mp
      refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
      simpa only [Complex.sub_re, Complex.add_re, hsr] using hline
    have hsin : Complex.sin (Real.pi * s) ≠ 0 := bcf_sin_ne_zero_of_im_ne_zero (by
      rw [hsi]
      exact abs_pos.mp (hδ.trans_le hy))
    exact ((bcf_unparametrized_differentiableAt N τ u hdn hsin).continuousAt.comp
      (f := fun y : ℝ => (R : ℂ) + y * Complex.I) (by fun_prop)).continuousWithinAt
  -- Integrate the far ends by Gaussian domination and the remainders by compactness.
  have hfar : IntegrableOn f Sfar := by
    have hm : MeasurableSet Sfar := hS.measurableSet.inter
      (isClosed_le (f := fun _ : ℝ => Y) continuous_const continuous_abs).measurableSet
    refine hD.restrict.mono' ((hcont.mono inter_subset_left).aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem (μ := volume) hm] with y hy
    exact hDb v v' y ⟨le_rfl, le_rfl⟩ (le_max_left _ _) (le_max_right _ _) le_rfl hy.2
  have hnear : IntegrableOn f Snear :=
    (hcont.mono inter_subset_right).integrableOn_compact (isCompact_Icc.inter_right hS)
  have hcover : Sfar ∪ Snear = S := by
    ext y
    change (y ∈ S ∧ Y ≤ |y|) ∨ (y ∈ Icc (-Y) Y ∧ y ∈ S) ↔ y ∈ S
    exact ⟨fun h => h.elim And.left And.right, fun h =>
      (le_total Y |y|).elim (fun hy => Or.inl ⟨h, hy⟩)
        (fun hy => Or.inr ⟨abs_le.mp hy, h⟩)⟩
  have h := hfar.union hnear
  rw [hcover] at h
  refine ⟨h.mono_set (fun y hy => ?_), h.mono_set (fun y hy => hy.le.trans (le_abs_self y))⟩
  have hy' := neg_le_neg (show y ≤ -δ from hy)
  rw [neg_neg] at hy'
  exact hy'.trans (neg_le_abs y)

end KPZErgodicity.GridTail
