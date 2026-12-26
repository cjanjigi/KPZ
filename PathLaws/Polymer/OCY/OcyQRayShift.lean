module

public import PathLaws.Polymer.OCY.OcyLaplaceTransform
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! Astra route helper for BCF `CwPredef` (lines 896–905) and equation `445`
(lines 1066–1069): a fixed-q wing shift. The radius hypothesis supplies the
pole gap; the proof uses truncated Cauchy rectangles and the existing Mellin
Gamma bound. -/

open Filter MeasureTheory Set
open scoped Topology Interval
open PathLaws.Polymer.OCY
open Complex (reProdIm)

namespace KPZErgodicity.GridTail

private theorem integral_vertical_rect_eq (f : ℂ → ℂ) {A B d C : ℝ} (hAB : A ≤ B)
    (hhol : DifferentiableOn ℂ f (Icc A B ×ℂ Ici d))
    (hbound : ∀ x ∈ Icc A B, ∀ y ∈ Ici d,
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-Real.pi * y)) :
    let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
    (∀ x ∈ Icc A B, IntegrableOn (V x) (Ioi d)) ∧
    IntervalIntegrable (fun x => V x d) volume A B ∧
    Complex.I * (∫ y in Ioi d, V A y) =
      (∫ x in A..B, V x d) + Complex.I * (∫ y in Ioi d, V B y) := by
  intro V
  -- Continuity gives measurability on the upper ray, and the exponential is integrable there.
  have hmajorant : IntegrableOn (fun y : ℝ => C * Real.exp (-Real.pi * y)) (Ioi d) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) d).const_mul C
  have hV (x : ℝ) (hx : x ∈ Icc A B) : IntegrableOn (V x) (Ioi d) := by
    have hc : ContinuousOn (V x) (Ioi d) := by
      apply hhol.continuousOn.comp (by fun_prop)
      intro y hy
      simpa [Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im] using
        (show x ∈ Icc A B ∧ d ≤ y from ⟨hx, hy.le⟩)
    refine hmajorant.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hbound x hx y hy.le
  -- The base of the rectangle is a compact interval on which the integrand is continuous.
  have hH : IntervalIntegrable (fun x => V x d) volume A B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hAB]
    apply hhol.continuousOn.comp (by fun_prop)
    intro x hx
    simpa [Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im] using hx
  refine ⟨hV, hH, ?_⟩
  -- Apply Cauchy's theorem to the rectangle truncated at height T.
  let H := fun T => ∫ x in A..B, V x T
  let J := fun x T => ∫ y in d..T, V x y
  have hrect : ∀ᶠ T in atTop, H d - H T + Complex.I • J B T - Complex.I • J A T = 0 := by
    filter_upwards [eventually_ge_atTop d] with T hT
    have hh : DifferentiableOn ℂ f ([[A, B]] ×ℂ [[d, T]]) := by
      rw [uIcc_of_le hAB, uIcc_of_le hT]
      exact hhol.mono (fun _ hx => ⟨hx.1, hx.2.1⟩)
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨A, d⟩ ⟨B, T⟩ hh
  -- The remote horizontal side is bounded by the exponential times the rectangle width.
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have hExp := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
    have hlim : Tendsto (fun T : ℝ => C * Real.exp (-Real.pi * T) * |B - A|) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, Function.comp_apply, id_eq] using
        (hExp.const_mul C).mul_const |B - A|
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_ge_atTop d] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hAB] at hx
    exact hbound x (Ioc_subset_Icc_self hx) T hT
  -- Absolute integrability identifies the two vertical limits.
  have hJlim (x : ℝ) (hx : x ∈ Icc A B) : Tendsto (J x) atTop (𝓝 (∫ y in Ioi d, V x y)) := by
    exact intervalIntegral_tendsto_integral_Ioi d (hV x hx) tendsto_id
  -- Pass to the limit in the oriented boundary identity.
  have hlim := (((tendsto_const_nhds (x := H d)).sub hHlim).add
    ((hJlim B (right_mem_Icc.mpr hAB)).const_smul Complex.I)).sub
      ((hJlim A (left_mem_Icc.mpr hAB)).const_smul Complex.I)
  have hl := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hrect.mono fun _ h => h.symm))
  rw [sub_zero, smul_eq_mul, smul_eq_mul, sub_eq_zero] at hl
  exact hl.symm

private theorem integral_vertical_rect_below_eq (f : ℂ → ℂ) {A B d C : ℝ} (hAB : A ≤ B)
    (hhol : DifferentiableOn ℂ f (Icc A B ×ℂ Iic (-d)))
    (hbound : ∀ x ∈ Icc A B, ∀ y ∈ Iic (-d),
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (Real.pi * y)) :
    let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
    (∀ x ∈ Icc A B, IntegrableOn (V x) (Iic (-d))) ∧
    IntervalIntegrable (fun x => V x (-d)) volume A B ∧
    Complex.I * (∫ y in Iic (-d), V A y) + (∫ x in A..B, V x (-d)) =
      Complex.I * (∫ y in Iic (-d), V B y) := by
  intro V
  -- The lower wing has the same integrable exponential bound with the sign reversed.
  have hmajorant : IntegrableOn (fun y : ℝ => C * Real.exp (Real.pi * y)) (Iic (-d)) :=
    (integrableOn_exp_mul_Iic Real.pi_pos (-d)).const_mul C
  have hV (x : ℝ) (hx : x ∈ Icc A B) : IntegrableOn (V x) (Iic (-d)) := by
    have hc : ContinuousOn (V x) (Iic (-d)) := by
      apply hhol.continuousOn.comp (by fun_prop)
      intro y hy
      simpa [Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im] using ⟨hx, hy⟩
    refine hmajorant.mono' (hc.aestronglyMeasurable measurableSet_Iic) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy using hbound x hx y hy
  -- The finite lower connector is continuous on its closed interval.
  have hH : IntervalIntegrable (fun x => V x (-d)) volume A B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hAB]
    apply hhol.continuousOn.comp (by fun_prop)
    intro x hx
    simpa [Complex.mem_reProdIm, Complex.mul_re, Complex.mul_im] using hx
  -- Rotate by a half-turn so that the lower strip becomes an upper strip.
  let g := fun z : ℂ => f (-z)
  have hg : DifferentiableOn ℂ g (Icc (-B) (-A) ×ℂ Ici d) :=
    hhol.comp (show DifferentiableOn ℂ (fun z : ℂ => -z) _ by fun_prop) (by
      intro s hs
      exact ⟨⟨le_neg.mpr hs.1.2, neg_le.mpr hs.1.1⟩, neg_le_neg hs.2⟩)
  have hgV (x y : ℝ) : g ((x : ℂ) + (y : ℂ) * Complex.I) = V (-x) (-y) := by
    simp only [g, V, Complex.ofReal_neg, neg_add, neg_mul]
  have hgb (x : ℝ) (hx : x ∈ Icc (-B) (-A)) (y : ℝ) (hy : y ∈ Ici d) :
      ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (-Real.pi * y) := by
    rw [hgV, neg_mul, ← mul_neg]
    exact hbound (-x) ⟨le_neg.mpr hx.2, neg_le.mpr hx.1⟩ _ (neg_le_neg hy)
  have he := (integral_vertical_rect_eq g (neg_le_neg hAB) hg hgb).2.2
  -- Change variables on the two rays and the connector, exchanging the left and right endpoints.
  simp only [hgV, neg_neg, integral_comp_neg_Ioi] at he
  rw [intervalIntegral.integral_comp_neg (fun x => V x (-d)), neg_neg, neg_neg] at he
  exact ⟨hV, hH, by rw [he, add_comm]⟩

section

/-- Astra route's fixed-q wing-shift helper for BCF `CwPredef` (lines 896–905)
and `445` (lines 1066–1069). The radius hypothesis supplies the pole gap;
truncated Cauchy rectangles and the existing Mellin Gamma bound prove the
upper and lower wing identities. -/
theorem bcf_ocy_q_vertical_ray_shift_of_radius (q : QParameter) (w w' : ℂ)
    (A B d α : ℝ) (hAB : A ≤ B) (hd : 0 < d) (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hrad : Real.exp (Real.log q.1 * A) * ‖w‖ < ‖w'‖) :
    let z := fun s : ℂ => Complex.exp ((Real.log q.1 : ℂ) * s) * w
    let f := fun s : ℂ => Complex.Gamma (-s) * Complex.Gamma (1 + s) *
      Complex.exp ((α : ℂ) * s) * G (z s) / (z s - w')
    let V := fun x y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)
    (∀ x ∈ Icc A B, IntegrableOn (V x) (Ioi d)) ∧
    IntervalIntegrable (fun x => V x d) volume A B ∧
    (Complex.I * (∫ y in Ioi d, V A y) =
      (∫ x in A..B, V x d) + Complex.I * (∫ y in Ioi d, V B y)) ∧
    (∀ x ∈ Icc A B, IntegrableOn (V x) (Iic (-d))) ∧
    IntervalIntegrable (fun x => V x (-d)) volume A B ∧
    Complex.I * (∫ y in Iic (-d), V A y) + (∫ x in A..B, V x (-d)) =
      Complex.I * (∫ y in Iic (-d), V B y) := by
  intro z f V
  -- Since log q is negative, the largest image radius occurs on the left edge.
  let D := ‖w'‖ - Real.exp (Real.log q.1 * A) * ‖w‖
  have hD : 0 < D := sub_pos.mpr hrad
  have hz (s : ℂ) (hs : A ≤ s.re) :
      ‖z s‖ ≤ Real.exp (Real.log q.1 * A) * ‖w‖ := by
    simp only [z, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (Real.log_nonpos q.2.1.le q.2.2.le)))
      (norm_nonneg _)
  have hgap (s : ℂ) (hs : A ≤ s.re) : D ≤ ‖z s - w'‖ :=
    (sub_le_sub_left (hz s hs) _).trans ((norm_sub_norm_le w' (z s)).trans_eq (norm_sub_rev _ _))
  -- The off-axis strips avoid both Gamma pole sets, and the radius gives a nonzero denominator.
  have hhol (s : ℂ) (hA : A ≤ s.re) (hi₀ : s.im ≠ 0) : DifferentiableAt ℂ f s := by
    have hni : ∀ n : ℕ, -s ≠ -(n : ℂ) := by
      intro n hn
      have hi := congrArg Complex.im hn
      simp at hi
      exact hi₀ (by linarith only [hi])
    have hpi : ∀ n : ℕ, 1 + s ≠ -(n : ℂ) := by
      intro n hn
      have hi := congrArg Complex.im hn
      simp at hi
      exact hi₀ (by linarith only [hi])
    have hz' : DifferentiableAt ℂ z s := by
      dsimp only [z]
      fun_prop
    have hg : DifferentiableAt ℂ (G ∘ z) s := hG.differentiableAt.comp s hz'
    exact (((((Complex.differentiableAt_Gamma _ hni).comp s (by fun_prop)).mul
      ((Complex.differentiableAt_Gamma _ hpi).comp s (by fun_prop))).mul
      (by fun_prop)).mul hg |>.div (hz'.sub_const w')
        (norm_pos_iff.mp (hD.trans_le (hgap s hA))))
  -- Use the accepted reflection-formula bound for the Gamma pair.
  obtain ⟨M, hMpos, _, hM⟩ := norm_bcf_mellin_gamma_le d hd
  -- The image stays in a compact disk, so the entire factor is uniformly bounded.
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) ‖w'‖).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  let L := Real.exp (|α| * (|A| + |B|))
  let C := M * L * max K 0 / D
  -- The norm of the real exponential factor only depends on the abscissa.
  have hnorm (x : ℝ) (hx : x ∈ Icc A B) (y : ℝ) (hy : d ≤ |y|) :
      ‖V x y‖ ≤ C * Real.exp (-Real.pi * |y|) := by
    let s := (x : ℂ) + (y : ℂ) * Complex.I
    have hsr : s.re = x := by simp [s, Complex.mul_re]
    have hsi : s.im = y := by simp [s, Complex.mul_im]
    have hsA : A ≤ s.re := hsr.symm ▸ hx.1
    have hg := hM s (Or.inl (by simpa only [hsi] using hy))
    rw [hsi] at hg
    have hh : ‖G (z s)‖ ≤ max K 0 := (hK _ (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hz s hsA).trans hrad.le)).trans (le_max_left _ _)
    have he : ‖Complex.exp ((α : ℂ) * s)‖ ≤ L := by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hsr, L, Real.exp_le_exp]
      obtain ⟨hAx, hxB⟩ := hx
      have hAbs : |x| ≤ |A| + |B| := abs_le.mpr
        ⟨by linarith only [neg_abs_le A, abs_nonneg B, hAx],
          by linarith only [le_abs_self B, abs_nonneg A, hxB]⟩
      calc
        α * x ≤ |α| * |x| := abs_mul α x ▸ le_abs_self (α * x)
        _ ≤ _ := mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)
    -- Combine the factor bounds with the uniform denominator gap.
    change ‖f s‖ ≤ _
    simp only [f, norm_div, norm_mul] at ⊢
    rw [norm_mul] at hg
    calc
      _ ≤ M * Real.exp (-Real.pi * |y|) * L * max K 0 / D := by
        apply div_le_div₀ (by positivity) _ hD (hgap s hsA)
        exact mul_le_mul (mul_le_mul hg he (norm_nonneg _) (by positivity)) hh
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- Restrict holomorphy and decay to the two strips and take their oriented ray identities.
  have hu : DifferentiableOn ℂ f (Icc A B ×ℂ Ici d) := fun s hs =>
    (hhol s hs.1.1 (hd.trans_le hs.2).ne').differentiableWithinAt
  have hl : DifferentiableOn ℂ f (Icc A B ×ℂ Iic (-d)) := fun s hs =>
    (hhol s hs.1.1 (hs.2.trans_lt (neg_neg_of_pos hd)).ne).differentiableWithinAt
  obtain ⟨hV₁, hH₁, htop⟩ := integral_vertical_rect_eq f hAB hu (C := C) (by
    intro x hx y hy
    have hy₀ : 0 ≤ y := (hd.trans_le hy).le
    simpa only [V, abs_of_nonneg hy₀] using hnorm x hx y (by rwa [abs_of_nonneg hy₀]))
  obtain ⟨hV₂, hH₂, hbot⟩ := integral_vertical_rect_below_eq f hAB hl (C := C) (by
    intro x hx y hy
    have hy₀ : y ≤ 0 := hy.trans (neg_nonpos.mpr hd.le)
    have hdy : d ≤ |y| := by rw [abs_of_nonpos hy₀]; exact le_neg.mpr hy
    simpa only [V, abs_of_nonpos hy₀, show -Real.pi * -y = Real.pi * y by ring] using
      hnorm x hx y hdy)
  exact ⟨hV₁, hH₁, htop, hV₂, hH₂, hbot⟩

end

end KPZErgodicity.GridTail
