module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Prod
public import PathLaws.Polymer.OCY.OcyFredholmAsymptoticsDefs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

section

/-- The dominated Morera argument used in Astra §6 to establish analyticity of a parameterized
inner integral. BCF `TWprop1` (lines 2573–2575) assumes kernel analyticity and attributes closed-
contour determinant invariance to TW08b; this theorem supplies an analytic-integral step toward
verifying that premise, not either of those cited results. -/
theorem analyticOnNhd_setIntegral_of_dominated_inner (F : ℂ → ℝ → ℂ) {U : Set ℂ}
    {S : Set ℝ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ S))
    (hd : ∀ t ∈ S, DifferentiableOn ℂ (fun z => F z t) U)
    (g : ℝ → ℝ) (hg : IntegrableOn g S) (hbound : ∀ z ∈ U, ∀ t ∈ S, ‖F z t‖ ≤ g t) :
    (∀ z ∈ U, IntegrableOn (F z) S) ∧
      AnalyticOnNhd ℂ (fun z => ∫ t in S, F z t) U := by
  let ν : Measure ℝ := volume.restrict S
  -- Measurable sections and the majorant give integrability on the restricted measure.
  have ht (z : ℂ) (hz : z ∈ U) : AEStronglyMeasurable (F z) ν :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hz, ht⟩)).aestronglyMeasurable hS
  have hdom (z : ℂ) (hz : z ∈ U) : ∀ᵐ t ∂ν, ‖F z t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with t ht
    exact hbound z hz t ht
  refine ⟨fun z hz => hg.mono' (ht z hz) (hdom z hz), ?_⟩
  rw [Complex.analyticOnNhd_iff_differentiableOn hU,
    ← Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  -- Dominated convergence gives continuity on the open parameter set.
  have hcont : ContinuousOn (fun z => ∫ t, F z t ∂ν) U := by
    apply continuousOn_of_dominated ht hdom hg
    filter_upwards [ae_restrict_mem (μ := volume) hS] with t ht
    exact (hd t ht).continuousOn
  refine ⟨?_, hcont⟩
  -- Exchange the inner integral with each oriented side of the rectangle.
  intro z w hrect
  let H (y x : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hSide (c : ℝ → ℂ) (hc : Continuous c) {l r : ℝ}
      (hcU : MapsTo c (uIcc l r) U) :
      Integrable (fun t => ∫ x in l..r, F (c x) t) ν ∧
      (∫ x in l..r, ∫ t, F (c x) t ∂ν) =
        ∫ t, (∫ x in l..r, F (c x) t) ∂ν := by
    let μ := volume.restrict (uIoc l r)
    have hcomp : ContinuousOn (fun p : ℝ × ℝ => F (c p.1) p.2) (uIoc l r ×ˢ S) :=
      hF.comp ((hc.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨hcU (uIoc_subset_uIcc hp.1), hp.2⟩)
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
      integrableOn_const (hs := (measure_lt_top_of_subset uIoc_subset_uIcc
        isCompact_uIcc.measure_lt_top.ne).ne)
    have hmeasure : μ.prod ν = volume.restrict (uIoc l r ×ˢ S) := by
      change (volume.restrict (uIoc l r)).prod (volume.restrict S) = _
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    -- The side has finite length, so the inner majorant is integrable on the product.
    have hprod : Integrable (fun p : ℝ × ℝ => F (c p.1) p.2) (μ.prod ν) := by
      refine (h1.mul_prod hg).mono' ?_ ?_
      · rw [hmeasure]
        exact hcomp.aestronglyMeasurable (measurableSet_uIoc.prod hS)
      · rw [hmeasure]
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc.prod hS)] with p hp
        simpa only [one_mul] using hbound (c p.1) (hcU (uIoc_subset_uIcc hp.1)) p.2 hp.2
    refine ⟨?_, intervalIntegral_integral_swap hprod⟩
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hprod.integral_prod_right.smul _
  have hH (y : ℝ) (hy : y ∈ uIcc z.im w.im) :=
    hSide (H y) (by unfold H; fun_prop) (l := z.re) (r := w.re) (fun x hx =>
      hrect (by simpa [H, Complex.Rectangle, Complex.mem_reProdIm] using
        (show x ∈ uIcc z.re w.re ∧ y ∈ uIcc z.im w.im from ⟨hx, hy⟩)))
  have hV (x : ℝ) (hx : x ∈ uIcc z.re w.re) :=
    hSide (fun y => H y x) (by unfold H; fun_prop) (l := z.im) (r := w.im) (fun y hy =>
      hrect (by simpa [H, Complex.Rectangle, Complex.mem_reProdIm] using
        (show x ∈ uIcc z.re w.re ∧ y ∈ uIcc z.im w.im from ⟨hx, hy⟩)))
  obtain ⟨hBottom, hBottomSwap⟩ := hH z.im left_mem_uIcc
  obtain ⟨hTop, hTopSwap⟩ := hH w.im right_mem_uIcc
  obtain ⟨hRight, hRightSwap⟩ := hV w.re right_mem_uIcc
  obtain ⟨hLeft, hLeftSwap⟩ := hV z.re left_mem_uIcc
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  change ((∫ x in z.re..w.re, ∫ t, F (H z.im x) t ∂ν) -
    (∫ x in z.re..w.re, ∫ t, F (H w.im x) t ∂ν)) +
    Complex.I • (∫ y in z.im..w.im, ∫ t, F (H y w.re) t ∂ν) -
    Complex.I • (∫ y in z.im..w.im, ∫ t, F (H y z.re) t ∂ν) = 0
  rw [hBottomSwap, hTopSwap, hRightSwap, hLeftSwap, ← integral_sub hBottom hTop,
    ← integral_smul, ← integral_smul]
  have hr : Integrable (fun t => Complex.I • ∫ y in z.im..w.im, F (H y w.re) t) ν :=
    hRight.smul Complex.I
  have hl : Integrable (fun t => Complex.I • ∫ y in z.im..w.im, F (H y z.re) t) ν :=
    hLeft.smul Complex.I
  have hsub : Integrable (fun t => (∫ x in z.re..w.re, F (H z.im x) t) -
      ∫ x in z.re..w.re, F (H w.im x) t) ν := hBottom.sub hTop
  have hadd : Integrable (fun t => ((∫ x in z.re..w.re, F (H z.im x) t) -
      (∫ x in z.re..w.re, F (H w.im x) t)) +
      Complex.I • (∫ y in z.im..w.im, F (H y w.re) t)) ν := hsub.add hr
  -- Cauchy–Goursat makes the resulting inner boundary integral zero.
  rw [← integral_add hsub hr, ← integral_sub hadd hl, ← integral_zero (μ := ν) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hS] with t ht
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z w
    ((hd t ht).mono hrect)

/-- The finite Mellin–Barnes segment application in Astra §6 proves slice analyticity for this
integral, a step toward the kernel-analyticity premise assumed by BCF `TWprop1` (lines 2573–2575).
That result attributes closed-contour determinant invariance to TW08b; this theorem proves neither
the full premise nor the contour invariance. -/
theorem bcf_finite_inner_segment_analytic (N : ℕ) (τ u : PositiveTime)
    (v v' dv dv' tangent : ℂ) (γ : ℝ → ℂ) (a b : ℝ)
    (hγ : Continuous γ) (hv : v.im ≠ 0 ∨ 0 < v.re)
    (hs : ∀ t ∈ uIcc a b, Complex.sin (Real.pi * γ t) ≠ 0)
    (hden : ∀ t ∈ uIcc a b, v + γ t - v' ≠ 0) :
    let V (ζ : ℂ) := v + ζ * dv
    let W (ζ : ℂ) := v' + ζ * dv'
    let F (ζ : ℂ) (t : ℝ) :=
      Complex.Gamma (-γ t) * Complex.Gamma (1 + γ t) *
        (Complex.Gamma (V ζ) / Complex.Gamma (γ t + V ζ)) ^ (N + 1) *
        Complex.exp ((Real.log u.1 : ℂ) * γ t +
          (τ.1 : ℂ) * (V ζ * γ t + γ t ^ 2 / 2)) /
        (V ζ + γ t - W ζ) * tangent
    ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      (∀ ζ ∈ U, IntervalIntegrable (F ζ) volume a b) ∧
      AnalyticOnNhd ℂ (fun ζ => ∫ t in a..b, F ζ t) U := by
  intro V W F
  -- Reflection writes the fixed Mellin factor as a reciprocal sine.
  have hMellin (s : ℂ) :
      Complex.Gamma (-s) * Complex.Gamma (1 + s) = -(Real.pi : ℂ) / Complex.sin (Real.pi * s) := by
    rw [← sub_neg_eq_add, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg, div_neg,
      neg_div]
  let P : Set (ℂ × ℝ) := {p | ((V p.1).im ≠ 0 ∨ 0 < (V p.1).re) ∧
    Complex.sin (Real.pi * γ p.2) ≠ 0 ∧ V p.1 + γ p.2 - W p.1 ≠ 0}
  have hV : Continuous V := by unfold V; fun_prop
  have hW : Continuous W := by unfold W; fun_prop
  have hsin : Continuous (fun p : ℂ × ℝ => Complex.sin (Real.pi * γ p.2)) :=
    Complex.continuous_sin.comp (by fun_prop)
  have hpol : IsOpen P := by
    exact ((isOpen_ne_fun ((Complex.continuous_im.comp hV).comp continuous_fst) continuous_const).union
      (isOpen_lt continuous_const ((Complex.continuous_re.comp hV).comp continuous_fst))).inter
      ((isOpen_ne_fun hsin continuous_const).inter
        (isOpen_ne_fun (by fun_prop) continuous_const))
  -- Compactness gives one neighborhood avoiding poles of the numerator Gamma,
  -- the reciprocal sine, and the Cauchy factor throughout the segment.
  obtain ⟨U, T, hU, -, h0U, hT, hUT⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℂ))) isCompact_uIcc hpol (by
      rintro ⟨ζ, t⟩ ⟨hζ, ht⟩
      change ζ ∈ ({0} : Set ℂ) at hζ
      obtain rfl := mem_singleton_iff.mp hζ
      simpa [P, V, W] using And.intro hv (And.intro (hs t ht) (hden t ht)))
  have hsafe : U ×ˢ uIcc a b ⊆ P := (prod_mono Subset.rfl hT).trans hUT
  have hGamma {z : ℂ} (hz : z.im ≠ 0 ∨ 0 < z.re) : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    rw [hn, Complex.neg_im, Complex.natCast_im, neg_zero, Complex.neg_re,
      Complex.natCast_re] at hz
    rcases hz with hi | hr
    · exact hi rfl
    · exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hr
  -- The reciprocal Gamma factor is entire, including at the Gamma poles.
  have hF : ContinuousOn (Function.uncurry F) (U ×ˢ uIcc a b) := by
    intro p hp
    obtain ⟨hpΓ, hps, hpd⟩ := hsafe hp
    have hnum : ContinuousAt (fun p : ℂ × ℝ => Complex.Gamma (V p.1)) p :=
      ContinuousAt.comp' (f := fun q : ℂ × ℝ => V q.1)
        (hGamma (z := V p.1) hpΓ).continuousAt (hV.comp continuous_fst).continuousAt
    have hinv : ContinuousAt (fun p : ℂ × ℝ => (Complex.Gamma (γ p.2 + V p.1))⁻¹) p :=
      (Complex.differentiable_one_div_Gamma.continuous.comp
        ((hγ.comp continuous_snd).add (hV.comp continuous_fst))).continuousAt
    have hmellin : ContinuousAt
        (fun p : ℂ × ℝ => -(Real.pi : ℂ) / Complex.sin (Real.pi * γ p.2)) p :=
      continuousAt_const.div hsin.continuousAt hps
    have hexp : ContinuousAt (fun p : ℂ × ℝ => Complex.exp ((Real.log u.1 : ℂ) * γ p.2 +
        (τ.1 : ℂ) * (V p.1 * γ p.2 + γ p.2 ^ 2 / 2))) p := by fun_prop
    have hD : ContinuousAt (fun p : ℂ × ℝ => V p.1 + γ p.2 - W p.1) p :=
      (((hV.comp continuous_fst).add (hγ.comp continuous_snd)).sub
        (hW.comp continuous_fst)).continuousAt
    have hF' := (((hmellin.mul ((hnum.mul hinv).pow (N + 1))).mul hexp).div hD hpd).mul_const tangent
    change ContinuousWithinAt (fun q : ℂ × ℝ => F q.1 q.2) (U ×ˢ uIcc a b) p
    simpa only [F, hMellin, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply]
      using hF'.continuousWithinAt
  -- The same factors are holomorphic in the affine outer parameter.
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : DifferentiableOn ℂ (fun ζ => F ζ t) U := by
    intro ζ hζ
    obtain ⟨hpΓ, -, hpd⟩ := hsafe (show (ζ, t) ∈ U ×ˢ uIcc a b from ⟨hζ, ht⟩)
    have hDV : Differentiable ℂ V := by unfold V; fun_prop
    have hDW : Differentiable ℂ W := by unfold W; fun_prop
    have hnum : DifferentiableAt ℂ (fun ζ => Complex.Gamma (V ζ)) ζ :=
      (hGamma hpΓ).comp ζ (hDV ζ)
    have hinv : Differentiable ℂ (fun ζ => (Complex.Gamma (γ t + V ζ))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp (hDV.const_add (γ t))
    have hexp : DifferentiableAt ℂ (fun ζ => Complex.exp ((Real.log u.1 : ℂ) * γ t +
        (τ.1 : ℂ) * (V ζ * γ t + γ t ^ 2 / 2))) ζ := by fun_prop
    have hD := ((hDV.add_const (γ t)).sub hDW) ζ
    have hdiff := ((((hnum.mul (hinv ζ)).pow (N + 1)).const_mul
      (Complex.Gamma (-γ t) * Complex.Gamma (1 + γ t))).mul hexp).div hD hpd
    simpa only [F, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, Pi.sub_apply]
      using (hdiff.mul_const tangent).differentiableWithinAt
  -- On a smaller disk, compactness supplies a constant integrable majorant.
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton 0))
  have hclosed : Metric.closedBall (0 : ℂ) (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hball : Metric.ball (0 : ℂ) (r / 2) ⊆ Metric.closedBall 0 (r / 2) :=
    Metric.ball_subset_closedBall
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) (r / 2)).prod
    isCompact_uIcc).exists_bound_of_continuousOn (hF.mono (prod_mono hclosed Subset.rfl))
  have hg : IntegrableOn (fun _ : ℝ => M) (uIoc a b) :=
    intervalIntegrable_iff.mp intervalIntegrable_const
  have hslice := analyticOnNhd_setIntegral_of_dominated_inner F Metric.isOpen_ball
    measurableSet_uIoc (hF.mono (prod_mono (hball.trans hclosed) uIoc_subset_uIcc))
    (fun t ht => (hd t (uIoc_subset_uIcc ht)).mono (hball.trans hclosed)) (fun _ => M) hg
    (fun ζ hζ t ht => hM (ζ, t) ⟨hball hζ, uIoc_subset_uIcc ht⟩)
  -- The oriented interval integral is the set integral times the endpoint sign.
  refine ⟨Metric.ball 0 (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr),
    fun ζ hζ => intervalIntegrable_iff.mpr (hslice.1 ζ hζ), ?_⟩
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hslice.2.const_smul

end

end KPZErgodicity.GridTail
