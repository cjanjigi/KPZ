module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-! Gaussian tail estimate from Dunlap–Sørensen, `lem:R1moments`, lines 2613–2616.
The cited Durrett, Theorem 1.2.6 inequality is derived here by comparing the
Gaussian density pointwise and evaluating the resulting weighted tail integral
with antiderivatives. -/


namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OpenMathHelpers

/-- The Gaussian density formula, from `ProbabilityTheory.gaussianReal_apply`. -/
lemma measureReal_gaussianReal_eq_integral (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {s : Set ℝ} :
    (ProbabilityTheory.gaussianReal μ v).real s =
      ∫ x in s, ProbabilityTheory.gaussianPDFReal μ v x := by
  have hnonneg : 0 ≤ ∫ x in s, ProbabilityTheory.gaussianPDFReal μ v x :=
    MeasureTheory.integral_nonneg (fun x => ProbabilityTheory.gaussianPDFReal_nonneg μ v x)
  change ((ProbabilityTheory.gaussianReal μ v) s).toReal = _
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral μ hv s, ENNReal.toReal_ofReal hnonneg]

/-- The weighted integral evaluation that supplies the antiderivative step in
the Lean derivation of Durrett's Gaussian inequality cited in `lem:R1moments`. -/
lemma integrableOn_and_integral_abs_mul_exp_neg_sq_div_tail {A z : ℝ}
    (hA : 0 < A) (hz : 0 < z) :
    MeasureTheory.IntegrableOn
        (fun x : ℝ => |x| * Real.exp (-x ^ 2 / A)) {x : ℝ | z ≤ |x|}
        MeasureTheory.volume ∧
      (∫ x in {x : ℝ | z ≤ |x|}, |x| * Real.exp (-x ^ 2 / A)) =
        A * Real.exp (-z ^ 2 / A) := by
  -- Integrate the weighted exponential on each half-line.
  let F : ℝ → ℝ := fun x => -(A / 2) * Real.exp (-x ^ 2 / A)
  let G : ℝ → ℝ := fun x => (A / 2) * Real.exp (-x ^ 2 / A)
  let g : ℝ → ℝ := fun x => x * Real.exp (-x ^ 2 / A)
  let h : ℝ → ℝ := fun x => |x| * Real.exp (-x ^ 2 / A)
  let t : Set ℝ := {x : ℝ | z ≤ |x|}
  have hderiv : ∀ x ∈ Set.Ioi z, HasDerivAt F (g x) x := by
    intro x hx
    have hpow : HasDerivAt (fun y : ℝ => -y ^ 2 / A) (-(2 * x) / A) x := by
      convert ((hasDerivAt_id x).pow 2).neg.div_const A using 1 <;>
        norm_num
    change HasDerivAt (fun y : ℝ => -(A / 2) * Real.exp (-y ^ 2 / A)) (g x) x
    convert hpow.exp.const_mul (-(A / 2)) using 1
    dsimp [g]
    field_simp [hA.ne']
  have hcont : ContinuousOn F (Set.Ici z) := by
    dsimp [F]
    fun_prop
  have hcontz : ContinuousWithinAt F (Set.Ici z) z :=
    hcont z (by simp)
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2 / A) Filter.atTop Filter.atTop := by
      have hxx : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop.2 ?_
        intro b
        filter_upwards [Filter.eventually_ge_atTop (max 1 b)] with x hx
        have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hx
        have hbx : b ≤ x := (le_max_right _ _).trans hx
        have hx0 : 0 ≤ x := by linarith
        have hxsq : x ≤ x ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hx0]
        exact hbx.trans hxsq
      exact hxx.atTop_div_const hA
    have he : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / A))
        Filter.atTop (nhds 0) := by
      have hc := Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      change Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / A)))
        Filter.atTop (nhds 0) at hc
      simpa only [neg_div] using hc
    have hc := he.const_mul (-(A / 2))
    simpa [F] using hc
  have hnonneg : ∀ x ∈ Set.Ioi z, 0 ≤ g x := by
    intro x hx
    exact mul_nonneg (by change z < x at hx; linarith) (Real.exp_nonneg _)
  have hpos_int_Ioi : MeasureTheory.IntegrableOn g (Set.Ioi z) MeasureTheory.volume :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcontz hderiv hnonneg htend
  have hpos_eval_Ioi : (∫ x in Set.Ioi z, g x) =
      A / 2 * Real.exp (-z ^ 2 / A) := by
    have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      hcontz hderiv hpos_int_Ioi htend
    calc
      (∫ x in Set.Ioi z, g x) = 0 - F z := heval
      _ = A / 2 * Real.exp (-z ^ 2 / A) := by
        dsimp [F]
        ring
  have hpos_int : MeasureTheory.IntegrableOn g (Set.Ici z) MeasureTheory.volume := by
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hpos_int_Ioi
  have hpos_eval : (∫ x in Set.Ici z, g x) =
      A / 2 * Real.exp (-z ^ 2 / A) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact hpos_eval_Ioi
  have hpos_h : MeasureTheory.IntegrableOn h (Set.Ici z) MeasureTheory.volume := by
    refine (MeasureTheory.integrableOn_congr_fun ?_ measurableSet_Ici).mp hpos_int
    intro x hx
    change z ≤ x at hx
    have hx0 : 0 ≤ x := by linarith
    dsimp [g, h]
    rw [abs_of_nonneg hx0]
  -- The absolute value of the integrable weighted Gaussian is integrable.
  have hglobal : MeasureTheory.Integrable h MeasureTheory.volume := by
    have hi := (integrable_mul_exp_neg_mul_sq (inv_pos.mpr hA)).abs
    convert hi using 1
    ext x
    simp only [h, abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 2
    ring
  have hderiv_neg : ∀ x ∈ Set.Iio (-z), HasDerivAt G (h x) x := by
    intro x hx
    have hxneg : x < 0 := by
      change x < -z at hx
      linarith
    have hpow : HasDerivAt (fun y : ℝ => -y ^ 2 / A) (-(2 * x) / A) x := by
      convert ((hasDerivAt_id x).pow 2).neg.div_const A using 1 <;>
        norm_num
    change HasDerivAt (fun y : ℝ => (A / 2) * Real.exp (-y ^ 2 / A)) (h x) x
    convert hpow.exp.const_mul (A / 2) using 1
    dsimp [h]
    rw [abs_of_neg hxneg]
    field_simp [hA.ne']
  have hcontG : ContinuousOn G (Set.Iic (-z)) := by
    dsimp [G]
    fun_prop
  have hcontGz : ContinuousWithinAt G (Set.Iic (-z)) (-z) :=
    hcontG (-z) (by simp)
  have htendG : Filter.Tendsto G Filter.atBot (nhds 0) := by
    have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2 / A) Filter.atBot Filter.atTop := by
      have hxx : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atBot Filter.atTop := by
        refine Filter.tendsto_atTop.2 ?_
        intro b
        filter_upwards [Filter.eventually_le_atBot (-(max 1 b))] with x hx
        have hmx : max 1 b ≤ -x := by linarith
        have hx1 : (1 : ℝ) ≤ -x := (le_max_left _ _).trans hmx
        have hbx : b ≤ -x := (le_max_right _ _).trans hmx
        have hx0 : 0 ≤ -x := by linarith
        have hxprod : 0 ≤ (-x - 1) * (-x) :=
          mul_nonneg (sub_nonneg.mpr hx1) hx0
        have hxsq : -x ≤ x ^ 2 := by
          nlinarith
        exact hbx.trans hxsq
      exact hxx.atTop_div_const hA
    have he : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / A))
        Filter.atBot (nhds 0) := by
      have hc := Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      change Filter.Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / A)))
        Filter.atBot (nhds 0) at hc
      simpa only [neg_div] using hc
    have hc := he.const_mul (A / 2)
    simpa [G] using hc
  have hneg_int : MeasureTheory.IntegrableOn h (Set.Iic (-z)) MeasureTheory.volume :=
    hglobal.integrableOn
  have hneg_eval : (∫ x in Set.Iic (-z), h x) =
      A / 2 * Real.exp (-z ^ 2 / A) := by
    have heval := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto
      hcontGz hderiv_neg hneg_int htendG
    calc
      (∫ x in Set.Iic (-z), h x) = G (-z) - 0 := heval
      _ = A / 2 * Real.exp (-z ^ 2 / A) := by
        dsimp [G]
        simp only [neg_sq, sub_zero]
  -- Split the two-sided tail into disjoint half-lines.
  have htail_eq : t = Set.Iic (-z) ∪ Set.Ici z := by
    ext x
    constructor
    · intro hx
      change z ≤ |x| at hx
      by_cases hx0 : 0 ≤ x
      · right
        change z ≤ x
        simpa [abs_of_nonneg hx0] using hx
      · left
        change x ≤ -z
        have hxneg : x < 0 := lt_of_not_ge hx0
        rw [abs_of_neg hxneg] at hx
        linarith
    · intro hx
      change z ≤ |x|
      rcases hx with hx | hx
      · change x ≤ -z at hx
        have hxnonpos : x ≤ 0 := by linarith
        rw [abs_of_nonpos hxnonpos]
        linarith
      · change z ≤ x at hx
        have hxnonneg : 0 ≤ x := by linarith
        rw [abs_of_nonneg hxnonneg]
        exact hx
  have hdisj : Disjoint (Set.Iic (-z)) (Set.Ici z) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    change x ≤ -z at hx
    change z ≤ x at hx'
    linarith
  have h_integrable : MeasureTheory.IntegrableOn h t MeasureTheory.volume := by
    rw [htail_eq]
    exact hneg_int.union hpos_h
  have hneg : (∫ x in Set.Iic (-z), h x) = ∫ x in Set.Ici z, g x := by
    calc
      (∫ x in Set.Iic (-z), h x) = A / 2 * Real.exp (-z ^ 2 / A) := hneg_eval
      _ = ∫ x in Set.Ici z, g x := hpos_eval.symm
  have hpos_eq : (∫ x in Set.Ici z, h x) = ∫ x in Set.Ici z, g x := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ici
    intro x hx
    change z ≤ x at hx
    have hx0 : 0 ≤ x := by linarith
    dsimp [g, h]
    rw [abs_of_nonneg hx0]
  have h_integral : (∫ x in t, h x) = A * Real.exp (-z ^ 2 / A) := by
    rw [htail_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ici hneg_int hpos_h,
      hneg, hpos_eq, hpos_eval]
    ring
  constructor
  · simpa [h, t] using h_integrable
  · simpa [h, t] using h_integral

end OpenMathHelpers

/-- The two-sided tail bound for a centered Gaussian of variance `σ²` used in `lem:R1moments`,
S lines 2613–2616, with the variance and exponent corrected by KS-E36. Durrett,
Theorem 1.2.6, is derived by density comparison and weighted-tail integration
by antiderivatives. -/
theorem measureReal_abs_ge_le_of_hasLaw_gaussianReal_provider {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (σ : ℝ≥0) (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal 0 (σ ^ 2)) P) (z : ℝ) (hz : 0 < z) :
    P.real {ω | z ≤ |X ω|} ≤
      Real.sqrt (2 / Real.pi) * ((σ : ℝ) / z) * Real.exp (-(z ^ 2) / (2 * (σ : ℝ) ^ 2)) := by
  have hs : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hσ)
  have ht : MeasurableSet {x : ℝ | z ≤ |x|} := by measurability
  -- Transfer the tail event along the law of X.
  have hmeasure : P {ω | z ≤ |X ω|} =
      gaussianReal 0 (σ ^ 2) {x : ℝ | z ≤ |x|} := by
    change P (X ⁻¹' {x : ℝ | z ≤ |x|}) = _
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable ht]
  have hprob : P.real {ω | z ≤ |X ω|} =
      ∫ x in {x : ℝ | z ≤ |x|}, gaussianPDFReal 0 (σ ^ 2) x := by
    change (P {ω | z ≤ |X ω|}).toReal = _
    rw [hmeasure]
    exact OpenMathHelpers.measureReal_gaussianReal_eq_integral 0 hv
  let A : ℝ := 2 * (σ : ℝ) ^ 2
  let C : ℝ := (Real.sqrt (2 * Real.pi * (σ : ℝ) ^ 2))⁻¹
  let g : ℝ → ℝ := fun x =>
    (C / z) * (|x| * Real.exp (-x ^ 2 / A))
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpdf (x : ℝ) : gaussianPDFReal 0 (σ ^ 2) x =
      C * Real.exp (-x ^ 2 / A) := by
    rw [ProbabilityTheory.gaussianPDFReal_def 0 (σ ^ 2)]
    simp only [NNReal.coe_pow, sub_zero]
    rfl
  have hweight :=
    OpenMathHelpers.integrableOn_and_integral_abs_mul_exp_neg_sq_div_tail
      (A := A) (z := z) hA hz
  have hfi : MeasureTheory.IntegrableOn (gaussianPDFReal 0 (σ ^ 2))
      {x : ℝ | z ≤ |x|} MeasureTheory.volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal (μ := (0 : ℝ)) (v := σ ^ 2)).integrableOn
  have hgi : MeasureTheory.IntegrableOn g {x : ℝ | z ≤ |x|}
      MeasureTheory.volume := by
    dsimp [g]
    exact hweight.1.const_mul (C / z)
  have hg_eval : (∫ x in {x : ℝ | z ≤ |x|}, g x) =
      (C / z) * (A * Real.exp (-z ^ 2 / A)) := by
    dsimp [g]
    rw [MeasureTheory.integral_const_mul, hweight.2]
  -- On the tail, multiply the density by the factor |x| / z ≥ 1.
  have hpoint : ∀ x ∈ {x : ℝ | z ≤ |x|}, gaussianPDFReal 0 (σ ^ 2) x ≤ g x := by
    intro x hx
    change z ≤ |x| at hx
    rw [hpdf]
    have hratio : 1 ≤ |x| / z := by
      apply (le_div_iff₀ hz).2
      simpa using hx
    have hmul : Real.exp (-x ^ 2 / A) ≤ (|x| / z) * Real.exp (-x ^ 2 / A) := by
      simpa using mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg _)
    calc
      C * Real.exp (-x ^ 2 / A) ≤ C * ((|x| / z) * Real.exp (-x ^ 2 / A)) :=
        mul_le_mul_of_nonneg_left hmul hC
      _ = g x := by
        dsimp [g]
        field_simp [hz.ne']
  have hint : (∫ x in {x : ℝ | z ≤ |x|}, gaussianPDFReal 0 (σ ^ 2) x) ≤
      ∫ x in {x : ℝ | z ≤ |x|}, g x := by
    apply MeasureTheory.integral_mono_ae hfi hgi
    filter_upwards [MeasureTheory.ae_restrict_mem ht] with x hx
    exact hpoint x hx
  -- Simplify the normalizing constant.
  have hsqrt : Real.sqrt (2 * Real.pi * (σ : ℝ) ^ 2) =
      Real.sqrt (2 * Real.pi) * (σ : ℝ) := by
    rw [show 2 * Real.pi * (σ : ℝ) ^ 2 = (2 * Real.pi) * (σ : ℝ) ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hs.le]
  have hQ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hprod : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) / Real.pi)]
    have heq : (2 / Real.pi) * (2 * Real.pi) = (2 : ℝ) ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [heq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hconst : C * A = Real.sqrt (2 / Real.pi) * (σ : ℝ) := by
    calc
      C * A = (2 * (σ : ℝ) ^ 2) / (Real.sqrt (2 * Real.pi) * (σ : ℝ)) := by
        dsimp [C, A]
        rw [hsqrt]
        ring
      _ = (2 * (σ : ℝ)) / Real.sqrt (2 * Real.pi) := by
        field_simp [hQ.ne', hs.ne']
      _ = Real.sqrt (2 / Real.pi) * (σ : ℝ) := by
        apply (div_eq_iff hQ.ne').2
        calc
          2 * (σ : ℝ) =
              (Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi)) * (σ : ℝ) := by
            rw [hprod]
          _ = Real.sqrt (2 / Real.pi) * (σ : ℝ) * Real.sqrt (2 * Real.pi) := by ring
  rw [hprob]
  calc
    (∫ x in {x : ℝ | z ≤ |x|}, gaussianPDFReal 0 (σ ^ 2) x) ≤
        ∫ x in {x : ℝ | z ≤ |x|}, g x := hint
    _ = (C / z) * (A * Real.exp (-z ^ 2 / A)) := hg_eval
    _ = (C * A / z) * Real.exp (-z ^ 2 / A) := by ring
    _ = (Real.sqrt (2 / Real.pi) * (σ : ℝ) / z) * Real.exp (-z ^ 2 / A) := by
      rw [hconst]
    _ = Real.sqrt (2 / Real.pi) * ((σ : ℝ) / z) *
        Real.exp (-(z ^ 2) / (2 * (σ : ℝ) ^ 2)) := by
      dsimp [A]
      ring

end GaussianAnalysis
