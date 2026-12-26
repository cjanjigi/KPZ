module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import GaussianAnalysis.Frozen.KS.GaussianTail.StandardGaussianWeight

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OpenMathHelpers

/-- The unnormalised standard Gaussian weight. -/
noncomputable def tailWeight (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2)

/-- The boundary term in the Gaussian tail integration-by-parts identity. -/
noncomputable def tailMills (x : ℝ) : ℝ :=
  (x⁻¹ - (x ^ 3)⁻¹) * tailWeight x

/-- The integrand appearing after differentiating `tailMills`. -/
noncomputable def tailIntegrand (x : ℝ) : ℝ :=
  (1 - 3 / x ^ 4) * tailWeight x

lemma tailWeight_nonneg (x : ℝ) : 0 ≤ tailWeight x :=
  (Real.exp_pos _).le

lemma integrable_tailWeight : MeasureTheory.Integrable tailWeight := by
  have h : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : tailWeight = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x
    simp only [tailWeight]
    congr 1
    ring
  rw [heq]
  exact h

lemma continuous_tailWeight : Continuous tailWeight := by
  unfold tailWeight
  continuity

lemma hasDerivAt_tailWeight (x : ℝ) :
    HasDerivAt tailWeight (-x * tailWeight x) x := by
  have hq : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const 2 using 1 ; norm_num; ring
  have hcomp : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2))
      (Real.exp (-x ^ 2 / 2) * -x) x := hq.exp
  change HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2))
    (-x * Real.exp (-x ^ 2 / 2)) x
  convert hcomp using 1; ring

lemma hasDerivAt_tailMills (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt tailMills (-tailIntegrand x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv hx
  have h₂ := (hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hx)
  have h := (h₁.sub h₂).mul (hasDerivAt_tailWeight x)
  unfold tailMills tailIntegrand
  convert h using 1; norm_num; field_simp [hx]; ring

lemma tendsto_tailWeight :
    Filter.Tendsto tailWeight Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro b
    filter_upwards [Filter.eventually_ge_atTop (max b 1)] with x hx
    have hxb : b ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hs : 0 ≤ x * (x - 1) := mul_nonneg hx0 (by linarith)
    nlinarith
  have hq : Filter.Tendsto (fun x : ℝ => x ^ 2 / 2) Filter.atTop Filter.atTop :=
    hpow.atTop_div_const (by norm_num)
  have hlim : Filter.Tendsto
      ((fun x : ℝ => Real.exp (-x)) ∘ (fun x : ℝ => x ^ 2 / 2))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hq
  have heq : tailWeight =
      (fun x : ℝ => Real.exp (-x)) ∘ (fun x : ℝ => x ^ 2 / 2) := by
    funext x
    simp [tailWeight, neg_div]
  rw [heq]
  exact hlim

lemma tendsto_tailMills :
    Filter.Tendsto tailMills Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun x : ℝ => x ^ 3) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro b
    filter_upwards [Filter.eventually_ge_atTop (max b 1)] with x hx
    have hxb : b ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hs₁ : 0 ≤ x * (x - 1) := mul_nonneg hx0 (by linarith)
    have hs₂ : 0 ≤ x ^ 2 * (x - 1) := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  have h₁ : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h₃ : Filter.Tendsto (fun x : ℝ => (x ^ 3)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpow
  change Filter.Tendsto
    (fun x : ℝ => (x⁻¹ - (x ^ 3)⁻¹) * tailWeight x)
    Filter.atTop (nhds 0)
  simpa using (h₁.sub h₃).mul tendsto_tailWeight

lemma continuousOn_tailIntegrand :
    ContinuousOn tailIntegrand (Set.Ioi 0) := by
  have hdiv : ContinuousOn (fun x : ℝ => (3 : ℝ) / x ^ 4) (Set.Ioi 0) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 4)
    intro x hx
    exact pow_ne_zero 4 (ne_of_gt hx)
  exact (continuousOn_const.sub hdiv).mul continuous_tailWeight.continuousOn

lemma integrableOn_tailIntegrand (z : ℝ) (hz : 0 < z) :
    MeasureTheory.IntegrableOn tailIntegrand (Set.Ioi z) := by
  have hcont : ContinuousOn tailIntegrand (Set.Ioi z) :=
    continuousOn_tailIntegrand.mono (Set.Ioi_subset_Ioi hz.le)
  have hmeas :
      AEStronglyMeasurable tailIntegrand
        (MeasureTheory.volume.restrict (Set.Ioi z)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  let D : ℝ := 1 + 3 / z ^ 4
  have hcomp :
      MeasureTheory.IntegrableOn (fun x => D * tailWeight x) (Set.Ioi z) :=
    (integrable_tailWeight.const_mul D).integrableOn
  refine hcomp.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hz.trans hx
  have hpow : z ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hz.le hx.le 4
  have hdiv : 3 / x ^ 4 ≤ 3 / z ^ 4 := by
    have h := one_div_le_one_div_of_le (pow_pos hz 4) hpow
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (3 : ℝ) by norm_num)
    simpa [div_eq_mul_inv] using h'
  have ha : 0 ≤ 3 / x ^ 4 := by positivity
  have hb : 0 ≤ 3 / z ^ 4 := by positivity
  have hfactor : |1 - 3 / x ^ 4| ≤ 1 + 3 / z ^ 4 := by
    rw [abs_le]
    constructor <;> nlinarith
  calc
    ‖tailIntegrand x‖ = |1 - 3 / x ^ 4| * tailWeight x := by
      simp [tailIntegrand, Real.norm_eq_abs,
        abs_of_nonneg (tailWeight_nonneg x)]
    _ ≤ (1 + 3 / z ^ 4) * tailWeight x :=
      mul_le_mul_of_nonneg_right hfactor (tailWeight_nonneg x)
    _ = D * tailWeight x := by rfl

/-- The Gaussian tail integration-by-parts identity, obtained by taking finite
intervals and passing to the limit. -/
lemma integral_tailIntegrand (z : ℝ) (hz : 0 < z) :
    (∫ x in Set.Ioi z, tailIntegrand x) = tailMills z := by
  have heq (A : ℝ) (hA : z ≤ A) :
      (∫ x in z..A, tailIntegrand x) = tailMills z - tailMills A := by
    have hpos : ∀ x ∈ Set.uIcc z A, 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le hA] at hx
      exact hz.trans_le hx.1
    have hsub : Set.uIcc z A ⊆ Set.Ioi 0 := hpos
    have hderiv : ∀ x ∈ Set.uIcc z A,
        HasDerivAt tailMills (-tailIntegrand x) x := by
      intro x hx
      exact hasDerivAt_tailMills x (ne_of_gt (hpos x hx))
    have hint : IntervalIntegrable tailIntegrand MeasureTheory.volume z A :=
      (continuousOn_tailIntegrand.mono hsub).intervalIntegrable
    have hcal := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint.neg
    rw [intervalIntegral.integral_neg] at hcal
    linarith
  have hlim : Filter.Tendsto (fun A => ∫ x in z..A, tailIntegrand x)
      Filter.atTop (nhds (∫ x in Set.Ioi z, tailIntegrand x)) := by
    simpa only [id_eq] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi z
        (integrableOn_tailIntegrand z hz) Filter.tendsto_id)
  have heq' : (fun A => ∫ x in z..A, tailIntegrand x) =ᶠ[Filter.atTop]
      (fun A => tailMills z - tailMills A) :=
    (Filter.eventually_ge_atTop z).mono (fun A hA => heq A hA)
  have hlim₂ : Filter.Tendsto (fun A => tailMills z - tailMills A)
      Filter.atTop (nhds (∫ x in Set.Ioi z, tailIntegrand x)) :=
    hlim.congr' heq'
  have hlim₃ : Filter.Tendsto (fun A => tailMills z - tailMills A)
      Filter.atTop (nhds (tailMills z)) := by
    simpa using tendsto_const_nhds.sub tendsto_tailMills
  exact tendsto_nhds_unique hlim₂ hlim₃

lemma tailMills_le_integral (z : ℝ) (hz : 0 < z) :
    tailMills z ≤ ∫ x in Set.Ioi z, tailWeight x := by
  calc
    tailMills z = ∫ x in Set.Ioi z, tailIntegrand x :=
      (integral_tailIntegrand z hz).symm
    _ ≤ ∫ x in Set.Ioi z, tailWeight x := by
      refine MeasureTheory.integral_mono_ae
        (integrableOn_tailIntegrand z hz)
        integrable_tailWeight.integrableOn ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hz.trans hx
      have hw : 0 ≤ tailWeight x := tailWeight_nonneg x
      have hr : 0 ≤ 3 / x ^ 4 := by positivity
      dsimp [tailIntegrand]
      nlinarith [mul_nonneg hr hw]

end OpenMathHelpers

/-- The lower bound for the standard Gaussian tail integral used in the proof of `eq:m2pC2bd`,
S lines 2417–2421 (Durrett, Theorem 1.2.6). -/
theorem mul_standardGaussianWeight_le_integral_Ioi_provider (z : ℝ) (hz : 0 < z) :
    IntegrableOn standardGaussianWeight (Set.Ioi z) ∧
      (z⁻¹ - (z ^ 3)⁻¹) * standardGaussianWeight z ≤
        (∫ u in Set.Ioi z, standardGaussianWeight u) := by
  constructor
  · change IntegrableOn OpenMathHelpers.tailWeight (Set.Ioi z)
    exact OpenMathHelpers.integrable_tailWeight.integrableOn
  · change OpenMathHelpers.tailMills z ≤
      ∫ u in Set.Ioi z, OpenMathHelpers.tailWeight u
    exact OpenMathHelpers.tailMills_le_integral z hz

end GaussianAnalysis

end
