module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import GaussianAnalysis.Frozen.KS.GaussianTail.StandardGaussianWeight

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The upper bound for the standard Gaussian tail integral underlying the application in
`lem:R1moments`, S lines 2613–2616 (Durrett, Theorem 1.2.6). -/
theorem integral_Ioi_standardGaussianWeight_le_provider (z : ℝ) (hz : 0 < z) :
    IntegrableOn standardGaussianWeight (Set.Ioi z) ∧
      (∫ u in Set.Ioi z, standardGaussianWeight u) ≤ z⁻¹ * standardGaussianWeight z := by
  change IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Set.Ioi z) ∧
    (∫ u in Set.Ioi z, Real.exp (-u ^ 2 / 2)) ≤ z⁻¹ * Real.exp (-z ^ 2 / 2)
  have hgauss : Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by
    have h : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
      _root_.integrable_exp_neg_mul_sq (by norm_num)
    have heq : (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
        (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by
      funext u
      congr 1
      ring
    exact heq ▸ h
  have hInt : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Set.Ioi z) :=
    hgauss.integrableOn
  let K : ℝ := Real.exp (-z ^ 2 / 2) * Real.exp (z ^ 2)
  have hpoint (u : ℝ) :
      Real.exp (-u ^ 2 / 2) ≤ K * Real.exp ((-z) * u) := by
    have hexponent : -u ^ 2 / 2 ≤ (-z ^ 2 / 2 + z ^ 2) + (-z) * u := by
      nlinarith [sq_nonneg (u - z)]
    calc
      Real.exp (-u ^ 2 / 2)
          ≤ Real.exp ((-z ^ 2 / 2 + z ^ 2) + (-z) * u) :=
        Real.exp_le_exp.mpr hexponent
      _ = K * Real.exp ((-z) * u) := by
        dsimp [K]
        rw [Real.exp_add, Real.exp_add]
  have hexpInt : IntegrableOn (fun u : ℝ => Real.exp ((-z) * u)) (Set.Ioi z) :=
    _root_.integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) z
  have hgInt : IntegrableOn (fun u : ℝ => K * Real.exp ((-z) * u)) (Set.Ioi z) :=
    hexpInt.const_mul K
  have hexpEval :
      (∫ u in Set.Ioi z, Real.exp ((-z) * u)) =
        Real.exp ((-z) * z) / z := by
    simpa only [neg_div_neg_eq] using
      (_root_.integral_exp_mul_Ioi (a := -z) (neg_lt_zero.mpr hz) z)
  have hprod : Real.exp (z ^ 2) * Real.exp ((-z) * z) = 1 := by
    rw [← Real.exp_add]
    have hzero : z ^ 2 + (-z) * z = 0 := by ring
    rw [hzero, Real.exp_zero]
  refine ⟨hInt, ?_⟩
  calc
    (∫ u in Set.Ioi z, Real.exp (-u ^ 2 / 2))
        ≤ (∫ u in Set.Ioi z, K * Real.exp ((-z) * u)) :=
      setIntegral_mono_ae hInt hgInt
        (Filter.Eventually.of_forall (fun u => hpoint u))
    _ = K * (Real.exp ((-z) * z) / z) := by
      rw [integral_const_mul, hexpEval]
    _ = z⁻¹ * Real.exp (-z ^ 2 / 2) *
        (Real.exp (z ^ 2) * Real.exp ((-z) * z)) := by
      dsimp [K]
      ring
    _ = z⁻¹ * Real.exp (-z ^ 2 / 2) := by
      rw [hprod, mul_one]

end GaussianAnalysis

end
