module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open Filter MeasureTheory Set MeasureTheory.Measure
open scoped BigOperators ENNReal Interval Topology

namespace PathLaws.Analysis

noncomputable section

/-- A polynomial is bounded by a positive exponential, using `Real.pow_div_factorial_le_exp`.

This Lean derivation supports the omitted majorant calculation in Kozlowski's Fubini
paragraph following the intermediate Mellin–Barnes representation. Each Mellin–Barnes
call site must still establish domination for its exchange. -/
theorem pow_le_exponential (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t)^m ≤ ((m.factorial : ℝ) / δ^m * Real.exp δ) * Real.exp (δ * t) := by
  have h := Real.pow_div_factorial_le_exp (x := δ * (1 + t)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [mul_comm ((1 + t)^m)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h


/-- Exponential decay in absolute value is integrable, using `integrableOn_exp_mul_Iic`
and `integrableOn_exp_mul_Ioi`.

This Lean derivation supports the omitted majorant calculation in Kozlowski's Fubini
paragraph following the intermediate Mellin–Barnes representation. Each Mellin–Barnes
call site must still establish domination for its exchange. -/
theorem exp_abs_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => Real.exp (-d * |t|)) := by
  rw [← integrableOn_univ, ← union_compl_self (Iic (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hd 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos ht]
    congr 1
    ring
  · rw [compl_Iic]
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos ht]

/-- Finite-dimensional exponential decay is integrable, using `Integrable.fintype_prod`
and `exp_abs_integrable`.

This Lean derivation supports the omitted majorant calculation in Kozlowski's Fubini
paragraph following the intermediate Mellin–Barnes representation. Each Mellin–Barnes
call site must still establish domination for its exchange. -/
theorem integrable_exp_sum {n : ℕ} (C : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : Fin n → ℝ => C * Real.exp (-d * ∑ i, |x i|)) := by
  have hi : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-d * |x i|)) :=
    Integrable.fintype_prod (fun _ => exp_abs_integrable hd)
  simpa only [← Real.exp_sum, ← Finset.mul_sum] using hi.const_mul C

/-- Polynomial weights preserve scalar exponential integrability, using
`pow_le_exponential`, `exp_abs_integrable`, and `Integrable.mono'`.

This Lean derivation supports the omitted majorant calculation in Kozlowski's Fubini
paragraph following the intermediate Mellin–Barnes representation. Each Mellin–Barnes
call site must still establish domination for its exchange. -/
theorem integrable_pow_mul_exp_abs (m : ℕ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ => (1 + |x|)^m * Real.exp (-d * |x|)) := by
  -- Absorb the polynomial into an exponential with half the decay rate.
  let K : ℝ := (m.factorial : ℝ) / (d / 2)^m * Real.exp (d / 2)
  have hhalf : 0 < d / 2 := by positivity
  refine ((exp_abs_integrable hhalf).const_mul K).mono' ?_ ?_
  · exact (((continuous_const.add continuous_id.abs).pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id.abs))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    -- Combine the polynomial estimate with exponential decay.
    have hp := pow_le_exponential m hhalf (abs_nonneg x)
    have hb := mul_le_mul_of_nonneg_right hp (le_of_lt (Real.exp_pos (-d * |x|)))
    calc
      _ ≤ (K * Real.exp (d / 2 * |x|)) * Real.exp (-d * |x|) := hb
      _ = K * Real.exp (-(d / 2) * |x|) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- Polynomial weights preserve finite-dimensional exponential integrability, using
`pow_le_exponential`, `integrable_exp_sum`, and `Integrable.mono'`.

This Lean derivation supports the omitted majorant calculation in Kozlowski's Fubini
paragraph following the intermediate Mellin–Barnes representation. Each Mellin–Barnes
call site must still establish domination for its exchange. -/
theorem integrable_pow_mul_exp_sum {n : ℕ} (m : ℕ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : Fin n → ℝ => (1 + ‖x‖)^m * Real.exp (-d * ∑ i, |x i|)) := by
  let K : ℝ := (m.factorial : ℝ) / (d / 2)^m * Real.exp (d / 2)
  have hhalf : 0 < d / 2 := by positivity
  refine (integrable_exp_sum K hhalf).mono' ?_ ?_
  · fun_prop
  · filter_upwards with x
    have hs : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (by intros; positivity)
    -- The finite-dimensional sup norm is bounded by the sum of coordinate norms.
    have hn : ‖x‖ ≤ ∑ i, |x i| := by
      apply (pi_norm_le_iff_of_nonneg hs).2
      intro i
      simpa only [Real.norm_eq_abs] using
        (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j))
          (Finset.mem_univ i))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp := pow_le_exponential m hhalf hs
    have hp' : (1 + ‖x‖)^m ≤ K * Real.exp (d / 2 * ∑ i, |x i|) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) m).trans hp
    have hb := mul_le_mul_of_nonneg_right hp' (le_of_lt (Real.exp_pos (-d * ∑ i, |x i|)))
    calc
      _ ≤ (K * Real.exp (d / 2 * ∑ i, |x i|)) * Real.exp (-d * ∑ i, |x i|) := hb
      _ = K * Real.exp (-(d / 2) * ∑ i, |x i|) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

end
end PathLaws.Analysis
