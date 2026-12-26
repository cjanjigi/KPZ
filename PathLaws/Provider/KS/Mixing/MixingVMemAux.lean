module

public import PathLaws.Frozen.KS.Mixing.MixingV

@[expose] public section

namespace PathLaws.KS

/-- The factor-two bounds for the log-sum in S `eq:Vdef`. -/
theorem mixing_log_sum_bounds (a b : ℝ) :
    max a b - Real.log 2 ≤ Real.log ((Real.exp a + Real.exp b) / 2) ∧
    Real.log ((Real.exp a + Real.exp b) / 2) ≤ max a b := by
  -- Each exponential is bounded by the exponential of the maximum.
  have ha : Real.exp a ≤ Real.exp (max a b) := Real.exp_le_exp.mpr (le_max_left _ _)
  have hb : Real.exp b ≤ Real.exp (max a b) := Real.exp_le_exp.mpr (le_max_right _ _)
  -- Conversely, the sum contains the exponential of the maximum.
  have hm : Real.exp (max a b) ≤ Real.exp a + Real.exp b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; have := Real.exp_pos a; linarith
    · rw [max_eq_left h]; have := Real.exp_pos b; linarith
  have hpos : 0 < (Real.exp a + Real.exp b) / 2 := by positivity
  constructor
  · have h := Real.log_le_log (by positivity : 0 < Real.exp (max a b) / 2)
      (by linarith : Real.exp (max a b) / 2 ≤ (Real.exp a + Real.exp b) / 2)
    simpa [Real.log_div, Real.log_exp] using h
  · have h := Real.log_le_log hpos
      (by linarith : (Real.exp a + Real.exp b) / 2 ≤ Real.exp (max a b))
    simpa only [Real.log_exp] using h

end PathLaws.KS

end
