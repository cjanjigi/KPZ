module

public import GreensCDRP.Frozen.Assumptions.CKPZ

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory
open scoped ENNReal

/-- The constant translate `f + c` of a KPZ height profile, as used in
Dunlap–Sørensen, `prop:projected-feller` (lines 900–903). -/
noncomputable def addHeightConstant (f : ↥ckpz) (c : ℝ) : ↥ckpz := by
  refine ⟨fun x => f.1 x + c, f.2.1.add continuous_const, ?_⟩
  intro a ha
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp c) *
        ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x)) := by
      apply lintegral_congr
      intro x
      rw [Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ac_rfl
    _ < ∞ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.2.2 a ha)

end PathLaws.KS

end
