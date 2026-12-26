module

public import PathLaws.Frozen.KS.Spaces.SpatialTranslate
public import GreensCDRP.Frozen.Assumptions.ICM

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- S, eq. (taudef) and eq. (CKPZdef): a wider Gaussian controls translation. -/
theorem spatialTranslate_mem_provider (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialTranslate x f.1 ∈ GreensCDRP.ckpz := by
  refine ⟨f.2.1.comp (continuous_const.add continuous_id), ?_⟩
  intro a ha
  let g := fun z : ℝ => ENNReal.ofReal (Real.exp (-(a / 2 * z ^ 2)) * Real.exp (f.1 z))
  -- Bound the translated Gaussian by a wider Gaussian before shifting the integral.
  calc
    _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (a * x ^ 2)) * g (y + x) := by
      apply lintegral_mono
      intro y
      dsimp [g, spatialTranslate]
      rw [add_comm x y]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc, ← Real.exp_add (a * x ^ 2)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha.le (sq_nonneg (y - x))]
    _ = ENNReal.ofReal (Real.exp (a * x ^ 2)) * ∫⁻ z, g z := by
      rw [lintegral_add_right_eq_self (fun z => ENNReal.ofReal (Real.exp (a * x ^ 2)) * g z) x,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.2.2 (a / 2) (by positivity))

end PathLaws.KS

end
