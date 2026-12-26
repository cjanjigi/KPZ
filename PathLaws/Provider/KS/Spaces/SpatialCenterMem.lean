module

public import PathLaws.Frozen.KS.Spaces.SpatialCenter
public import PathLaws.Provider.KS.Spaces.SpatialTranslateMem

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem spatialTranslate_mem (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialTranslate x f.1 ∈ GreensCDRP.ckpz :=
  spatialTranslate_mem_provider x f

/-- S, eq. (pidef) and eq. (CKPZ0def): translate and subtract the value at x. -/
theorem spatialCenter_mem_provider (x : ℝ) (f : ↥GreensCDRP.ckpz) :
    spatialCenter x f.1 ∈ GreensCDRP.ckpz := by
  have ht := spatialTranslate_mem x f
  refine ⟨ht.1.sub continuous_const, ?_⟩
  intro a ha
  -- Subtracting the height at x scales the Gaussian integral by a finite constant.
  calc
    _ = ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-f.1 x)) *
        ENNReal.ofReal (Real.exp (-(a * y ^ 2)) * Real.exp (spatialTranslate x f.1 y)) := by
      apply lintegral_congr
      intro y
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [show spatialCenter x f.1 y = spatialTranslate x f.1 y + -f.1 x from sub_eq_add_neg ..,
        Real.exp_add]
      ring
    _ < ∞ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ht.2 a ha)

end PathLaws.KS

end
