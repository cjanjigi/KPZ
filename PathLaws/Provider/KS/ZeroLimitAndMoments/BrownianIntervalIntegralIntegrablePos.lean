module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.BrownianIntervalIntegral

@[expose] public section

namespace PathLaws.KS

open MeasureTheory Set

/-- In `lem:R1moments`, the exponential integrand is integrable and its integral
on the nondegenerate interval is positive. -/
theorem brownian_intervalIntegral_integrable_pos_provider (lambda : Ioi (0 : ℝ))
    (f : C(ℝ, ℝ)) :
    IntegrableOn (fun y => Real.exp (f y + (lambda : ℝ) * y)) (Icc (-1) 0) ∧
      0 < (brownianIntervalIntegral lambda f).val := by
  -- Continuity on the compact interval gives integrability.
  have hint := (brownianIntervalIntegral lambda f).property
  refine ⟨hint, ?_⟩
  -- The continuous exponential attains a strictly positive minimum.
  have hc : Continuous (fun y => Real.exp (f y + (lambda : ℝ) * y)) :=
    Real.continuous_exp.comp (f.continuous.add (continuous_const.mul continuous_id))
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-1 : ℝ) 0).Nonempty from ⟨0, by simp⟩) hc.continuousOn
  have hpos : 0 < Real.exp (f x + (lambda : ℝ) * x) := Real.exp_pos _
  -- Integrating the constant minimum gives a positive lower bound.
  change 0 < ∫ y in Icc (-1 : ℝ) 0, Real.exp (f y + (lambda : ℝ) * y)
  have hconst : IntegrableOn (fun _ : ℝ => Real.exp (f x + (lambda : ℝ) * x))
      (Icc (-1) 0) := integrableOn_const (by simp [Real.volume_Icc])
  have hbound := integral_mono_ae hconst hint
    (ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => hmin hy))
  have hval : (∫ _ in Icc (-1 : ℝ) 0, Real.exp (f x + (lambda : ℝ) * x)) =
      Real.exp (f x + (lambda : ℝ) * x) := by
    simp [Measure.real, Real.volume_Icc]
  rw [hval] at hbound
  exact lt_of_lt_of_le hpos hbound

end PathLaws.KS

end
