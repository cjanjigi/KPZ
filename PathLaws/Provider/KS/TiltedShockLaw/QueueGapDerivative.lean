module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.TiltedShockLaw.ReanchoredWeight
public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace PathLaws.KS.TiltedShockLawLocal
open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

private theorem queue_departure_eq {θ : Ioi (0 : ℝ)} (f : Y0 θ) (x : ℝ) :
    d unitTemperature (queueInput f) x =
      f.1.1.1 x + Real.log (queueWeightIntegral unitTemperature (queueInput f) x) -
        Real.log (queueWeightIntegral unitTemperature (queueInput f) 0) := by
  rw [d, q_eq_log_weightIntegral, q_eq_log_weightIntegral]
  have hB : (queueInput f).1.1 0 = 0 := (queueInput f).1.1.2
  have hY : (queueInput f).1.2 0 = 0 := (queueInput f).1.2.2
  simp only [hB, hY, sub_self, zero_add, show unitTemperature.1 = 1 from rfl, inv_one, one_mul]
  change f.1.2.1 x + (f.1.1.1 x - f.1.2.1 x + _) - _ = _
  ring

/-- The queue output gap is continuously differentiable with reciprocal derivative
(S, `eq:deriv-intro`). -/
theorem queue_gap_derivative_provider (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    let p := queueD θ f
    let d := gap p.1.1 p.1.2
    ContDiff ℝ 1 d ∧ ∀ x : ℝ,
      IntegrableOn (queueKernel unitTemperature (queueInput f).1.1 (queueInput f).1.2 x) (Iic x) ∧
      0 < reanchoredWeight f x ∧
      HasDerivAt d (reanchoredWeight f x)⁻¹ x := by
  have hI (y : ℝ) := ((queueInput f).2.2 y).2
  -- Differentiate the logarithm of the positive cumulative weight.
  have hd (x : ℝ) : HasDerivAt (gap (queueD θ f).1.1 (queueD θ f).1.2)
      (reanchoredWeight f x)⁻¹ x := by
    have h := ((hasDerivAt_integral_Iic (continuous_queueWeight _ _ _)
      (fun y => (hI y).1) x).log (hI x).2.ne').sub_const
        (Real.log (queueWeightIntegral unitTemperature (queueInput f) 0))
    convert h using 1
    · funext z
      change d unitTemperature (queueInput f) z - f.1.1.1 z = _
      rw [queue_departure_eq, queueWeightIntegral]; ring
    · change (queueIntegral unitTemperature (queueInput f) x)⁻¹ =
        queueWeight unitTemperature (queueInput f).1.1 (queueInput f).1.2 x /
          queueWeightIntegral unitTemperature (queueInput f) x
      rw [queueIntegral_eq_weightIntegral, mul_inv_rev, ← Real.exp_neg, div_eq_mul_inv, mul_comm]
      unfold queueWeight
      rw [← mul_neg, neg_sub]
  -- Continuity follows from the continuous positive cumulative weight.
  have hc : Continuous (fun x => (reanchoredWeight f x)⁻¹) := by
    have hw : Continuous (queueWeightIntegral unitTemperature (queueInput f)) :=
      continuous_integral_Iic (continuous_queueWeight _ _ _) (fun y => (hI y).1)
    have he : Continuous (fun x => Real.exp (unitTemperature.1 *
        ((queueInput f).1.1 x - (queueInput f).1.2 x))) := by fun_prop
    have hp : Continuous (fun x => queueIntegral unitTemperature (queueInput f) x) := by
      simp_rw [queueIntegral_eq_weightIntegral]
      exact he.mul hw
    exact hp.inv₀ (fun x => ((queueInput f).2.2 x).1.2.ne')
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩, ?_⟩
  · convert hc using 1
    funext x
    exact (hd x).deriv
  · intro x
    exact ⟨((queueInput f).2.2 x).1.1, ((queueInput f).2.2 x).1.2, hd x⟩

end PathLaws.KS.TiltedShockLawLocal
end
