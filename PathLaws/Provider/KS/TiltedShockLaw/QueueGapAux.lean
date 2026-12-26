module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.TiltedShockLaw.CumulativeWeight
public import PathLaws.Frozen.KS.TiltedShockLaw.ReanchoredWeight
public import PathLaws.Frozen.KS.QueueLaw.QueueD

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

private theorem queueGap_hasDerivAt (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) :
    HasDerivAt (gap (queueD θ f).1.1 (queueD θ f).1.2) (reanchoredWeight f x)⁻¹ x := by
  have hI (y : ℝ) := ((queueInput f).2.2 y).2
  have hd := (hasDerivAt_integral_Iic (continuous_queueWeight _ _ _) (fun y => (hI y).1) x).log
    (hI x).2.ne'
  have h := hd.sub_const (Real.log (cumulativeWeight f 0))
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

end PathLaws.KS.TiltedShockLawLocal

end
