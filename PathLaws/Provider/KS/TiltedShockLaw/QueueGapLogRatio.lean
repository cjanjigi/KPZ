module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.TiltedShockLaw.CumulativeWeight
public import PathLaws.Frozen.KS.QueueLaw.QueueD

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The cumulative weight is integrable and positive, and its logarithmic ratio
is the queue output gap (S, `eq:fplusfminus`). -/
theorem queue_gap_log_ratio_provider (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    let w := queueWeight unitTemperature (queueInput f).1.1 (queueInput f).1.2
    let p := queueD θ f
    (∀ x : ℝ, IntegrableOn w (Iic x) ∧ 0 < cumulativeWeight f x) ∧
    ∀ x : ℝ, gap p.1.1 p.1.2 x = Real.log (cumulativeWeight f x / cumulativeWeight f 0) := by
  -- The ordered slopes provide finite positive past integrals.
  have hI (x : ℝ) := ((queueInput f).2.2 x).2
  refine ⟨fun x => hI x, fun x => ?_⟩
  -- Expand the queue and cancel the endpoint contribution.
  have hB : (queueInput f).1.1 0 = 0 := (queueInput f).1.1.2
  have hY : (queueInput f).1.2 0 = 0 := (queueInput f).1.2.2
  change d unitTemperature (queueInput f) x - f.1.1.1 x = _
  rw [d, q_eq_log_weightIntegral, q_eq_log_weightIntegral]
  simp only [hB, hY, sub_self, zero_add, show unitTemperature.1 = 1 from rfl, inv_one, one_mul]
  have hx : cumulativeWeight f x ≠ 0 := (hI x).2.ne'
  have h0 : cumulativeWeight f 0 ≠ 0 := (hI 0).2.ne'
  rw [Real.log_div hx h0]
  change f.1.2.1 x + (f.1.1.1 x - f.1.2.1 x + _) - _ - f.1.1.1 x = _
  ring

end PathLaws.KS.TiltedShockLawLocal

end
