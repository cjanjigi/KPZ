module

public import PathLaws.Frozen.KS.QueueLaw.QueueD

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The queue formula and its finite positive integrals (S, `eq:Ddef`). -/
theorem queueD_apply_provider (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) :
    let p := queueInput f
    let kernel := queueKernel unitTemperature p.1.1 p.1.2
    let I := queueIntegral unitTemperature p
    IntegrableOn (kernel x) (Iic x) ∧ IntegrableOn (kernel 0) (Iic 0) ∧
      0 < I x ∧ 0 < I 0 ∧
      ((queueD θ f).1.1.1 x, (queueD θ f).1.2.1 x) =
        (f.1.1.1 x, f.1.2.1 x + Real.log (I x / I 0)) := by
  -- The queue input supplies finite positive integrals at every endpoint.
  have hx := ((queueInput f).2.2 x).1
  have h0 := ((queueInput f).2.2 0).1
  refine ⟨hx.1, h0.1, hx.2, h0.2, ?_⟩
  -- Evaluate the departure and combine its logarithms.
  change (f.1.1.1 x, d unitTemperature (queueInput f) x) = _
  rw [d, q, q, Real.log_div (ne_of_gt (show 0 < queueIntegral unitTemperature (queueInput f) x from hx.2)) (ne_of_gt (show 0 < queueIntegral unitTemperature (queueInput f) 0 from h0.2))]
  simp only [unitTemperature, inv_one, one_mul]
  congr 1
  change f.1.2.1 x + _ - _ = _
  ring

end PathLaws.KS

end
