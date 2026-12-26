module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The workload 𝒮_θ for the drifted pair f (S, `eq:Sdef`, lines 1092–1097).
For f = (B₁ − θ id, B₂ + θ id), its kernel includes the drift 2θ(y − x). -/
noncomputable def queueS (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) : ℝ :=
  q unitTemperature (queueInput f) x

end PathLaws.KS

end
