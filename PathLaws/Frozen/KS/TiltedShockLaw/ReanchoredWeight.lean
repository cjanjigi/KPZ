module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The reanchored cumulative weight (S, `eq:deriv-intro`, lines 570–573).
The guarded queue input supplies integrability and positivity at each endpoint. -/
noncomputable abbrev reanchoredWeight {θ : Ioi (0 : ℝ)} (f : Y0 θ) (x : ℝ) : ℝ :=
  queueIntegral unitTemperature (queueInput f) x

end PathLaws.KS.TiltedShockLawLocal

end
