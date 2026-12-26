module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The cumulative weight in the log ratio (S, `eq:fplusfminus`, lines 567–569).
The guarded queue input supplies integrability and positivity at each endpoint. -/
noncomputable abbrev cumulativeWeight {θ : Ioi (0 : ℝ)} (f : Y0 θ) (x : ℝ) : ℝ :=
  queueWeightIntegral unitTemperature (queueInput f) x

end PathLaws.KS.TiltedShockLawLocal

end
