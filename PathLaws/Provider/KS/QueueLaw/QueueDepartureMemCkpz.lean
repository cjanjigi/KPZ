module

public import PathLaws.Provider.KS.QueueLaw.QueueDAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The departure in S, `eq:Ddef`, belongs to the KPZ height space. -/
theorem queue_departure_mem_ckpz_provider {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    d unitTemperature (queueInput f) ∈ ckpz := by
  exact QueueLawAux.queue_departure_mem_ckpz f

end PathLaws.KS

end
