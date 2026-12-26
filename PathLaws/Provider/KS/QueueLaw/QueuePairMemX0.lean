module

public import PathLaws.Provider.KS.QueueLaw.QueueDAux

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal
open QueueLawAux (queue_departure_mem_ckpz)

/-- The output pair in S, `eq:Ddef`, belongs to the pinned space of `eq:X0thetadef`. -/
theorem queuePair_mem_X0_provider {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    (f.1.1, ⟨d unitTemperature (queueInput f), queue_departure_mem_ckpz f⟩) ∈ X0 θ := by
  exact QueueLawAux.queuePair_mem_X0 f

end PathLaws.KS

end
