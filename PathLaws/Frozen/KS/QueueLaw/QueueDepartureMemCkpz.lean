-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput
import PathLaws.Provider.KS.QueueLaw.QueueDepartureMemCkpz

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The departure in S, `eq:Ddef`, belongs to the KPZ height space. -/
theorem queue_departure_mem_ckpz {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    d unitTemperature (queueInput f) ∈ ckpz :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queue_departure_mem_ckpz_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
