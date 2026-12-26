-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueInput
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.QueueLaw.QueueDepartureMemCkpz
import PathLaws.Provider.KS.QueueLaw.QueuePairMemX0

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The output pair in S, `eq:Ddef`, belongs to the pinned space of `eq:X0thetadef`. -/
theorem queuePair_mem_X0 {θ : Ioi (0 : ℝ)} (f : Y0 θ) :
    (f.1.1, ⟨d unitTemperature (queueInput f), queue_departure_mem_ckpz f⟩) ∈ X0 θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queuePair_mem_X0_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
