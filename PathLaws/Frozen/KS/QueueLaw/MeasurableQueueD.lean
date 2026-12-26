-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
import PathLaws.Provider.KS.QueueLaw.MeasurableQueueD

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, `eq:Ddef` and Definition 2.9, lines 1066–1079. The queue is Borel on
the KS input carrier and takes values in the Borel output carrier. -/
-- Transfer KH queue measurability using the continuous-path evaluation coordinates.
theorem measurable_queueD (θ : Ioi (0 : ℝ)) : Measurable (queueD θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.measurable_queueD_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
