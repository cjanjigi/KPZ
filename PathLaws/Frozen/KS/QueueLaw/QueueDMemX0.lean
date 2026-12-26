-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
import PathLaws.Provider.KS.QueueLaw.QueueDMemX0

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, `eq:Ddef`, lines 1066–1072. Both output paths are pinned and have their
prescribed end slopes, and their height difference is strictly increasing. -/
-- Use both slope limits and pinning, then differentiate the positive cumulative weight.
theorem queueD_mem_X0 (θ : Ioi (0 : ℝ)) (f : Y0 θ) : (queueD θ f).1 ∈ X0 θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queueD_mem_X0_provider θ f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
