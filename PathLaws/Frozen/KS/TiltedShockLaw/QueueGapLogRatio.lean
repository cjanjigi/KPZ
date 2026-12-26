-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.TiltedShockLaw.CumulativeWeight
public import PathLaws.Frozen.KS.QueueLaw.QueueD
import PathLaws.Provider.KS.TiltedShockLaw.QueueGapLogRatio

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The cumulative weight is integrable and positive at every endpoint, and its
logarithmic ratio gives the output gap (S, `eq:fplusfminus`, lines 562–570).
Use the ordered left slopes for the past integral and cancel the drifted input
gap against the endpoint factor in the queue's logarithm. -/
theorem queue_gap_log_ratio (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    let w := queueWeight unitTemperature (queueInput f).1.1 (queueInput f).1.2
    let p := queueD θ f
    (∀ x : ℝ, IntegrableOn w (Iic x) ∧ 0 < cumulativeWeight f x) ∧
    ∀ x : ℝ, gap p.1.1 p.1.2 x = Real.log (cumulativeWeight f x / cumulativeWeight f 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.queue_gap_log_ratio_provider θ f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
