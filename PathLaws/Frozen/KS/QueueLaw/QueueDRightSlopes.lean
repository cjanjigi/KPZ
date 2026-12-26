-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import PathLaws.Frozen.KS.QueueLaw.HasRightSlope
import PathLaws.Provider.KS.QueueLaw.QueueDRightSlopes

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, `eq:Ddef`, lines 1066–1072. The two right-end slopes of the queue
output are −θ and θ. -/
-- Squeeze the log cumulative weight between rates near 2θ and add the slope −θ.
theorem queueD_right_slopes (θ : Ioi (0 : ℝ)) (f : Y0 θ) :
    has_right_slope (queueD θ f).1.1.1 (-θ.1) ∧
      has_right_slope (queueD θ f).1.2.1 θ.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queueD_right_slopes_provider θ f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
