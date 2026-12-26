-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueD
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPair
public import PathLaws.Provider.KS.Spaces.SpatialCenterY0
import PathLaws.Provider.KS.QueueLaw.QueueDSpatialCenter

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, Lemma 2.13 (`lem:Dshift`, lines 1157–1173).
The queue intertwines recentering of the input and output at any x. -/
-- Translate y ↦ x + y in each past integral and cancel the common normalization.
theorem queueD_spatialCenter (θ : Ioi (0 : ℝ)) (f : Y0 θ) (x : ℝ) :
    spatialCenterPair x (queueD θ f).1 =
      (queueD θ ⟨spatialCenterPair x f.1, spatialCenter_Y0_provider θ x f.1 f.2.1⟩).1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queueD_spatialCenter_provider θ f x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
