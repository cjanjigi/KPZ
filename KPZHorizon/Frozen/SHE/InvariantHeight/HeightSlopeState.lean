module

public import KPZHorizon.Frozen.SHE.InvariantHeight.HeightDriftCondition
public import PathLaws.Frozen.KH.Queues.PinnedPath

@[expose] public section

open PathLaws.Queues

namespace KPZHorizon

/-- The pinned height state space of H `joint_invar` and
`eqn:SHE_drift_cond_intro`, with the specified deterministic slope vector.
The measurable space is inherited from the existing product of pinned paths. -/
-- ERRATUM KH-E1: every coordinate has height zero at the origin.
abbrev HeightSlopeState {k : ℕ} (lam : Fin k → ℝ) :=
  {F : Fin k → PinnedPath // ∀ i, height_drift_condition (F i).1 (lam i)}

end KPZHorizon

end
