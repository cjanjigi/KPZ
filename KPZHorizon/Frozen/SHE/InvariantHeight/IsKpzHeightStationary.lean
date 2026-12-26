module

public import KPZHorizon.Frozen.SHE.InvariantHeight.KpzHeightEvolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace KPZHorizon

/-- Joint stationarity in H `joint_invar`: the measurable common-noise
evolution preserves the law of the entire pinned height tuple. -/
def is_kpz_height_stationary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (ν : Measure (HeightSlopeState lam)) [IsProbabilityMeasure ν] : Prop :=
  ∀ t : ℝ≥0,
    Measurable (fun p : Ω × HeightSlopeState lam => S p.1 t p.2) ∧
    Measure.map (fun p : Ω × HeightSlopeState lam => S p.1 t p.2) (P.prod ν) = ν

end KPZHorizon

end
