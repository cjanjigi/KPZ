module

public import KPZHorizon.Frozen.SHE.InvariantHeight.KpzHeightEvolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace KPZHorizon

/-- The forward joint height-path law of H `joint_invar`.
The path readout is measurable for the product sigma algebra. -/
-- ERRATUM KH-E1: separate the whole initial tuple from the shared noise.
noncomputable def kpzHeightPathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (ν : Measure (HeightSlopeState lam)) [IsProbabilityMeasure ν]
    (_hpath : Measurable
      (fun p : Ω × HeightSlopeState lam => fun t : ℝ≥0 => S p.1 t p.2)) :
    Measure (ℝ≥0 → HeightSlopeState lam) :=
  Measure.map (fun p : Ω × HeightSlopeState lam => fun t : ℝ≥0 => S p.1 t p.2)
    (P.prod ν)

end KPZHorizon

end
