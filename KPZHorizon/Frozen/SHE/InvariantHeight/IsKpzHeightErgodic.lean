module

public import KPZHorizon.Frozen.SHE.InvariantHeight.KpzHeightPathLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace KPZHorizon

open KPZErgodicity

/-- Joint time ergodicity in H `thm:Busedrift`.
The measurable forward path law has a stationary two-sided extension
whose events invariant under every fixed time shift are trivial. -/
-- ERRATUM KH-E2: use joint time ergodicity of the finite tuple.
def is_kpz_height_ergodic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (lam : Fin k → ℝ)
    (S : KpzHeightEvolution Ω lam)
    (ν : Measure (HeightSlopeState lam)) [IsProbabilityMeasure ν] : Prop :=
  ∃ hpath : Measurable
      (fun p : Ω × HeightSlopeState lam => fun t : ℝ≥0 => S p.1 t p.2),
    ∃ Q : Measure (ℝ → HeightSlopeState lam), IsProbabilityMeasure Q ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) Q Q) ∧
      MeasurePreserving
        (fun p : ℝ → HeightSlopeState lam => fun t : ℝ≥0 => p t)
        Q (kpzHeightPathLaw P lam S ν hpath) ∧
      ∀ A : Set (ℝ → HeightSlopeState lam), MeasurableSet A →
        (∀ r : ℝ, ∀ᵐ p ∂Q, tupleTimeShift r p ∈ A ↔ p ∈ A) → Q A = 0 ∨ Q A = 1

end KPZHorizon

end
