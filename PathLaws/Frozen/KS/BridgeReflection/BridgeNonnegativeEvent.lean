module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The event `{X_r ≥ 0 for all r ∈ (s,t)}` in `eq:Gepslimit` of
Dunlap–Sørensen, lines 1760–1762. -/
def bridgeNonnegativeEvent (s t : ℝ) : Set C(Set.Icc s t, ℝ) :=
  {X | ∀ r : Set.Ioo s t, 0 ≤ X ⟨r, r.property.1.le, r.property.2.le⟩}

end PathLaws.KS
