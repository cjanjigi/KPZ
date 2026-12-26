module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev TriangleCoordinates (N : ℕ) := (Σ k : Fin N, Fin (k.1 + 1)) → ℝ

end PathLaws.Polymer.OCY

end
