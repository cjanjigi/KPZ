module

public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

abbrev InputPaths (N : ℕ) := Fin (N + 1) → C(ℝ≥0, ℝ)

end PathLaws.Polymer.OCY

end
