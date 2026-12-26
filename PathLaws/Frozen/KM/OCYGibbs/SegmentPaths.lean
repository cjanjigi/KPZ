module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

abbrev SegmentPaths (a b : ℝ) := C(Set.Icc a b, ℝ)

end PathLaws.Polymer.OCY

end
