module

public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace KPZErgodicity

open scoped NNReal

abbrev SampledInitialDatum (T : Set ℝ≥0) := T → ℝ → AppendixC.PositiveReal

end KPZErgodicity

end
