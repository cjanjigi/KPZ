module

public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace KPZErgodicity

open scoped NNReal

abbrev PositiveSampledTime (T : Set ℝ≥0) := {t : ℝ≥0 // t ∈ T ∧ 0 < t}

end KPZErgodicity

end
