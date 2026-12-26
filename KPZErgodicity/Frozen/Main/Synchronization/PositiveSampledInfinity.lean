module

public import KPZErgodicity.Frozen.Main.Synchronization.PositiveSampledTime
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped NNReal

def positiveSampledInfinity (T : Set ℝ≥0) : Filter (PositiveSampledTime T) :=
  Filter.comap (fun t : PositiveSampledTime T => t.1) atTop

end KPZErgodicity

end
