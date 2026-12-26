module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace KPZErgodicity

open Filter
open scoped NNReal

def sampledPositiveInfinity (T : Set ℝ≥0) : Filter T :=
  Filter.comap (fun t : T => t.1) atTop

end KPZErgodicity

end
