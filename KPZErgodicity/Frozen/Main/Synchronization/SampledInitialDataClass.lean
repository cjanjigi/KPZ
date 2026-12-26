module

public import KPZErgodicity.Frozen.Main.Synchronization.SampledInitialDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def sampledInitialDataClass (lam : ℝ) (T : Set ℝ≥0) : Set (SampledInitialDatum T) :=
  {f | ∃ F : AppendixC.InitialDatum,
    F ∈ AppendixC.initialDataClass lam ∧ sampledInitialDatum T F = f}

end KPZErgodicity

end
