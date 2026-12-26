module

public import KPZErgodicity.Frozen.Main.Synchronization.SampledInitialDatumType
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum

@[expose] public section

namespace KPZErgodicity

open scoped NNReal

def sampledInitialDatum (T : Set ℝ≥0) (f : AppendixC.InitialDatum) :
    SampledInitialDatum T :=
  fun t => f ⟨-(t.1 : ℝ), neg_nonpos.mpr t.1.property⟩

end KPZErgodicity

end
