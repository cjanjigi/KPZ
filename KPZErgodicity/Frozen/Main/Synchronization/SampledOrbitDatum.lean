module

public import KPZErgodicity.Frozen.Main.Synchronization.SampledInitialDatumType
public import KPZErgodicity.Frozen.AppendixC.Extension.Profile

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def sampledOrbitDatum {Ω : Type*} (theta : ℝ → Ω → Ω) (T : Set ℝ≥0)
    (f : Ω → AppendixCExtension.Profile) (ω : Ω) : SampledInitialDatum T :=
  fun t x => ⟨(f (theta (-(t.1 : ℝ)) ω)).1 x,
    (f (theta (-(t.1 : ℝ)) ω)).2.2.1 x⟩

end KPZErgodicity

end
