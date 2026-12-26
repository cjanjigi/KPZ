module

public import KPZErgodicity.Frozen.Main.Synchronization.SampledOrbitDatum
public import KPZErgodicity.Frozen.Main.Synchronization.SampledInitialDataClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def globalAttractorBasin {Ω : Type*} (theta : ℝ → Ω → Ω)
    (lam : ℝ) (T : Set ℝ≥0) : Set (Ω → AppendixCExtension.State) :=
  {g | ∃ f : Ω → AppendixCExtension.Profile,
    (∀ ω, AppendixCExtension.normalize (f ω) = g ω) ∧
    ∀ ω, sampledOrbitDatum theta T f ω ∈ sampledInitialDataClass lam T}

end KPZErgodicity

end
