module

public import KPZErgodicity.Frozen.Main.Synchronization.GlobalAttractorBasin

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def samplewiseAttractorBasin {Ω : Type*} (theta : ℝ → Ω → Ω)
    (lam : ℝ) (T : Set ℝ≥0) (ω : Ω) : Set AppendixCExtension.State :=
  {h | ∃ g ∈ globalAttractorBasin theta lam T, g ω = h}

end KPZErgodicity

end
