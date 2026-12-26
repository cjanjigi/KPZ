module

public import KPZErgodicity.Frozen.Main.Synchronization.PositiveProfile
public import KPZErgodicity.Frozen.Main.Synchronization.HasSlopeGrowth
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def state_has_slope_growth (f : AppendixCExtension.State) (lam : ℝ) : Prop :=
  ∀ g : AppendixCExtension.Profile, AppendixCExtension.normalize g = f →
    has_slope_growth (positiveProfile g) lam

end KPZErgodicity

end
