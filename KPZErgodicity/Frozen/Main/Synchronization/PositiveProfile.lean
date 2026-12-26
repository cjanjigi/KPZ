module

public import KPZErgodicity.Frozen.AppendixC.Extension.Profile
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def positiveProfile (f : AppendixCExtension.Profile) : ℝ → AppendixC.PositiveReal :=
  fun x => ⟨f.1 x, f.2.2.1 x⟩

end KPZErgodicity

end
