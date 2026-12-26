module

public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.AppendixC.Extension.State

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

abbrev AttractorFamily := ℝ → BusemannSign → AppendixCExtension.State

end KPZErgodicity

end
