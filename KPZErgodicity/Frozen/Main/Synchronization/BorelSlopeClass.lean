module

public import KPZErgodicity.Frozen.Main.Synchronization.HasSlopeGrowth
public import KPZErgodicity.Frozen.AppendixC.InitialData.LocallyBoundedLog
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def borelSlopeClass (lam : ℝ) : Set (ℝ → AppendixC.PositiveReal) :=
  {g | Measurable g ∧ AppendixC.locally_bounded_log g ∧ has_slope_growth g lam}

end KPZErgodicity

end
