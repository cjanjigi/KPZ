module

public import KPZErgodicity.Frozen.AppendixC.Extension.State
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import GreensCDRP.Frozen.SHE.SheSolutionValue

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def is_positive_time_borel_she_state (z : GreensCDRP.NormalizedGreenFunction)
    (t : AppendixC.PositiveReal) (g : ℝ → AppendixC.PositiveReal)
    (u : AppendixCExtension.State) : Prop :=
  ∃ d : ℝ,
    GreensCDRP.she_solution_value z 1 0 t.1 0 t.2 (fun x => (g x : ℝ)) d ∧
    ∀ x : ℝ, ∃ n : ℝ,
      GreensCDRP.she_solution_value z 1 0 t.1 x t.2 (fun y => (g y : ℝ)) n ∧
      u.1.1 x = n / d

end KPZErgodicity

end
