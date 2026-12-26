module

public import KPZErgodicity.Frozen.Main.Synchronization.AttractorProfile
public import KPZErgodicity.Frozen.AppendixC.Extension.State

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def is_attractor_state (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (f : AppendixCExtension.State) : Prop :=
  ∀ x : ℝ, f.1.1 x = attractorProfile b lam sig x

end KPZErgodicity

end
