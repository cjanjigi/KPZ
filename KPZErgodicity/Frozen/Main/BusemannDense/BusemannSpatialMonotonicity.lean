module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The two spatial order chains for the signed cocycle in `Busmono`. -/
def busemann_spatial_monotonicity (b : SignedCocycle) : Prop :=
  ∀ t x y mu lam : ℝ, x < y → mu < lam →
    b mu .minus ((t,x),(t,y)) ≤ b mu .plus ((t,x),(t,y)) ∧
    b mu .plus ((t,x),(t,y)) ≤ b lam .minus ((t,x),(t,y)) ∧
    b lam .minus ((t,x),(t,y)) ≤ b lam .plus ((t,x),(t,y)) ∧
    b mu .plus ((t,y),(t,x)) ≤ b mu .minus ((t,y),(t,x)) ∧
    b lam .minus ((t,y),(t,x)) ≤ b mu .plus ((t,y),(t,x)) ∧
    b lam .plus ((t,y),(t,x)) ≤ b lam .minus ((t,y),(t,x))

end KPZErgodicity

end
