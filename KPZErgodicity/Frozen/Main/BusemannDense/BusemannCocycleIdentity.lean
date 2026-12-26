module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The additive identity for each signed cocycle in `cocycle`. -/
def busemann_cocycle_identity (b : SignedCocycle) : Prop :=
  ∀ (lam : ℝ) (sig : BusemannSign) (r x s y t z : ℝ),
    b lam sig ((r,x),(s,y)) + b lam sig ((s,y),(t,z)) =
      b lam sig ((r,x),(t,z))

end KPZErgodicity

end
