module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The left and right slope limits of the signed cocycle in `Buscont`. -/
def busemann_signed_side_limits (b : SignedCocycle) : Prop :=
  ∀ (s x t y lam : ℝ) (sig : BusemannSign),
    Tendsto (fun mu : ℝ => b mu sig ((s,x),(t,y))) (𝓝[<] lam)
      (𝓝 (b lam .minus ((s,x),(t,y)))) ∧
    Tendsto (fun mu : ℝ => b mu sig ((s,x),(t,y))) (𝓝[>] lam)
      (𝓝 (b lam .plus ((s,x),(t,y))))

end KPZErgodicity

end
