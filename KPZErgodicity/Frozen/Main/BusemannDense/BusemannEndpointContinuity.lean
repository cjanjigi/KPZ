module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- In `main:Bus(e)` (`Bproc.cont`), each signed coordinate `B^{λ±}` is
continuous in the pair of space-time endpoints. -/
def busemann_endpoint_continuity (b : SignedCocycle) : Prop :=
  ∀ (lam : ℝ) (sig : BusemannSign),
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => b lam sig q)

end KPZErgodicity

end
