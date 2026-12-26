module

public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The Green recovery of the exponential cocycle with arbitrary anchor in `NEBus2`. -/
def busemann_green_recovery (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle) : Prop :=
  ∀ (r t s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
    let g := signedRecoveryIntegrand z (b lam sig) s x r t y hrt
    Integrable g ∧ 0 < ∫ w, g w ∧
    Real.exp (b lam sig ((s,x),(t,y))) = ∫ w, g w

end KPZErgodicity

end
