module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The fixed-time plus profile in H `itm:BuseBM`. Suppressing the sign
is justified for each deterministic direction by `itm:SHEBuseP0`. -/
-- ERRATUM KH-E32: the Brownian marginal uses the plus version at a fixed direction.
def sheBusemannSpatialProfile (b : SignedCocycle) (t lam : ℝ) : C(ℝ, ℝ) :=
  ⟨fun y => b lam .plus ((t,0),(t,y)),
    (b lam .plus).continuous.comp (by fun_prop)⟩

end KPZHorizon

end
