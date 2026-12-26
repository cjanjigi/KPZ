module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The target positive density tuple in H `thm:SHE_Buse_unique`.
The fixed deterministic directions use the plus version. The approved
`Zbeq` scaling transports the joint original-noise tuple law to beta. -/
-- ERRATUM KH-E34: the identified law consists of exponentiated Busemann profiles.
noncomputable def sheBusemannDensityTuple {k : ℕ}
    (β : PathLaws.Queues.PositiveTemperature) (lam : Fin k → ℝ)
    (b : SignedCocycle) : C(ℝ, Fin k → ℝ) :=
  ⟨fun x i => Real.exp (sheScaledBusemann β b (lam i) .plus ((0,0),(0,x))),
    by fun_prop⟩

end KPZHorizon

end
