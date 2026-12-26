module

public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The recovery integrand in H `itm:SHEBuseevolve`, on its strict
Green time domain; the first cocycle endpoint is unrestricted. -/
noncomputable def sheBusemannRecoveryIntegrand
    (G : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) (b : ContinuousCocycle)
    (s x r t y : ℝ) (hrt : r < t) (z : ℝ) : ℝ :=
  Real.exp (b ((s,x),(r,z))) * G ⟨(r,z,t,y), hrt⟩

end KPZHorizon

end
