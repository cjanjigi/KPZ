module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import GreensCDRP.Frozen.SHE.SheGreen
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory

namespace KPZHorizon

open KPZErgodicity

/-- The joint coordinate sigma field in H `Zbeq`: all signed continuous
endpoint paths together with the continuous strict-time Green field. -/
@[instance_reducible]
def sheBusemannGreenSigma :
    MeasurableSpace (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ)) :=
  signedCocycleSigma.prod (borel C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))

end KPZHorizon

end
