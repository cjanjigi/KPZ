module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Provider.KS.TiltedShockLaw.Notation

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The locus where the derivative in the tilt exists and is positive
(S, `eq:RNderiv` and `eq:deriv-intro`, lines 535–539 and 557–575). -/
def positiveGapDerivative : Set (HeightState × HeightState) :=
  {p | DifferentiableAt ℝ (gap p.1.1 p.2.1) 0 ∧ 0 < gapDerivative p.1.1 p.2.1 0}

end PathLaws.KS.TiltedShockLawLocal

end
