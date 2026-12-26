module

public import PathLaws.Frozen.KS.TiltedShockLaw.PositiveGapDerivative
import PathLaws.Provider.KS.TiltedShockLaw.Notation

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The normalized density of the tilt (S, `eq:RNderiv`, lines 535–539). -/
noncomputable def tiltDensity (θ : Ioi (0 : ℝ)) (p : positiveGapDerivative) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (2 * θ.1)) * gapDerivative p.1.1.1 p.1.2.1 0)

end PathLaws.KS.TiltedShockLawLocal

end
