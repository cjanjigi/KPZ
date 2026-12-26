module

public import PathLaws.Frozen.KS.TiltedShockLaw.TiltDensity
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableGapDerivative

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The normalized density in S, `eq:RNderiv`, lines 535–539, is Borel. -/
theorem measurable_tiltDensity_provider (θ : Ioi (0 : ℝ)) : Measurable (tiltDensity θ) :=
  ((measurable_const.mul (measurable_gapDerivative 0)).ennreal_ofReal).comp measurable_subtype_coe

end PathLaws.KS.TiltedShockLawLocal

end
