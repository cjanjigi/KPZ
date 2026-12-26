module

public import PathLaws.Frozen.KS.TiltedShockLaw.PositiveGapDerivative
import PathLaws.Frozen.KS.TiltedShockLaw.MeasurableGapDerivative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PathLaws.Provider.KS.TiltedShockLaw.Instances
import all PathLaws.Provider.KS.TiltedShockLaw.ContinuousGap

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The derivative locus for the density in S, `eq:RNderiv`, lines 535–539, is Borel. -/
theorem measurableSet_positiveGapDerivative_provider : MeasurableSet positiveGapDerivative :=
  (((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_const)
    (measurableSet_of_differentiableAt_with_param ℝ continuous_gap) |>.inter
      (measurableSet_lt measurable_const (measurable_gapDerivative 0))

end PathLaws.KS.TiltedShockLawLocal

end
