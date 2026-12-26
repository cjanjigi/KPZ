module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import PathLaws.Provider.KS.TiltedShockLaw.Notation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PathLaws.Provider.KS.TiltedShockLaw.Instances
import all PathLaws.Provider.KS.TiltedShockLaw.ContinuousGap

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS.TiltedShockLawLocal

/-- The gap derivative has a Borel readout at each point (S, `eq:deriv-intro`, lines 570–575). -/
theorem measurable_gapDerivative_provider (x : ℝ) :
    Measurable (fun p : HeightState × HeightState => gapDerivative p.1.1 p.2.1 x) :=
  (measurable_deriv_with_param continuous_gap).comp
    (((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_const)

end PathLaws.KS.TiltedShockLawLocal

end
