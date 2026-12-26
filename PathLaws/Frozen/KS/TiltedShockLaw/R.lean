module

public import PathLaws.Frozen.KS.TiltedShockLaw.CumulativeWeight

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The normalized reciprocal R on the drifted Brownian input carrier
(S, `eq:Rdef`, lines 1365–1370, with the order in KS-E20). The queue input
carries integrability and positivity of the cumulative weight. -/
noncomputable def R (θ : Ioi (0 : ℝ)) (f : Y0 θ) : ℝ :=
  (1 / (2 * θ.1)) * (cumulativeWeight f 0)⁻¹

end PathLaws.KS.TiltedShockLawLocal

end
