module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaExistsUnique

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The tilted law ν̂_θ on pinned pairs (S, `eq:RNderiv`, lines 535–539). -/
noncomputable def nuHatTheta (θ : Ioi (0 : ℝ)) : Measure (HeightState × HeightState) :=
  (nuHatTheta_existsUnique θ).exists.choose

end PathLaws.KS.TiltedShockLawLocal

end
