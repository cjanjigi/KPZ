module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The law ν_θ read on 𝒳₀(θ) (S, `eq:alwaysinX0`, lines 1081–1086,
and `lem:nuhatexpectation`, lines 1175–1179). -/
noncomputable def nuThetaOnX0 (θ : Ioi (0 : ℝ)) : Measure (X0 θ) :=
  (nuTheta θ).comap X0.toHeightPair

end PathLaws.KS.TiltedShockLawLocal

end
