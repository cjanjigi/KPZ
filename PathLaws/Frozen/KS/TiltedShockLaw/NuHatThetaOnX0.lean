module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatTheta

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The law ν̂_θ read on 𝒳₀(θ) (S, `lem:nuhatexpectation`, lines 1175–1179). -/
noncomputable def nuHatThetaOnX0 (θ : Ioi (0 : ℝ)) : Measure (X0 θ) :=
  (nuHatTheta θ).comap X0.toHeightPair

end PathLaws.KS.TiltedShockLawLocal

end
