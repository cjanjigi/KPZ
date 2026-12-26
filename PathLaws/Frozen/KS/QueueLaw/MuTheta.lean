module

public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import PathLaws.Brownian.DriftedLawsExistence
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The law μ_ρ on pinned KPZ heights (S, `def:muthetadef`, lines 1036–1047). -/
noncomputable def muTheta (ρ : ℝ) : Measure HeightState :=
  brownianHeightLaw
    (existsUnique_two_sided_brownian_with_drift_law_provider 1 0 zero_lt_one).exists.choose ρ

end PathLaws.KS

end
