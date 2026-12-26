-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaOnX0
import PathLaws.Provider.KS.TiltedShockLaw.LawsOnX0Probability

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The two laws in S, `eq:nuhatexpectation`, lines 1175–1186, are probabilities on 𝒳₀(θ). -/
theorem lawsOnX0_probability (θ : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (nuThetaOnX0 θ) ∧ IsProbabilityMeasure (nuHatThetaOnX0 θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.lawsOnX0_probability_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
