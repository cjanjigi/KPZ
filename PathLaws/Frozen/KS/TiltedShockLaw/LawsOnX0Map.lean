-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.TiltedShockLaw.NuThetaOnX0
public import PathLaws.Frozen.KS.TiltedShockLaw.NuHatThetaOnX0
import PathLaws.Provider.KS.TiltedShockLaw.LawsOnX0Map

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The two laws on 𝒳₀(θ) push forward to their ambient versions
(S, `eq:alwaysinX0` and `eq:nuhatexpectation`, lines 1081–1086 and 1175–1186). -/
theorem lawsOnX0_map (θ : Ioi (0 : ℝ)) :
    (nuThetaOnX0 θ).map X0.toHeightPair = nuTheta θ ∧
      (nuHatThetaOnX0 θ).map X0.toHeightPair = nuHatTheta θ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.lawsOnX0_map_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
