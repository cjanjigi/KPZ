-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
import PathLaws.Provider.KS.QueueLaw.NuThetaX0

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, `eq:alwaysinX0`, lines 1081–1087. The queue law is a probability on
pinned height pairs and gives full mass to 𝒳₀(θ). -/
-- Push the full-mass Brownian input through the measurable map into 𝒳₀(θ).
theorem nuTheta_X0 (θ : Ioi (0 : ℝ)) :
    IsProbabilityMeasure (nuTheta θ) ∧ nuTheta θ (range (X0.toHeightPair (θ := θ))) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.nuTheta_X0_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
