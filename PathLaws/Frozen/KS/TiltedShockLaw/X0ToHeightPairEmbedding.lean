-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.X0ToHeightPair
import PathLaws.Provider.KS.TiltedShockLaw.X0ToHeightPairEmbedding

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The inclusion of 𝒳₀(θ) is a Borel embedding (S, `eq:X0thetadef`, lines 836–839). -/
theorem X0_toHeightPair_embedding (θ : Ioi (0 : ℝ)) :
    MeasurableEmbedding (X0.toHeightPair (θ := θ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.TiltedShockLawLocal.X0_toHeightPair_embedding_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.TiltedShockLawLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
