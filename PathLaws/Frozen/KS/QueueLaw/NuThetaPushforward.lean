-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import Mathlib.Probability.HasLaw
import PathLaws.Provider.KS.QueueLaw.NuThetaPushforward

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, Definition 2.9, lines 1075–1084. The input on 𝒴₀(θ) has the
independent drifted Brownian product as its pinned ambient law, and its queue
pushforward is ν_θ. -/
-- Both Brownian slope events have full mass, so restriction preserves the product law.
theorem nuTheta_pushforward (θ : Ioi (0 : ℝ)) :
    HasLaw (Y0.toHeightPair (θ := θ)) ((muTheta (-θ.1)).prod (muTheta θ.1))
      (queueBrownianInput θ) ∧
    HasLaw (X0.toHeightPair ∘ queueD θ) (nuTheta θ) (queueBrownianInput θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.nuTheta_pushforward_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
