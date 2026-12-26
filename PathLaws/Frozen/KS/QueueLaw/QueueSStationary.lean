-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.QueueS
public import PathLaws.Frozen.KS.QueueLaw.QueueBrownianInput
public import PathLaws.Frozen.KS.Spaces.SpatialTranslate
public import Mathlib.Probability.IdentDistrib
import PathLaws.Provider.KS.QueueLaw.QueueSStationary

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S, `eq:Sdef`, lines 1092–1097. The process 𝒮_θ is stationary under spatial
translations, as a law on the real coordinate process. -/
-- Translate the past integration variable and use stationarity of Brownian increments.
theorem queueS_stationary (θ : Ioi (0 : ℝ)) (a : ℝ) :
    IdentDistrib (spatialTranslate a ∘ queueS θ) (queueS θ)
      (queueBrownianInput θ) (queueBrownianInput θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.queueS_stationary_provider θ a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
