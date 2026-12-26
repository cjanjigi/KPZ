-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.BridgeNonnegativeEvent
import PathLaws.Provider.KS.BridgeReflection.BridgeNonnegativeSurvival

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The bridge survival probability on the open time interval, in exponential
form from the reflection identity in `eq:Gepslimit` of Dunlap–Sørensen,
lines 1760–1764. -/
theorem bridge_nonnegative_survival (t s x y : ℝ) (hst : s < t) :
    (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)).real (bridgeNonnegativeEvent s t) =
      if 0 ≤ x ∧ 0 ≤ y then 1 - Real.exp (-2 * x * y / (t - s)) else 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.bridge_nonnegative_survival_provider t s x y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

-- FROZEN_ANCHOR_SUFFIX_END
