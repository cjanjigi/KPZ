-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.BridgeReflection.G
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.BridgeNonnegativeEvent
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
import PathLaws.Provider.KS.BridgeReflection.HeatMulBridgeNonnegativeSurvival

/-! # Brownian bridge reflection in Dunlap–Sørensen -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.KS

/-- The free heat kernel times the bridge survival probability equals the
killed heat kernel, the second identity in `eq:Gepslimit` of Dunlap–Sørensen,
lines 1760–1764. -/
theorem heat_mul_bridge_nonnegative_survival (t s x y : ℝ) (hst : s < t) :
    G ⟨t - s, sub_pos.mpr hst⟩ (x - y) *
        (bridgeLaw t x s y hst : Measure C(Set.Icc s t, ℝ)).real (bridgeNonnegativeEvent s t) =
      GPlus t x s y hst :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.heat_mul_bridge_nonnegative_survival_provider t s x y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

-- FROZEN_ANCHOR_SUFFIX_END
