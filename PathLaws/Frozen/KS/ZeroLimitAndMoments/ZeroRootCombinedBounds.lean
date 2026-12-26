-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelope
import PathLaws.Provider.KS.ZeroLimitAndMoments.ZeroRootCombinedBounds

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The combined root bounds in `eq:btbd`, S lines 2247–2255, with the lower
error corrected by KS-E34. Combine the signed bounds using M ≥ 0 and use
strict monotonicity when the intercept is zero. -/
theorem zero_root_combined_bounds (θ ε : ℝ) (J : deviationFiniteLocus θ ε) (b : ℝ)
    (hθ : 0 < θ) (hε : 0 < ε) (hεθ : ε < 2 * θ)
    (hMono : StrictMono J.val) (hb : J.val b = 0) :
    let M := deviationEnvelope θ ε J;
    -M / (2 * θ - ε) + min (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε)) ≤ b ∧
    b ≤ M / (2 * θ - ε) + max (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.zero_root_combined_bounds_provider θ ε J b hθ hε hεθ hMono hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
