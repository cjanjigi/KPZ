-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelope
import PathLaws.Provider.KS.ZeroLimitAndMoments.ZeroRootSignedBounds

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The signed bounds in `eq:positivepart`, `eq:negativepart` and the following root
estimates, S lines 2231–2253. Bound the deviation by its supremum, then use
monotonicity to get the sign of the root and divide by the positive slopes. -/
theorem zero_root_signed_bounds (θ ε : ℝ) (J : deviationFiniteLocus θ ε) (b : ℝ)
    (hθ : 0 < θ) (hε : 0 < ε) (hεθ : ε < 2 * θ)
    (hMono : StrictMono J.val) (hb : J.val b = 0) :
    let M := deviationEnvelope θ ε J;
    (∀ x : ℝ, 0 ≤ x →
      -M + (2 * θ - ε) * x ≤ J.val x - J.val 0 ∧
      J.val x - J.val 0 ≤ M + (2 * θ + ε) * x) ∧
    (∀ x : ℝ, x ≤ 0 →
      -M + (2 * θ + ε) * x ≤ J.val x - J.val 0 ∧
      J.val x - J.val 0 ≤ M + (2 * θ - ε) * x) ∧
    (J.val 0 < 0 →
      (-M - J.val 0) / (2 * θ + ε) ≤ b ∧ b ≤ (M - J.val 0) / (2 * θ - ε)) ∧
    (0 < J.val 0 →
      (-M - J.val 0) / (2 * θ - ε) ≤ b ∧ b ≤ (M - J.val 0) / (2 * θ + ε)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.zero_root_signed_bounds_provider θ ε J b hθ hε hεθ hMono hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
