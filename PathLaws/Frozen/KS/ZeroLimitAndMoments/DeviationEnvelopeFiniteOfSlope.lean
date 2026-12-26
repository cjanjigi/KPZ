-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationFiniteLocus
import PathLaws.Provider.KS.ZeroLimitAndMoments.DeviationEnvelopeFiniteOfSlope

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The slope and continuity imply finiteness in `eq:Mdef`, S lines 2213–2225.
The deviation divided by |x| tends to zero at both ends. Use the ε penalty
on the tails and continuity on the remaining compact interval. -/
theorem deviationEnvelope_finite_of_slope (J : ℝ → ℝ) (θ ε : ℝ) (hε : 0 < ε)
    (hJ : Continuous J)
    (hSlope : hasTwoEndSlopes (2 * θ) J) :
    J ∈ deviationFiniteLocus θ ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.deviationEnvelope_finite_of_slope_provider J θ ε hε hJ hSlope
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
