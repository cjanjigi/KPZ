-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelope
import PathLaws.Provider.KS.ZeroLimitAndMoments.DeviationEnvelopeRational

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- The rational supremum represents `eq:Mdef`, S lines 2221–2225.
Use continuity and density of the rationals. -/
theorem deviationEnvelope_rational (θ ε : ℝ) (J : deviationFiniteLocus θ ε)
    (hJ : Continuous J.val) :
    deviationEnvelope θ ε J =
      sSup (range (fun q : ℚ => |J.val q - J.val 0 - 2 * θ * q| - ε * |(q : ℝ)|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.deviationEnvelope_rational_provider θ ε J hJ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
