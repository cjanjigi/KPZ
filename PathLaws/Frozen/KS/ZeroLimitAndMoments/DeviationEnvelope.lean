module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationFiniteLocus

@[expose] public section

open Set

namespace PathLaws.KS

/-- The envelope M in `eq:Mdef`, S lines 2221–2225, on its finite locus. -/
noncomputable def deviationEnvelope (θ ε : ℝ) (J : deviationFiniteLocus θ ε) : ℝ :=
  sSup (range (fun x : ℝ => |J.val x - J.val 0 - 2 * θ * x| - ε * |x|))

end PathLaws.KS

end
