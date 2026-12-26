-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ShockCenter.ShockZero
import PathLaws.Provider.KS.ShockCenter.ShockZeroContinuous

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The crossing coordinate is continuous on 𝒳(θ) (S, `eq:bfdef`, lines 1142–1146).
Bracket the crossing by two points and use continuity of evaluation to preserve both signs. -/
theorem shockZero_continuous (θ : Set.Ioi (0 : ℝ)) :
    Continuous (fun p : ↥(X θ) => shockZero θ p.1 p.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.shockZero_continuous_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
