-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.X

import PathLaws.Provider.KS.ShockCenter.ShockZeroExistsUnique

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The profile difference has a unique zero (S, `eq:bfdef`, lines 1142–1146).
Its slopes give opposite signs, and continuity and strict monotonicity give the result. -/
theorem shock_zero_existsUnique (θ : Set.Ioi (0 : ℝ))
    (p : ↥ckpz × ↥ckpz) (hp : p ∈ X θ) :
    ∃! b : ℝ, p.2.1 b - p.1.1 b = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.shock_zero_existsUnique_provider θ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
