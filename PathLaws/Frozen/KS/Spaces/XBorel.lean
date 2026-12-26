-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.X
import PathLaws.Provider.KS.Spaces.XBorel

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- The Borel assertion for `eq:Xthetadef` (S, lines 850–855).
Intersect 𝒴(θ) with the strict comparisons of the height difference at all
ordered rational pairs. Continuity gives weak monotonicity on the reals, and
two rationals strictly between any two real endpoints give strict increase. -/
theorem X_borel (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (X θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.X_borel_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
