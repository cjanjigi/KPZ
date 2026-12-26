-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.X0
import PathLaws.Provider.KS.Spaces.X0Borel

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- The Borel assertion for `eq:X0thetadef` (S, lines 850–855).
Intersect 𝒳(θ) with the preimages of the closed pinned slice under both projections. -/
theorem X0_borel (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (X0 θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.X0_borel_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
