-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.Y
import PathLaws.Provider.KS.Spaces.YBorel

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- The Borel assertion for `eq:Ythetadef` (S, lines 850–855).
For each coordinate and end, test the slope to within 1/n for all rational points
beyond an integer cutoff depending on n. Use continuity away from zero to extend
the tests to each real tail. -/
theorem Y_borel (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (Y θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.Y_borel_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
