-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.V
import PathLaws.Provider.KS.Spaces.VBorel

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- The Borel assertion for `eq:Vthetadef` (S, lines 850–855).
Test the quotient by |x| at rational points on both tails using reciprocal
integer tolerances and integer cutoffs. Continuity extends the tests to real tails. -/
theorem V_borel (θ : Set.Ioi (0 : ℝ)) : MeasurableSet (V θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.V_borel_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
