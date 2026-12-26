-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import PathLaws.Provider.KS.Spaces.Instances

public import PathLaws.Frozen.KS.Spaces.Pinned
import PathLaws.Provider.KS.Spaces.PinnedClosed

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped ENNReal Topology PathLaws.KS.SpaceInstances


/-- The slice in S, `eq:CKPZ0def`, lines 812–815, is closed.
Evaluation at zero is continuous by compact-open evaluation of the exponential
profile followed by the logarithm on the positive reals. Take the preimage of {0}. -/
theorem pinned_closed : IsClosed pinned :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.pinned_closed_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
