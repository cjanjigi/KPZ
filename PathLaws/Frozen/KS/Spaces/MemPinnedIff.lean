-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.Spaces.Pinned
import PathLaws.Provider.KS.Spaces.MemPinnedIff

@[expose] public section

namespace PathLaws.KS

/-- Membership in the pinned height slice is vanishing at zero
(S, `eq:CKPZ0def`, lines 812–815). -/
theorem mem_pinned_iff (f : ↥GreensCDRP.ckpz) : f ∈ pinned ↔ f.1 0 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.mem_pinned_iff_provider f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
