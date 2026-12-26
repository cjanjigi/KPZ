-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.RationalBusemannSlopes
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Slopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The rational instance of the countable slope index in `Omhat2`. -/
theorem countable_rationalBusemannSlopes : Countable rationalBusemannSlopes :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.countable_rationalBusemannSlopes_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
