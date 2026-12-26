-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.RationalBusemannSlopes
public import Mathlib.Topology.Algebra.Order.Archimedean
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Slopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The rational slope range is dense as required in `Omhat2`. -/
theorem dense_rationalBusemannSlopes : Dense rationalBusemannSlopes :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.dense_rationalBusemannSlopes_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
