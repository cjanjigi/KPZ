module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.RationalBusemannSlopes
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

namespace KPZErgodicity

/-- The rational cast range is countable, as required for a choice of slope set in `Omhat2`. -/
theorem countable_rationalBusemannSlopes_provider : Countable rationalBusemannSlopes := by
  exact Set.countable_range _

/-- The rational cast range is dense, as required for a choice of slope set in `Omhat2`. -/
theorem dense_rationalBusemannSlopes_provider : Dense rationalBusemannSlopes := by
  exact Rat.denseRange_cast

end KPZErgodicity
end
