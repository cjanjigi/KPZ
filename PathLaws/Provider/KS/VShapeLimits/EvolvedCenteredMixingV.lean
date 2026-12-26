module

public import PathLaws.Frozen.KS.Mixing.CenteredMixingV
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import PathLaws.Frozen.KS.VShapeLimits.PinnedWeightedV

@[expose] public section

namespace PathLaws.KS

open GreensCDRP KPZErgodicity Set

/-- S `eq:tildeVreln`: apply the centered log-sum identity to the evolved pair. -/
theorem evolved_centered_mixingV_provider (H : PhysicalHeightEvolution)
    (fMinus fPlus : ↥GreensCDRP.ckpz) (s t : ℝ) (hst : s ≤ t) :
    let p := (fMinus, fPlus)
    let h := evolvedPair H p s t hst
    spatialCenterPinned 0 (mixingV h.1 h.2) =
      pinnedWeightedV (centeredMixingWeight h.1 h.2) (pinnedEvolvedPair H p s t hst) := by
  -- The identity holds in the ambient height space; lift it to pinned heights.
  apply Subtype.ext
  exact centered_mixingV _ _

end PathLaws.KS

end
