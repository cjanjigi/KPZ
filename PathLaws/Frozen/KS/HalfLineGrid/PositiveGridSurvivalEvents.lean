-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Polymer.GridCoordinates
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Setting.GreenFunction
public import PathLaws.Frozen.KS.PhysicalEvolution.PhysicalGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WalshIntegral
public import PathLaws.Frozen.KS.BridgeReflection.BridgeLaw
public import PathLaws.Frozen.KS.BridgeReflection.G
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Tuple
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveGridSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.PositivePrecutGridSurvival
import PathLaws.Provider.KS.HalfLineGrid.PositiveGridSurvivalEvents

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The grid survival event of S, `eq:phiepsdef`, with the terminal comparison
from KS-E41.

Proof outline: each mesh requirement is a Borel condition on a path
evaluation. At a positive terminal position the terminal test holds. -/
theorem positiveGridSurvival_events (ε : Ioi (0 : ℝ)) (t : ℝ) (ht : 0 < t) :
    MeasurableSet (positiveGridSurvival ε ⟨t, ht⟩) ∧
    MeasurableSet (positivePrecutGridSurvival ε ⟨t, ht⟩) ∧
    ∀ Y : GreensCDRP.Path 0 t, 0 < Y ⟨t, ht.le, le_rfl⟩ →
      (Y ∈ positiveGridSurvival ε ⟨t, ht⟩ ↔ Y ∈ positivePrecutGridSurvival ε ⟨t, ht⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.positiveGridSurvival_events_provider ε t ht
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
