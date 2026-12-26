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
public import PathLaws.Frozen.KS.HalfLineGrid.GridHeatWeight
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveOrthant
public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.BridgeGridNonnegative
import PathLaws.Provider.KS.HalfLineGrid.GPlusGridEqBridge

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The bridge formula for the grid heat kernel in S, `eq:Gepsdef` and
`eq:BBrep`. KS-E41 specifies the strict interior mesh.

Proof outline: evaluate the finite-dimensional Brownian bridge density on
the positive orthant. The interior mesh is finite, so the event is Borel by
coordinate measurability. Positive and nonnegative orthants have the same
bridge mass because each interior coordinate has a Lebesgue density. -/
theorem GPlusGrid_eq_bridge (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (hst : s < t) :
    MeasurableSet (bridgeGridNonnegative ε s ⟨t, hst⟩) ∧
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      GPlusGrid ε t x s y hst h / G ⟨t - s, sub_pos.mpr hst⟩ (x - y) =
        (bridgeLaw t x s y hst).toMeasure.real (bridgeGridNonnegative ε s ⟨t, hst⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GPlusGrid_eq_bridge_provider ε t x s y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
