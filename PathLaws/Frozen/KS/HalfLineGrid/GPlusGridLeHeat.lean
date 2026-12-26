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
import PathLaws.Provider.KS.HalfLineGrid.GPlusGridLeHeat

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- Free-heat domination of the grid kernel from S, `eq:BBrep` and
`eq:Gestimate`, with KS-E41. The starting-point restriction belongs to the
deterministic integral.

Proof outline: multiply the bridge probability bound by the positive free
kernel. The initial integrand inherits the bound on the positive half-line. -/
theorem GPlusGrid_le_heat (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (hst : s < t) :
    ∃ h : IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
      0 ≤ GPlusGrid ε t x s y hst h ∧
        GPlusGrid ε t x s y hst h ≤ G ⟨t - s, sub_pos.mpr hst⟩ (x - y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.GPlusGrid_le_heat_provider ε t x s y hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
