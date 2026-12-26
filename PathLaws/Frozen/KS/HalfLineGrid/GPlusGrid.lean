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

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The grid heat kernel `G_+^ε(t,x | s,y)` in S, `eq:Gepsdef`,
with strictly interior mesh times as specified by KS-E41. -/
noncomputable def GPlusGrid (ε : Ioi (0 : ℝ)) (t x s y : ℝ) (hst : s < t)
    (h : IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _)) : ℝ :=
  let weight : {f : _ → ℝ // IntegrableOn f (positiveOrthant _)} :=
    ⟨gridHeatWeight ε s ⟨t, hst⟩ y x, h⟩
  ∫ w in positiveOrthant _, weight.1 w

end PathLaws.KS

end
