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
public import PathLaws.Frozen.KS.HalfLineGrid.GridGreenWeight
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveOrthant

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The cylinder integral in S, `eq:phiepsdef`, over the initial and strictly interior mesh positions. -/
noncomputable def gridCylinderIntegral (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ t x : ℝ) (ht : 0 < t)
    (h : IntegrableOn (gridGreenWeight ε z θ t x ht) (positiveOrthant _)) : ℝ :=
  let weight : {f : _ → ℝ // IntegrableOn f (positiveOrthant _)} :=
    ⟨gridGreenWeight ε z θ t x ht, h⟩
  ∫ q in positiveOrthant _, weight.1 q

end PathLaws.KS

end
