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

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The initial integrand of S, `eq:phiepsmild`,
integrated over the positive half-line by KS-E41. -/
noncomputable def gridInitialIntegrand (ε : Ioi (0 : ℝ)) (θ t x : ℝ) (ht : 0 < t)
    (hGrid : ∀ y, IntegrableOn (gridHeatWeight ε 0 ⟨t, ht⟩ y x) (positiveOrthant _))
    (y : ℝ) : ℝ :=
  GPlusGrid ε t x 0 y ht (hGrid y) * Real.exp (θ * y)

end PathLaws.KS

end
