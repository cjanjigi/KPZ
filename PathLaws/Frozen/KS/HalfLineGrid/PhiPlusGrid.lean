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
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartitionWeight
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartition
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveGridSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.IsTiltedPolymer

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The closed-grid partition `φ_+^ε(t,x)` used in S, `eq:phiepsdef`. -/
noncomputable def phiPlusGrid (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ t x : ℝ) (ht : 0 < t)
    (hD : Integrable (tiltedPartitionWeight z θ t x ht))
    (hDpos : 0 < tiltedPartition z θ t x ht hD)
    (Q : {Q : PathLaw 0 t // IsTiltedPolymer z θ t x ht hD hDpos Q}) : ℝ :=
  Q.1.toMeasure.real (positiveGridSurvival ε ⟨t, ht⟩) * tiltedPartition z θ t x ht hD

end PathLaws.KS

end
