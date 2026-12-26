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

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The denominator integral of `Q_{θ,t,x}` in S, `eq:Qdef`. -/
noncomputable def tiltedPartition (z : NormalizedGreenFunction) (θ t x : ℝ) (ht : 0 < t)
    (hD : Integrable (tiltedPartitionWeight z θ t x ht)) : ℝ :=
  let weight : {f : ℝ → ℝ // Integrable f} := ⟨tiltedPartitionWeight z θ t x ht, hD⟩
  ∫ y, weight.1 y

end PathLaws.KS

end
