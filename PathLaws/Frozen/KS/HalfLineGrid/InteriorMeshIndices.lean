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

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The integer indices of the strictly interior mesh times in S, `eq:phiepsdef` and `eq:Gepsdef`. -/
noncomputable def interiorMeshIndices (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) : Finset ℤ :=
  Finset.Ioo ⌊s / (ε : ℝ)⌋ ⌈(t : ℝ) / (ε : ℝ)⌉

end PathLaws.KS

end
