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
public import PathLaws.Frozen.KS.HalfLineGrid.InteriorMeshIndices

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The ordered times `𝔰₀,…,𝔰_{K+1}` in S, `eq:Gepsdef`, including the two endpoints. -/
noncomputable def gridTimes (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) :
    Fin ((interiorMeshIndices ε s t).card + 2) → ℝ :=
  pinnedCoordinates s t (fun i => (interiorMeshIndices ε s t).orderEmbOfFin rfl i * (ε : ℝ))

end PathLaws.KS

end
