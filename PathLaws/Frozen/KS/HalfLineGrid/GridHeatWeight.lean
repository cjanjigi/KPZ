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
public import PathLaws.Frozen.KS.HalfLineGrid.GridTimes
public import PathLaws.Frozen.KS.HalfLineGrid.GridTimesStrictMono

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The product of free heat kernels in S, `eq:Gepsdef`. -/
noncomputable def gridHeatWeight (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) (y x : ℝ)
    (w : Fin (interiorMeshIndices ε s t).card → ℝ) : ℝ :=
  let τ := gridTimes ε s t
  let q := pinnedCoordinates y x w
  ∏ i : Fin ((interiorMeshIndices ε s t).card + 1),
    G ⟨τ i.succ - τ i.castSucc, sub_pos.mpr (gridTimes_strictMono ε s t Fin.castSucc_lt_succ)⟩
      (q i.succ - q i.castSucc)

end PathLaws.KS

end
