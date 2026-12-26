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
public import PathLaws.Frozen.KS.HalfLineGrid.InteriorMeshTimeMem

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The ordered endpoint and mesh times in S, `eq:phiepsdef` and `eq:Gepsdef`, are strictly increasing. -/
theorem gridTimes_strictMono_provider (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) :
    StrictMono (gridTimes ε s t) := by
  unfold gridTimes pinnedCoordinates
  apply Fin.strictMono_cons.mpr
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (show s < (t : ℝ) from t.2)
    | cast i => simpa using (interiorMeshTime_mem (ε := ε) (t := t) i).1
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa using (interiorMeshTime_mem (ε := ε) (t := t) i).2
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact ((not_lt_of_ge (Fin.le_last _)) hij).elim
      | cast i =>
        simpa using mul_lt_mul_of_pos_right
          (Int.cast_lt.mpr ((interiorMeshIndices ε s t).orderEmbOfFin rfl |>.strictMono
            (Fin.castSucc_lt_castSucc_iff.mp hij))) ε.2

end PathLaws.KS

end
