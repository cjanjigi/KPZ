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
public import PathLaws.Frozen.KS.HalfLineGrid.MemInteriorMeshIndices

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The ordered interior indices of S, `eq:phiepsdef` and `eq:Gepsdef`, evaluate to
mesh times strictly between the endpoints. -/
theorem interiorMeshTime_mem_provider {ε : Ioi (0 : ℝ)} {s : ℝ} {t : Ioi s}
    (i : Fin (interiorMeshIndices ε s t).card) :
    (↑((interiorMeshIndices ε s t).orderEmbOfFin rfl i) * (ε : ℝ)) ∈ Ioo s (t : ℝ) := by
  exact (mem_interiorMeshIndices (ε := ε) (t := t) _).mp
    ((interiorMeshIndices ε s t).orderEmbOfFin_mem rfl i)

end PathLaws.KS

end
