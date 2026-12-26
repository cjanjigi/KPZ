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

/-- An index belongs to the strict interior mesh of S, `eq:phiepsdef` and
`eq:Gepsdef`, exactly when its mesh time lies strictly between the endpoints. -/
theorem mem_interiorMeshIndices_provider {ε : Ioi (0 : ℝ)} {s : ℝ} {t : Ioi s} (k : ℤ) :
    k ∈ interiorMeshIndices ε s t ↔ (k : ℝ) * (ε : ℝ) ∈ Ioo s (t : ℝ) := by
  change k ∈ Finset.Ioo ⌊s / (ε : ℝ)⌋ ⌈(t : ℝ) / (ε : ℝ)⌉ ↔ _
  rw [Finset.mem_Ioo, Set.mem_Ioo, Int.floor_lt, Int.lt_ceil, div_lt_iff₀ ε.2, lt_div_iff₀ ε.2]

end PathLaws.KS

end
