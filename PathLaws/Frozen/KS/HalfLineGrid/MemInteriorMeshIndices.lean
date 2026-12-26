-- FROZEN_ANCHOR_PREFIX_BEGIN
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
import PathLaws.Provider.KS.HalfLineGrid.MemInteriorMeshIndices

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- An index belongs to the strict interior mesh of S, `eq:phiepsdef` and
`eq:Gepsdef`, exactly when its mesh time lies strictly between the endpoints. -/
theorem mem_interiorMeshIndices {ε : Ioi (0 : ℝ)} {s : ℝ} {t : Ioi s} (k : ℤ) :
    k ∈ interiorMeshIndices ε s t ↔ (k : ℝ) * (ε : ℝ) ∈ Ioo s (t : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.mem_interiorMeshIndices_provider (ε := ε) (s := s) (t := t) k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
