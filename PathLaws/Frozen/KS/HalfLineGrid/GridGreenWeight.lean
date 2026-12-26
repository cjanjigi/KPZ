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
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPinnedWeight

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The integrand for the pre-cut partition `Φ^ε(t,x)` in KS-E41,
using the cylinder product of S, `eq:phiepsdef`. -/
noncomputable def gridGreenWeight (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ t x : ℝ) (ht : 0 < t) (q : Fin ((interiorMeshIndices ε 0 ⟨t, ht⟩).card + 1) → ℝ) : ℝ :=
  tiltedPinnedWeight z θ x (gridTimes ε 0 ⟨t, ht⟩) (gridTimes_strictMono ε 0 ⟨t, ht⟩) q

end PathLaws.KS

end
