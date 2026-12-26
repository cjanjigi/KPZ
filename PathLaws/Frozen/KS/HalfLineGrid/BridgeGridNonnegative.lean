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

/-- The bridge event in S, `eq:BBrep`. -/
def bridgeGridNonnegative (ε : Ioi (0 : ℝ)) (s : ℝ) (t : Ioi s) :
    Set (GreensCDRP.Path s t) :=
  {Y | ∀ r : Icc s (t : ℝ), (r : ℝ) ∈ Ioo s (t : ℝ) →
    (∃ k : ℤ, (r : ℝ) = k * (ε : ℝ)) → 0 ≤ Y r}

end PathLaws.KS

end
