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

/-- The pre-cut event for `Φ^ε` from KS-E41, corresponding to the interior mesh in S, `eq:phiepsdef`. -/
def positivePrecutGridSurvival (ε : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ)) : Set (GreensCDRP.Path 0 t) :=
  {Y | ∀ s : Icc (0 : ℝ) t, (s : ℝ) < t →
    (∃ k : ℤ, (s : ℝ) = k * (ε : ℝ)) → 0 < Y s}

end PathLaws.KS

end
