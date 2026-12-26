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

/-- The positive survival event `A_{t,+}` used in S, `eq:QAlimit` and `eq:phidef`. -/
def positiveSurvival (t : Ioi (0 : ℝ)) : Set (GreensCDRP.Path 0 t) :=
  {Y | ∀ s : Icc (0 : ℝ) t, 0 < Y s}

end PathLaws.KS

end
