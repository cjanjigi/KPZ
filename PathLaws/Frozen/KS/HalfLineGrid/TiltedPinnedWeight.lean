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
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedGreenWeight

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The numerator density with the starting coordinate retained in S, `eq:Qdef`,
as specified by KS-E38. The endpoint `x` is pinned. -/
noncomputable def tiltedPinnedWeight (z : NormalizedGreenFunction) (θ x : ℝ) {n : ℕ}
    (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ) (q : Fin (n + 1) → ℝ) : ℝ :=
  tiltedGreenWeight z θ τ hτ (Fin.snoc q x)

end PathLaws.KS

end
