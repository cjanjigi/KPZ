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
public import PathLaws.Frozen.KS.HalfLineGrid.GridHeatWeight
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveOrthant
public import PathLaws.Frozen.KS.HalfLineGrid.GPlusGrid

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set
open scoped ENNReal

/-- The Walsh integrand of S, `eq:phiepsmild` and KS-E41,
supported on the open time interval and the whole spatial line. -/
noncomputable def gridWalshIntegrand {Ω : Type*} (ε : Ioi (0 : ℝ))
    (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (hGrid : ∀ s y (hst : s < (t : ℝ)),
      IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _))
    (p : Ω × (ℝ × ℝ)) : ℝ :=
  if hs : p.2.1 ∈ Ioo 0 (t : ℝ) then
    GPlusGrid ε t x p.2.1 p.2.2 hs.2 (hGrid p.2.1 p.2.2 hs.2) *
      Φ ⟨p.2.1, hs.1⟩ p.2.2 p.1
  else 0

end PathLaws.KS

end
