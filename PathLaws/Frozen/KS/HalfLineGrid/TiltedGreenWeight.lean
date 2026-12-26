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

/-- The product of Green functions in S, `eq:Qdef` and `eq:phiepsdef`. -/
noncomputable def tiltedGreenWeight (z : NormalizedGreenFunction) (θ : ℝ) {n : ℕ}
    (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ) (q : Fin (n + 2) → ℝ) : ℝ :=
  Real.exp (θ * q 0) * ∏ i : Fin (n + 1),
    physicalGreen z (τ i.succ) (q i.succ) (τ i.castSucc) (q i.castSucc)
      (hτ Fin.castSucc_lt_succ)

end PathLaws.KS

end
