module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import PathLaws.Frozen.KS.BridgeReflection.GPlus
public import PathLaws.Frozen.KS.HalfLineGrid.GridInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.GridWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPlusGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PhiPrecutGrid
public import PathLaws.Frozen.KS.HalfLineGrid.PositiveSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.NegativeSurvival
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineSign
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineDomain

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The traces in S, `eq:hlSHE-ic` and `eq:hlSHE-bc`, lines 1709–1710. -/
def HasHalfLineTraces {Ω : Type*} (σ : HalfLineSign) (θ : ℝ)
    (U : halfLineDomain σ → Ω → ℝ) : Prop :=
  ∀ (p : halfLineDomain σ) (ω : Ω),
    (p.1.1 = 0 → U p ω = Real.exp (σ.1 * θ * p.1.2)) ∧ (p.1.2 = 0 → U p ω = 0)

end PathLaws.KS

end
