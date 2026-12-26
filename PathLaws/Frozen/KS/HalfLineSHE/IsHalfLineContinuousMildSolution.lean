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
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineSecondMomentBound
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineMildSolution

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The well-posedness class used here for S, `cor:phipmmeasurable`, lines 1714–1716. The source leaves the class
implicit. Use mild solutions with continuous sample paths almost surely and finite-horizon exponential second-moment
growth on the punctured quadrant. -/
def IsHalfLineContinuousMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (σ : HalfLineSign) (θ : ℝ) (U : halfLineDomain σ → Ω → ℝ) : Prop :=
  IsHalfLineMildSolution P W σ θ U ∧ HasHalfLineSecondMomentBound P σ θ U ∧
    ∀ᵐ ω ∂P, Continuous (fun p => U p ω)

end PathLaws.KS

end
