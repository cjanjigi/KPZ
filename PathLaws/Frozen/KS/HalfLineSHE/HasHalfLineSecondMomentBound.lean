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
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineInterior

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The finite-horizon exponential second-moment class for the uniqueness
argument used before S, `cor:phipmmeasurable`, lines 1714–1716. For the
polymer this bound follows from the fourth-moment estimate of KS-E43. -/
def HasHalfLineSecondMomentBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ : HalfLineSign) (θ : ℝ) (U : halfLineDomain σ → Ω → ℝ) : Prop :=
  ∀ T > (0 : ℝ), ∃ C : ℝ, ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
    Integrable (fun ω => |U p.1 ω| ^ 2) P ∧
    (∫ ω, |U p.1 ω| ^ 2 ∂P) ≤ C * Real.exp (2 * σ.1 * θ * p.1.1.2)

end PathLaws.KS

end
