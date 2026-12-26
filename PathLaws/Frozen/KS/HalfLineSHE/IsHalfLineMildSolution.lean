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
public import PathLaws.Frozen.KS.HalfLineSHE.KilledWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.KilledInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineTraces
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineField

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The Dirichlet mild identity and traces of S, `eq:hlSHE`, `eq:hlSHE-ic`, `eq:hlSHE-bc` and lines 1853–1856. -/
def IsHalfLineMildSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (σ : HalfLineSign) (θ : ℝ)
    (U : halfLineDomain σ → Ω → ℝ) : Prop :=
  IsHalfLineField P W σ U ∧ HasHalfLineTraces σ θ U ∧
  ∃ J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P,
    IsWalshIntegral P W 0 (noiseFiltration P W 0) J ∧
    ∀ p : halfLineInterior σ,
      IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
      ∃ X : walshDomain P 0 (noiseFiltration P W 0),
        ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] killedWalshIntegrand σ U p ∧
        U p.1 =ᵐ[P] fun ω =>
          (∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y) + (J X : Ω → ℝ) ω

end PathLaws.KS

end
