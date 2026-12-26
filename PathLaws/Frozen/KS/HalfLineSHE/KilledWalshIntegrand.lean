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

/-- The signed half-line Walsh integrand in S, `eq:stochtermconverges`,
lines 1845–1855. The negative kernel is the reflection of `G_+`. -/
noncomputable def killedWalshIntegrand {Ω : Type*} (σ : HalfLineSign)
    (U : halfLineDomain σ → Ω → ℝ) (p : halfLineInterior σ) (q : Ω × (ℝ × ℝ)) : ℝ :=
  if h : q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2.2 then
    GPlus p.1.1.1 (σ.1 * p.1.1.2) q.2.1 (σ.1 * q.2.2) h.1.2 *
      U ⟨q.2, h.1.1.le, h.2.le, fun e => h.1.1.ne' (congrArg Prod.fst e)⟩ q.1
  else 0

end PathLaws.KS

end
