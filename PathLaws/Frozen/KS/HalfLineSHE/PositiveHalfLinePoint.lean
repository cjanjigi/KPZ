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
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineInterior
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The positive terminal pair `(t,x)` in S, `eq:dettermconverges`, lines 1824–1832. -/
def positiveHalfLinePoint (t x : ℝ) (ht : 0 < t) (hx : 0 < x) : halfLineInterior σ₊ :=
  ⟨⟨(t, x), ht.le, by simpa only [one_mul] using hx.le,
    fun e => ht.ne' (congrArg Prod.fst e)⟩, ht, by simpa only [one_mul] using hx⟩

end PathLaws.KS

end
