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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The partition `φ_±(t,x)` in S, `eq:phidef`, lines 1702–1705.
The tilted law is characterized by `IsTiltedPolymer` from `eq:Qdef`. -/
noncomputable def phiHalfLine (σ : HalfLineSign) (z : NormalizedGreenFunction)
    (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (hD : Integrable (tiltedPartitionWeight z (σ.1 * θ) t x t.2))
    (hDpos : 0 < tiltedPartition z (σ.1 * θ) t x t.2 hD)
    (Q : {Q : PathLaw 0 t // IsTiltedPolymer z (σ.1 * θ) t x t.2 hD hDpos Q}) : ℝ :=
  Q.1.toMeasure.real (if σ.1 = 1 then positiveSurvival t else negativeSurvival t) *
    tiltedPartition z (σ.1 * θ) t x t.2 hD

end PathLaws.KS

end
