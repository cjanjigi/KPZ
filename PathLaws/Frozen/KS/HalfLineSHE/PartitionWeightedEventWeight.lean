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
public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The annealed integrand `D Q(A)` of KS-E42 for S, `eq:limphi`,
lines 1816–1823, on the certified environment carrier. -/
noncomputable def partitionWeightedEventWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {hW : IsWhiteNoise P W}
    {Z : Ω → NormalizedGreenFunction} {hZ : IsNormalizedGreenField P W Z}
    {θ : ℝ} {t : Ioi (0 : ℝ)} {x : ℝ} (Q : TiltedPolymerFamily P W hW Z hZ θ t x)
    (A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A}) (ω : Q.E) : ℝ :=
  tiltedPartition (Z ω) θ t x t.2 (Q.hD ω) * (Q.Q ω).toMeasure.real A.1

end PathLaws.KS

end
