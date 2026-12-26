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
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedEventWeight

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Evaluation of the partition-weighted annealed measure on the Borel
path event `A` in KS-E42 for S, `eq:limphi`, lines 1816–1823. -/
noncomputable def partitionWeightedAnnealedMass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {hW : IsWhiteNoise P W}
    {Z : Ω → NormalizedGreenFunction} {hZ : IsNormalizedGreenField P W Z}
    {θ : ℝ} {t : Ioi (0 : ℝ)} {x : ℝ} (Q : TiltedPolymerFamily P W hW Z hZ θ t x)
    (A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A})
    (h : Integrable (partitionWeightedEventWeight Q A) (P.comap (Subtype.val : Q.E → Ω))) : ℝ :=
  ∫ ω : Q.E, (⟨partitionWeightedEventWeight Q A, h⟩ :
    {f : Q.E → ℝ // Integrable f (P.comap (Subtype.val : Q.E → Ω))}).1 ω
      ∂(P.comap (Subtype.val : Q.E → Ω))

end PathLaws.KS

end
