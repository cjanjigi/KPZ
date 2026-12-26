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
public import PathLaws.Frozen.KS.HalfLineSHE.BridgeAnnealedEventWeight

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Evaluation of the heat-weighted bridge mixture on `A` in KS-E42 for S, `eq:limphi`, lines 1816–1823. -/
noncomputable def bridgeAnnealedMass (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A})
    (h : Integrable (bridgeAnnealedEventWeight θ t x A)) : ℝ :=
  ∫ y, (⟨bridgeAnnealedEventWeight θ t x A, h⟩ : {f : ℝ → ℝ // Integrable f}).1 y

end PathLaws.KS

end
