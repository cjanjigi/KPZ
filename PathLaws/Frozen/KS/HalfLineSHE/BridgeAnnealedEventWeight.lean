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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The heat-weighted Brownian bridge integrand for the Borel path event `A`
in KS-E42 for S, `eq:limphi`, lines 1816–1823. -/
noncomputable def bridgeAnnealedEventWeight (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ)
    (A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A}) (y : ℝ) : ℝ :=
  Real.exp (θ * y) * G t (x - y) * (bridgeLaw t x 0 y t.2 : Measure (GreensCDRP.Path 0 t)).real A.1

end PathLaws.KS

end
