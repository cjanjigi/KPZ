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

/-- The conull tilted family of S, `eq:Qdef`, lines 1628–1636, on the probability space
of the white noise and its Green field, with integrable partition weight for KS-E42. -/
structure TiltedPolymerFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z)
    (θ : ℝ) (t : Ioi (0 : ℝ)) (x : ℝ) where
  E : Set Ω
  hE : MeasurableSet E
  hEae : ∀ᵐ ω ∂P, ω ∈ E
  Q : E → PathLaw 0 t
  hQm : Measurable Q
  hD : ∀ ω : E, Integrable (tiltedPartitionWeight (Z ω) θ t x t.2)
  hDpos : ∀ ω : E, 0 < tiltedPartition (Z ω) θ t x t.2 (hD ω)
  hQ : ∀ ω : E, IsTiltedPolymer (Z ω) θ t x t.2 (hD ω) (hDpos ω) (Q ω)
  hDint : Integrable (fun ω : E => tiltedPartition (Z ω) θ t x t.2 (hD ω))
    (P.comap (Subtype.val : E → Ω))

end PathLaws.KS

end
