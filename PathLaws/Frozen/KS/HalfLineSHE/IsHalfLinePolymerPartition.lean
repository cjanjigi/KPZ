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
public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineInterior
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineTraces

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The partition field `φ_±` in S, `eq:phidef`, `eq:hlSHE-ic` and `eq:hlSHE-bc`, lines 1702–1710 (KS-E43). The
identification with the quenched formula is almost sure at each fixed interior point. -/
def IsHalfLinePolymerPartition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → NormalizedGreenFunction) (σ : HalfLineSign) (θ : ℝ)
    (U : halfLineDomain σ → Ω → ℝ) : Prop :=
  HasHalfLineTraces σ θ U ∧ ∀ p : halfLineInterior σ, ∀ᵐ ω ∂P,
    let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
    let x := p.1.1.2
    ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ.1 * θ) t x t.2),
    ∃ hDpos : 0 < tiltedPartition (Z ω) (σ.1 * θ) t x t.2 hD,
    ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) (σ.1 * θ) t x t.2 hD hDpos Q},
      U p.1 ω = phiHalfLine σ (Z ω) θ t x hD hDpos Q

end PathLaws.KS

end
