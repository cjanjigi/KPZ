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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The common-conull realization of the two fields in S, `eq:phidef` and
`cor:phipmmeasurable`, lines 1702–1705 and 1717–1723. -/
def IsCommonHalfLinePolymerPartition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → NormalizedGreenFunction) (θ : ℝ)
    (U : (σ : HalfLineSign) → halfLineDomain σ → Ω → ℝ) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (σ : HalfLineSign) → (p : halfLineInterior σ) → E → PathLaw 0 p.1.1.1,
      (∀ σ p, Measurable (Q σ p)) ∧
      ∀ (ω : E) (σ : HalfLineSign) (p : halfLineInterior σ),
        let t : Ioi (0 : ℝ) := ⟨p.1.1.1, p.2.1⟩
        let x := p.1.1.2
        ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ.1 * θ) t x t.2),
        ∃ hDpos : 0 < tiltedPartition (Z ω) (σ.1 * θ) t x t.2 hD,
        ∃ hQ : IsTiltedPolymer (Z ω) (σ.1 * θ) t x t.2 hD hDpos (Q σ p ω),
          U σ p.1 ω = phiHalfLine σ (Z ω) θ t x hD hDpos ⟨Q σ p ω, hQ⟩

end PathLaws.KS

end
