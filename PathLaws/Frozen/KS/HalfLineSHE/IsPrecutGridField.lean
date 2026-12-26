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

/-- The version of `Φ^ε` used in S, `eq:phiepsmild`, lines 1774–1777 (KS-E41),
with the same path laws and certificates on the supplied set `E`. -/
def IsPrecutGridField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → NormalizedGreenFunction) (ε : Ioi (0 : ℝ)) (θ : ℝ) {E : Set Ω}
    (Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t)
    (hD : ∀ (t : Ioi (0 : ℝ)) x (ω : E), Integrable (tiltedPartitionWeight (Z ω) θ t x t.2))
    (hDpos : ∀ (t : Ioi (0 : ℝ)) x (ω : E), 0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω))
    (hQ : ∀ (t : Ioi (0 : ℝ)) x (ω : E), IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω))
    (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ) : Prop :=
  Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1) ∧
  (∀ (t : Ioi (0 : ℝ)) x, Measurable[noiseFiltration P W 0 t t.2.le] (Φ t x)) ∧
  ∀ t x (ω : E), Φ t x ω = phiPrecutGrid ε (Z ω) θ t x t.2
    (hD t x ω) (hDpos t x ω) ⟨Q t x ω, hQ t x ω⟩

end PathLaws.KS

end
