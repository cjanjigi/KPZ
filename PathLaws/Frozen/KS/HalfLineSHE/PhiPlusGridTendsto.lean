-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import PathLaws.Frozen.KS.HalfLineSHE.PhiHalfLine
public import PathLaws.Frozen.KS.HalfLineSHE.DyadicMesh
public import PathLaws.Provider.KS.HalfLineSHE.SignNotation

import PathLaws.Provider.KS.HalfLineSHE.PhiPlusGridTendsto

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal PathLaws.KS

/-- The dyadic grid partition decreases to the positive surviving partition
at each fixed positive endpoint in S, `eq:limphi`, lines 1816–1823 (KS-E42).

Proof outline. The dyadic events are nested and their intersection agrees
with strict survival outside the minimum-zero event. Apply continuity from
above under the quenched law and multiply by the finite positive partition. -/
theorem phiPlusGrid_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂P,
      ∃ hD : Integrable (tiltedPartitionWeight (Z ω) (σ₊.1 * θ) t x ht),
      ∃ hDpos : 0 < tiltedPartition (Z ω) (σ₊.1 * θ) t x ht hD,
      ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q},
        let Φ := fun n => phiPlusGrid (dyadicMesh n) (Z ω) (σ₊.1 * θ) t x ht hD hDpos Q
        Antitone Φ ∧ Tendsto Φ atTop (𝓝 (phiHalfLine σ₊ (Z ω) θ ⟨t, ht⟩ x hD hDpos Q)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.phiPlusGrid_tendsto_provider P W hW Z hZ θ t x ht hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
