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
public import PathLaws.Frozen.KS.HalfLineSHE.PositiveBoundaryTouch

import PathLaws.Provider.KS.HalfLineSHE.TiltedPolymerBoundaryTouchNull

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- A path under the tilted quenched law ending strictly to the right has zero probability of a minimum equal to
zero, for S, `eq:limphi`, lines 1816–1823, corrected by KS-E42.

Proof outline. In the partition-weighted annealed identity, the starting point has a density. At positive starting
endpoints, let negative absorbing levels increase to zero in the bridge reflection formula for strict survival. The
weak and strict survival masses agree. Negative starting endpoints cannot have minimum zero. Use positivity of the
partition to transfer nullity from the weighted expectation to the quenched law. -/
theorem tiltedPolymer_boundaryTouch_null {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    ∀ᵐ ω ∂P,
      ∃ hD : Integrable (tiltedPartitionWeight (Z ω) θ t x ht),
      ∃ hDpos : 0 < tiltedPartition (Z ω) θ t x ht hD,
      ∃ Q : {Q : PathLaw 0 t // IsTiltedPolymer (Z ω) θ t x ht hD hDpos Q},
        Q.1.toMeasure (positiveBoundaryTouch ⟨t, ht⟩) = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.tiltedPolymer_boundaryTouch_null_provider P W hW Z hZ θ t x ht hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
