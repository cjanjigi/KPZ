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
public import PathLaws.Frozen.KS.HalfLineSHE.TiltedPolymerFamily
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedEventWeight
public import PathLaws.Frozen.KS.HalfLineSHE.PartitionWeightedAnnealedMass
public import PathLaws.Frozen.KS.HalfLineSHE.BridgeAnnealedEventWeight
public import PathLaws.Frozen.KS.HalfLineSHE.BridgeAnnealedMass

import PathLaws.Provider.KS.HalfLineSHE.TiltedPolymerPartitionWeightedAnnealed

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- The partition-weighted annealed form of S, `eq:Qdef`, used for the KS-E42 correction of `eq:limphi`, lines
1816–1823. The right side mixes unit-rate Brownian bridges with the exponential starting weight and the heat density
to the pinned endpoint.

Proof outline. Cancel the partition on ordered cylinders with time zero included. Independence of Green kernels in
disjoint time slabs factors their expectation, and centering the positive-order chaoses leaves the free heat
kernels. Identify the bridge cylinder densities and extend the equality to Borel path events. -/
theorem tiltedPolymer_partitionWeighted_annealed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (θ t x : ℝ) (ht : 0 < t) :
    ∃ Q : TiltedPolymerFamily P W hW Z hZ θ ⟨t, ht⟩ x,
      ∀ A : {A : Set (GreensCDRP.Path 0 t) // MeasurableSet A},
        ∃ hBridge : Integrable (bridgeAnnealedEventWeight θ ⟨t, ht⟩ x A),
        ∃ h : Integrable (partitionWeightedEventWeight Q A) (P.comap (Subtype.val : Q.E → Ω)),
          partitionWeightedAnnealedMass Q A h = bridgeAnnealedMass θ ⟨t, ht⟩ x A hBridge :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.tiltedPolymer_partitionWeighted_annealed_provider P W hW Z hZ θ t x ht
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
