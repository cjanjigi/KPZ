-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Frozen.KS.Mixing.CenteredMixingV
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Brownian.DriftedLawsExistence
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Main.State.QuotientReadouts
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Topology.CkpzTopologyEqInfCompactOpenGaussianIntegrals
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish
public import PathLaws.Frozen.KS.Spaces.Y0Borel
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.HasLaw

public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedProfile
public import PathLaws.Frozen.KS.VShapeLimits.PinnedEvolvedPair
public import PathLaws.Frozen.KS.VShapeLimits.PinnedWeightedV

import PathLaws.Provider.KS.VShapeLimits.PinnedEvolvedDecompositionTight

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S Theorem 1.6(i), `enu:Vtight`.
The pinned pair evolved from a fixed A[f] is tight for all nonnegative times.
Apply Proposition 2.11 to A[f] for late times. For bounded times, use a compact
set of continuous pinned paths and its image under evaluation (KS-E27). -/
theorem pinned_evolved_decomposition_tight
    (θ : Ioi (0 : ℝ)) (f : ↥(V θ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution) (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω)) :
    let h := fun (t : Ici (0 : ℝ)) ω => pinnedEvolvedPair (H ω) (decomposition θ f).1 0 t.1 t.2
    (∀ t, AEMeasurable (h t) P) ∧ IsTightMeasureSet (range fun t => P.map (h t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.pinned_evolved_decomposition_tight_provider θ f P W hW Z hZ H hH
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
