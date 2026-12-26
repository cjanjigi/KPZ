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

import PathLaws.Provider.KS.VShapeLimits.EvolvedCenteredMixingV

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- S `eq:tildeVreln`, at a pair of evolved heights.
Proof outline: apply the centered log-sum identity to the two evolved profiles. -/
theorem evolved_centered_mixingV (H : PhysicalHeightEvolution)
    (fMinus fPlus : ↥GreensCDRP.ckpz) (s t : ℝ) (hst : s ≤ t) :
    let p := (fMinus, fPlus)
    let h := evolvedPair H p s t hst
    spatialCenterPinned 0 (mixingV h.1 h.2) =
      pinnedWeightedV (centeredMixingWeight h.1 h.2) (pinnedEvolvedPair H p s t hst) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.evolved_centered_mixingV_provider H fMinus fPlus s t hst
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
