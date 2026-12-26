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

import PathLaws.Provider.KS.VShapeLimits.MeasurablePinnedQueueD

@[expose] public section

namespace PathLaws.KS.VShapeLimitsLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal

/-- The pinned queue output in S Definition 2.9 is a measurable readout of the
input in `eq:Ddef`. -/
theorem measurable_pinned_queueD (θ : Ioi (0 : ℝ)) :
    Measurable (X0.toHeightPair ∘ queueD θ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.VShapeLimitsLocal.measurable_pinned_queueD_provider θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS.VShapeLimitsLocal

end
-- FROZEN_ANCHOR_SUFFIX_END
