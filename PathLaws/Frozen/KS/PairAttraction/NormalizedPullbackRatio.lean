-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import PathLaws.Brownian.DriftedLawsExistence
public import PathLaws.Frozen.KS.Spaces.SpatialCenterPinnedMap
public import PathLaws.Frozen.KS.Spaces.X0
public import PathLaws.Frozen.KS.Spaces.Y0
public import PathLaws.Frozen.KS.PhysicalEvolution.IsPhysicalEvolution
public import PathLaws.Frozen.KS.QueueLaw.NuTheta
public import PathLaws.Provider.KS.Spaces.MemPinnedIff
public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair
public import PathLaws.Frozen.KS.PairAttraction.PinnedPairEvolution
public import PathLaws.Frozen.KS.PairAttraction.NormalizedPullbackDensity
public import PathLaws.Frozen.KS.PairAttraction.PullbackPair
public import PathLaws.Frozen.KS.PairAttraction.ForwardPair
public import PathLaws.Frozen.KS.PairAttraction.PullbackGaussianWeight
public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
public import PathLaws.Frozen.KS.PairAttraction.PairAttractionBasin
public import PathLaws.Provider.KS.PairAttraction.Instances
import PathLaws.Provider.KS.PairAttraction.NormalizedPullbackRatio

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, `eq:convergetofbar` and its proof, KS-E13.
Exponentiating a pinned height at time zero gives the guarded JRS line ratio.

Proof outline. Use the physical evolution formula at x and zero. Its integrability
and positivity clauses guard the numerator and denominator. Subtract the logarithms,
exponentiate, and identify the temperature-one Green function in the JRS ratio. -/
theorem normalized_pullback_ratio (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (f : HeightProfile) (r : AppendixC.NonpositiveTime) (hr : r.1 < 0) (x : ℝ) :
    is_line_source_ratio z (heightStationaryDatum f) r 0 0 0 x
      (normalizedPullbackDensity H f r hr x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.normalized_pullback_ratio_provider z H hH f r hr x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
