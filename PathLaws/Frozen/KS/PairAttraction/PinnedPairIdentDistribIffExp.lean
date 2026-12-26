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
import PathLaws.Provider.KS.PairAttraction.PinnedPairIdentDistribIffExp

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, Proposition 2.10 (`prop:joint-stationarity`), law transfer.
The two pinned height laws agree exactly when the joint compact-open density laws agree.

Proof outline. The coordinatewise exponential readout is continuous into the compact-open
space and injective. The pinned height product is Polish in the height topology, so the
readout is a Borel embedding. Push the joint laws through the embedding and recover the
height laws on its image. -/
theorem pinnedPair_identDistrib_iff_exp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (F : Ω → HeightState × HeightState)
    (G : Ω' → HeightState × HeightState) :
    IdentDistrib F G P Q ↔ IdentDistrib (expPinnedPair ∘ F) (expPinnedPair ∘ G) P Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.pinnedPair_identDistrib_iff_exp_provider P Q F G
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
