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
import PathLaws.Provider.KS.PairAttraction.JointStationarity

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, Proposition 2.10 (`prop:joint-stationarity`).
A pair started with law ν_θ independently of the future shared noise has law ν_θ
after evolution and coordinatewise pinning.

Proof outline. Match the initial density tuple with KH's finite horizon law at
unit temperature and drifts (−θ, θ). Independence gives the product law with
the future Green restriction, also used for a horizon start. Shift s to zero and
apply `she_horizon_invariant` on that realization. The two guarded physical
convolutions identify the evolved normalized densities under the common product law. Transfer the
joint law back to the full pinned height Borel space. -/
theorem joint_stationarity (θ : Ioi (0 : ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (H : Ω → PhysicalHeightEvolution)
    (hH : ∀ᵐ ω ∂P, is_physical_evolution (Z ω) (H ω))
    (s : ℝ) (F : Ω → HeightState × HeightState)
    (hF : HasLaw F (nuTheta θ) P)
    (hIndep : Indep (MeasurableSpace.comap F inferInstance)
      (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P) :
    ∀ (t : ℝ) (hst : s < t),
      HasLaw (fun ω => pinnedPairEvolution (H ω) s t hst.le ((F ω).1.1, (F ω).2.1))
        (nuTheta θ) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.joint_stationarity_provider θ P W hW Z hZ H hH s F hF hIndep
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
