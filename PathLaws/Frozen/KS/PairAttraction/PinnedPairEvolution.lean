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

public import PathLaws.Provider.KS.PairAttraction.Instances
public import PathLaws.Frozen.KS.PairAttraction.ExpPinnedPair

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- The ordered pair evolved by the same noise and pinned by π₀.
S, `eq:pidef`, `eq:KPZ`, and `eq:convergetofbar`. -/
def pinnedPairEvolution (H : PhysicalHeightEvolution) (s t : ℝ) (hst : s ≤ t)
    (p : HeightProfile × HeightProfile) : HeightState × HeightState :=
  (spatialCenterPinned 0 (H (p.1, ⟨(s, t), hst⟩)),
    spatialCenterPinned 0 (H (p.2, ⟨(s, t), hst⟩)))

end PathLaws.KS

end
