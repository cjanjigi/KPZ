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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- S, `eq:convergetofbar`, KS-E13: the pinned physical evolution is the guarded line ratio. -/
theorem normalized_pullback_ratio_provider (z : NormalizedGreenFunction)
    (H : PhysicalHeightEvolution) (hH : is_physical_evolution z H)
    (f : HeightProfile) (r : AppendixC.NonpositiveTime) (hr : r.1 < 0) (x : ℝ) :
    is_line_source_ratio z (heightStationaryDatum f) r 0 0 0 x
      (normalizedPullbackDensity H f r hr x) := by
  -- The evolution formula supplies the two positive integrable convolutions.
  obtain ⟨hix, hpx, hex⟩ := hH.2.1 f r.1 0 hr x
  obtain ⟨hi0, hp0, he0⟩ := hH.2.1 f r.1 0 hr 0
  refine ⟨hr, hr, ?_, ?_, ?_⟩
  · simpa [AppendixC.positive_finite_integral, AppendixC.green, heightStationaryDatum,
      AppendixC.stationaryDatum, physicalGreen] using And.intro hix hpx
  · simpa [AppendixC.positive_finite_integral, AppendixC.green, heightStationaryDatum,
      AppendixC.stationaryDatum, physicalGreen] using And.intro hi0 hp0
  · -- Centering subtracts the logarithms; exponentiation gives their quotient.
    simp only [normalizedPullbackDensity, spatialCenterPinned, spatialCenterHeight,
      spatialCenter, zero_add, hex, he0, Real.exp_sub, Real.exp_log hpx,
      Real.exp_log hp0, AppendixC.green, heightStationaryDatum,
      AppendixC.stationaryDatum, physicalGreen, Measure.restrict_univ]

end PathLaws.KS

end
