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

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP KPZErgodicity MeasureTheory PathLaws.Queues ProbabilityTheory Set Topology
open scoped ENNReal Topology PathLaws.KS.PairAttractionInstances

/-- The pair of normalized positive SHE profiles corresponding to pinned heights in S,
`eq:KPZ`, `eq:pidef` and Proposition 2.10.
Coordinate zero is the minus height and coordinate one the plus height. -/
noncomputable def expPinnedPair (p : HeightState × HeightState) : C(ℝ, Fin 2 → ℝ) :=
  ⟨fun x => ![Real.exp (p.1.1.1 x), Real.exp (p.2.1.1 x)], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_exp.comp p.1.1.2.1
    · exact Real.continuous_exp.comp p.2.1.2.1⟩

end PathLaws.KS

end
