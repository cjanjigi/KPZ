module

public import PathLaws.Provider.KS.Spaces.XBorelAux
public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology PathLaws.KS.SpaceInstances BoundedContinuousFunction

namespace ProjectedFeller

scoped instance : BorelSpace ↥ckpz := ⟨rfl⟩
scoped instance : PolishSpace ↥ckpz := GreensCDRP.Provider.ckpz_topology_polish.2

scoped instance : PolishSpace KPZErgodicity.HeightState := by
  let : PolishSpace KPZErgodicity.HeightProfile := GreensCDRP.Provider.ckpz_topology_polish.2
  exact (isClosed_eq (continuous_height_eval 0) continuous_const).polishSpace

end ProjectedFeller
end PathLaws.KS
end
