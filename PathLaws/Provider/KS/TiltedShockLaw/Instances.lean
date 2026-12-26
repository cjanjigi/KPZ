module

public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import GreensCDRP.Frozen.Topology.CKPZTopologyPolish

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

scoped instance instPolishSpaceHeightProfile_pathLaws : PolishSpace HeightProfile := GreensCDRP.ckpz_topology_polish.2

end PathLaws.KS.TiltedShockLawLocal

end
