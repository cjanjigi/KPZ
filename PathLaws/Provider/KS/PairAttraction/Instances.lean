module

public import GreensCDRP.Topology.Provider.CKPZTopologyPolish
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState

@[expose] public section

namespace PathLaws.KS.PairAttractionInstances

scoped instance _root_.PathLaws.KS.instSecondCountableTopologyHeightState_local : SecondCountableTopology KPZErgodicity.HeightState :=
  letI : SecondCountableTopology KPZErgodicity.HeightProfile :=
    GreensCDRP.Provider.ckpz_topology_polish.2.toSecondCountableTopology
  TopologicalSpace.Subtype.secondCountableTopology {h : KPZErgodicity.HeightProfile | h.1 0 = 0}

end PathLaws.KS.PairAttractionInstances

end
