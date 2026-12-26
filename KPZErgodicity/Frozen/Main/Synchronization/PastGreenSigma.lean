module

public import KPZErgodicity.Frozen.Main.Synchronization.PastGreenEndpoint
public import GreensCDRP.Frozen.SHE.SheGreen
public import HermiteSobolev.Frozen.Space.HDual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

@[instance_reducible]
noncomputable def pastGreenSigma
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual) :
    MeasurableSpace HermiteSobolev.HDual :=
  ⨆ q : PastGreenEndpoint, MeasurableSpace.comap
    (fun ω => GreensCDRP.sheGreen (Z ω) 1
      ⟨(q.1.1.1,q.1.1.2,q.1.2.1,q.1.2.2), q.2.1⟩) (borel ℝ)

end KPZErgodicity

end
