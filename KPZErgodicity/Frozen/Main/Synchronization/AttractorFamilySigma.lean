module

public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamily
public import KPZErgodicity.Frozen.Main.ScalarClassification.StateContinuousProfile
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

@[instance_reducible]
def attractorFamilySigma : MeasurableSpace AttractorFamily :=
  ⨆ (lam : ℝ) (sig : BusemannSign), MeasurableSpace.comap
    (fun a : AttractorFamily => stateContinuousProfile (a lam sig)) (borel C(ℝ, ℝ))

end KPZErgodicity

end
