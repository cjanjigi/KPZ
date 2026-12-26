module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

namespace KPZHorizon

/-- The right-hand family beta H^lambda in H cor:SHEBuse=KPZH,
on the existing coordinate-measurable cadlag path carrier. Multiplication
by beta acts on heights and leaves the direction parameter unchanged. -/
-- ERRATUM KH-E34: multiply heights by beta to match the direction beta lambda.
noncomputable def horizonHeightScaledPath (β : PathLaws.Queues.PositiveTemperature)
    (H : HorizonPath) : HorizonPath :=
  ⟨fun lam => β.1 • H.1 lam, IsCadlag.const_smul β.1 H.2⟩

end KPZHorizon

end
