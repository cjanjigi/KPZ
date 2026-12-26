module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannSpatialProfile

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The left-hand family in H cor:SHEBuse=KPZH: the plus Busemann profile
at time zero and direction beta lambda. The approved Zbeq rescaling gives
a representative of the temperature-beta joint law from a unit-temperature
original-noise family. No cadlag property is assumed in this definition. -/
-- ERRATUM KH-E34: the Busemann direction is beta lambda for height beta H^lambda.
noncomputable def sheBusemannHorizonProfiles (β : PathLaws.Queues.PositiveTemperature)
    (b : SignedCocycle) : ℝ → C(ℝ, ℝ) :=
  fun lam => sheBusemannSpatialProfile (sheScaledBusemann β b) 0 (β.1 * lam)

end KPZHorizon

end
