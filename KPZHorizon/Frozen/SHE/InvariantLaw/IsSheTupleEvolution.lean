module

public import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticRatio
public import GreensCDRP.Frozen.SHE.SheGreen
public import PathLaws.Frozen.KH.Queues.PositiveTemperature

@[expose] public section

namespace KPZHorizon

open KPZErgodicity

/-- The normalized common-noise evolution in H `thm:SHE_Buse_unique`,
starting from the positive densities at time zero. The reused static-ratio
relation includes both integrability conditions and both positive masses. -/
-- ERRATUM KH-E34: the Green integrals evolve g itself.
def is_she_tuple_evolution {k : ℕ} (z : GreensCDRP.NormalizedGreenFunction)
    (β : PathLaws.Queues.PositiveTemperature)
    (g : Fin k → ℝ → AppendixC.PositiveReal) (t : ℝ)
    (u : C(ℝ, Fin k → ℝ)) : Prop :=
  ∀ (y : ℝ) (i : Fin k),
    is_she_static_ratio (GreensCDRP.sheGreen z β.1) (g i) 0 ((t,0),(t,y)) (u y i)

end KPZHorizon

end
