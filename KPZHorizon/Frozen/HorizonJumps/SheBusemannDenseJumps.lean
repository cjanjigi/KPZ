-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalCountableDenseEvent
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import KPZHorizon.Provider.HorizonJumps.SheBusemannDenseJumps

@[expose] public section

open MeasureTheory

namespace KPZHorizon

open KPZErgodicity

/-- H Theorem 1.4, thm:SHEjumps: at every positive temperature the
exceptional directions Lambda_b are countable and dense with probability
one. The result holds for every original-noise representative, whose
existence is supplied upstream. The set is measured in Busemann directions;
its law is beta times that of the horizon jump set, by KH-E5. -/
-- ERRATUM KH-E5: transfer the jump-set law with Busemann direction beta lambda.
theorem she_busemann_dense_jumps
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature) :
    ∀ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann P.1 W Z B →
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) ∧
        HermiteSobolev.completedMeasure P.1
          (exceptionalCountableDenseEvent (fun ω => sheScaledBusemann β (B ω))) = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_busemann_dense_jumps_provider ι P W hW hrecall Z hZ β
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
