-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SHE.BusemannHorizon.SheBusemannHorizonProfiles
public import KPZHorizon.Frozen.SHE.BusemannHorizon.HorizonHeightScaledPath
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import Mathlib.Probability.IdentDistrib
import KPZHorizon.Provider.SHE.BusemannHorizon.SheBusemannHorizonLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

open KPZErgodicity

/-- H Corollary 4.3, cor:SHEBuse=KPZH: the Busemann family at directions
beta lambda has the law of beta times the horizon, as a process in
D(R,C(R)). For every original-noise representative, a measurable cadlag
version and its equality with all the profiles on one common full event
are conclusions. The source family is represented using Zbeq; the upstream
existence theorem supplies characterized families without assuming one
for an arbitrary proposed B. -/
-- ERRATUM KH-E34: identify exp(beta H^lambda) at slope beta lambda, then take guarded logs.
-- ERRATUM KH-E55: the cadlag realization and law use locally uniform spatial convergence.
theorem she_busemann_horizon_law
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∀ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann P.1 W Z B →
        ∃ U : HermiteSobolev.HDual → HorizonPath,
          @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance U ∧
          (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
            (U ω).1 = sheBusemannHorizonProfiles β (B ω)) ∧
          @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
            (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
            U (horizonHeightScaledPath β) (HermiteSobolev.completedMeasure P.1) μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.she_busemann_horizon_law_provider ι P W hW hrecall Z hZ β μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
