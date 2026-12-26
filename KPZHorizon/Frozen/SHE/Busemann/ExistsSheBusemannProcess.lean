-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.SHE.Busemann.SheScaledBusemann
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannGreenSigma
public import KPZHorizon.Frozen.SHE.Busemann.SheStaticInitialDataClass
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannSpatialProfile
public import KPZHorizon.Frozen.SHE.Busemann.IsShePointBusemannLimit
public import KPZHorizon.Frozen.SHE.Busemann.SheBusemannRecoveryIntegrand
public import KPZHorizon.Frozen.SHE.Busemann.IsSheStaticBusemannLimit
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.OriginalPastNoise
public import KPZErgodicity.Frozen.Main.Busemann.OriginalFutureNoise
public import KPZErgodicity.Frozen.Main.Busemann.BusemannPastSigma
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShift
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleReflection
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalSlopeEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEmptyEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalCountableDenseEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEdgeSlopes
public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import KPZHorizon.Provider.SHE.Busemann.ExistsSheBusemannProcess

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZHorizon

open KPZErgodicity

/-- H `thm:SHEbuse`: joint existence of the general-temperature signed
family with the Green field, the corrected point limits, and all eleven
clauses in source order. The same family has Green reconstruction and
deterministic-cut past measurability. KM's original-noise existence theorem
supplies the unit-temperature families quantified in the joint law;
no family or unproved Busemann property is assumed. In clause (v), either the
exceptional slopes are almost surely empty or they are almost surely countable
and dense. KH-E33 is discharged by the static ratio limit in clause (xi) for
the whole prescribed class of initial data. -/
-- ERRATUM KH-E3: the point limits use terminal-over-initial Green ratios.
-- ERRATUM KH-E32: use fixed-direction plus marginals, joint field laws, and past measurability.
theorem exists_she_busemann_process
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (β : PathLaws.Queues.PositiveTemperature) :
    ∃ Bβ : HermiteSobolev.HDual → SignedCocycle,
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma Bβ ∧
      -- Green reconstruction and time-cut measurability, KH-E32.
      (∃ F : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) → SignedCocycle,
        @Measurable _ _ inferInstance signedCocycleSigma F ∧
        ∀ ω, Bβ ω = F (GreensCDRP.sheGreen (Z ω) β.1)) ∧
      (∀ T : ℝ, busemannPastSigma Bβ T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma Bβ T) (originalFutureNoise P.1 W T)
          (HermiteSobolev.completedMeasure P.1)) ∧
      -- eqn:buselim and fixed_not: one event for each deterministic direction.
      (∀ lam : ℝ, ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
          Bβ ω lam .minus = Bβ ω lam .plus ∧
          is_she_point_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
      -- Zbeq: one joint field law, for every characterized unit-temperature representative.
      (∀ B : HermiteSobolev.HDual → SignedCocycle,
        is_original_noise_busemann P.1 W Z B →
        @IdentDistrib _ _ (SignedCocycle × C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ))
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          sheBusemannGreenSigma
          (fun ω => (Bβ ω, GreensCDRP.sheGreen (Z ω) β.1))
          (fun ω => (sheScaledBusemann β (B ω), sheUnitTemperatureGreen (Z ω) β.1 β.2))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (i), itm:BuseBM. The library parameter is the variance rate.
      (∀ t lam : ℝ,
        @PathLaws.is_two_sided_brownian_with_drift _ (HermiteSobolev.completedSigma P.1)
          (fun ω => sheBusemannSpatialProfile (Bβ ω) t lam)
          (HermiteSobolev.completedMeasure P.1) (β.1 ^ 2) lam) ∧
      -- (ii), itm:SHEbuseshift: equality in law of the entire signed family.
      (∀ r z : ℝ,
        @IdentDistrib _ _ SignedCocycle
          (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
          signedCocycleSigma Bβ (fun ω => signedCocycleShift r z (Bβ ω))
          (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (iii), itm:SHEBusereflect: reflection exchanges the one-sided signs.
      (@IdentDistrib _ _ SignedCocycle
        (HermiteSobolev.completedSigma P.1) (HermiteSobolev.completedSigma P.1)
        signedCocycleSigma Bβ (fun ω => signedCocycleReflection (Bβ ω))
        (HermiteSobolev.completedMeasure P.1) (HermiteSobolev.completedMeasure P.1)) ∧
      -- (iv), itm:SHEBuseP0: fix the direction before taking probability.
      (∀ lam : ℝ,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
          (exceptionalSlopeEvent Bβ lam) ∧
        HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent Bβ lam) = 0) ∧
      -- (v), itm:SHEBusedichot: almost-sure dichotomy for exceptional slopes.
      ((∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalEmptyEvent Bβ) ∨
        (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ exceptionalCountableDenseEvent Bβ)) ∧
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        -- eqn:buselim, KH-E3: the common event covers every nonexceptional direction.
        (∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          is_she_point_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam .plus) lam) ∧
        -- (vi), itm:SHEBusecont.
        (∀ (lam : ℝ) (sig : BusemannSign),
          Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Bβ ω lam sig q)) ∧
        -- (vii), itm:SHEBusemont, including strict separation and every nonzero edge.
        ((∀ t x y alpha lam : ℝ, x < y → alpha < lam →
          Bβ ω alpha .minus ((t,x),(t,y)) ≤ Bβ ω alpha .plus ((t,x),(t,y)) ∧
          Bβ ω alpha .plus ((t,x),(t,y)) < Bβ ω lam .minus ((t,x),(t,y)) ∧
          Bβ ω lam .minus ((t,x),(t,y)) ≤ Bβ ω lam .plus ((t,x),(t,y))) ∧
         (∀ t x y lam : ℝ, x < y → lam ∈ exceptionalSlopes (Bβ ω) →
          Bβ ω lam .minus ((t,x),(t,y)) < Bβ ω lam .plus ((t,x),(t,y))) ∧
         ∀ a : {a : ℝ // a ≠ 0}, exceptionalSlopes (Bβ ω) = exceptionalEdgeSlopes (Bβ ω) a) ∧
        -- (viii), itm:SHEbuseadd: there is no endpoint time ordering.
        (∀ (r x s y t z lam : ℝ) (sig : BusemannSign),
          Bβ ω lam sig ((r,x),(s,y)) + Bβ ω lam sig ((s,y),(t,z)) =
            Bβ ω lam sig ((r,x),(t,z))) ∧
        -- (ix), itm:SHEBusemontlim: either sign has the same one-sided limits.
        (∀ (s x t y lam : ℝ) (sig : BusemannSign),
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[<] lam)
            (𝓝 (Bβ ω lam .minus ((s,x),(t,y)))) ∧
          Tendsto (fun alpha : ℝ => Bβ ω alpha sig ((s,x),(t,y))) (𝓝[>] lam)
            (𝓝 (Bβ ω lam .plus ((s,x),(t,y))))) ∧
        -- (x), itm:SHEBuseevolve: the first endpoint is unrestricted.
        (∀ (t r s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
          let g := sheBusemannRecoveryIntegrand (GreensCDRP.sheGreen (Z ω) β.1)
            (Bβ ω lam sig) s x r t y hrt
          Integrable g ∧ Real.exp (Bβ ω lam sig ((s,x),(t,y))) = ∫ z, g z) ∧
        -- (xi), itm:conv. KH-E33: static ratio limit for the full prescribed class.
        ∀ lam : ℝ, lam ∉ exceptionalSlopes (Bβ ω) →
          ∀ f ∈ sheStaticInitialDataClass lam,
            is_she_static_busemann_limit (GreensCDRP.sheGreen (Z ω) β.1)
              (Bβ ω lam .plus) f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_she_busemann_process_provider ι P W hW hrecall Z hZ β
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
