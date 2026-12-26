module

public import KPZHorizon.SHE.BusemannHorizonFiniteLaw
public import KPZHorizon.SHE.HorizonStaticData
public import KPZHorizon.SHE.HorizonPastRatioLaw
public import KPZErgodicity.Main.Provider.StaticLimit.StaticBusemannLimits

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- H `thm:SHE_Buse_unique` and `cor:SHEBuse=KPZH` identify the finite
horizon height law from the static data, past ratio law, and static limit results. -/
theorem busemann_horizon_finite_height_law
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) (m : ℕ) (y : Fin m → ℝ) :
    @IdentDistrib HermiteSobolev.HDual HorizonPath (Fin k → Fin m → ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
      (fun ω i j => B ω (lam.1 i / β.1) .plus
        ((0, 0), (0, β.1 ^ 2 * y j)) / β.1)
      (fun F i j => F.1 (lam.1 i) (y j))
      (HermiteSobolev.completedMeasure P.1) μ := by
  exact busemann_horizon_finite_height_law_of_deps
    horizon_exponential_static_data (@horizon_past_ratio_finite_law.{0})
    KPZErgodicity.static_busemann_limits_provider ι P W hW hrecall Z hZ B hB β μ hμ k lam m y

end KPZHorizon

end
