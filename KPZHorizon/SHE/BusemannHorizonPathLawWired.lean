module

public import KPZHorizon.SHE.BusemannHorizonPathLaw
public import KPZHorizon.SHE.BusemannHorizonCadlag
public import KPZHorizon.SHE.BusemannHorizonFiniteLawWired

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- H `cor:SHEBuse=KPZH` identifies the càdlàg Busemann realization with
the horizon law, using KH-E34 and KH-E55. -/
theorem identDistrib_busemann_horizon_readout
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ) :
    ∃ V : HermiteSobolev.HDual → HorizonPath,
      @Measurable _ _ (HermiteSobolev.completedSigma P.1) inferInstance V ∧
      (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ l x : ℝ,
        (V ω).1 l x = B ω (l / β.1) .plus ((0, 0), (0, β.1 ^ 2 * x)) / β.1 ∧
        horizonLeftProfile (V ω) l x =
          B ω (l / β.1) .minus ((0, 0), (0, β.1 ^ 2 * x)) / β.1) ∧
      @IdentDistrib HermiteSobolev.HDual HorizonPath HorizonPath
        (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
        V (fun F : HorizonPath => F) (HermiteSobolev.completedMeasure P.1) μ := by
  exact identDistrib_busemann_horizon_readout_of_deps
    exists_busemann_horizon_readout busemann_horizon_finite_height_law
    ι P W hW hrecall Z hZ B hB β μ hμ

end KPZHorizon

end
