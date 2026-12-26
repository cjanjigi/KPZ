module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import KPZErgodicity.Main.Provider.StaticData.StationaryDatumMemInitialDataClassOfLocallyBoundedAboveLog
public import KPZErgodicity.Main.Provider.LineLimit.LineBusemannLimitFixedSlope

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

/-- Conditional core for `cor:Busp2l`: assuming
`line_busemann_limit_fixed_slope_provider` from `KM-PROVE-MAIN-LINE-FIXED`,
the `specialW` stationary-datum adapter covers every static representative. -/
theorem static_busemann_limit_fixed_slope_provider_of_deps
    (hline : ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧
        ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
          ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
            is_line_busemann_limit (Z ω) (B ω) ⟨lam, hlam⟩ f) :
    ∀ (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
      (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
      (_hW : GreensCDRP.IsWhiteNoise P.1 W)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
      (_hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ),
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧
        ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
          ∀ g ∈ staticInitialDataClass lam,
            is_line_busemann_limit (Z ω) (B ω) ⟨lam, hlam⟩ (AppendixC.stationaryDatum g) := by
  intro ι P W hW hrecall Z hZ B hB lam
  obtain ⟨E, hEmeas, hEprob, hE⟩ := hline ι P W hW hrecall Z hZ B hB lam
  refine ⟨E, hEmeas, hEprob, ?_⟩
  intro ω hω
  obtain ⟨hlam, hfor⟩ := hE ω hω
  refine ⟨hlam, ?_⟩
  intro g hg
  have hmem : AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam := by
    exact stationary_datum_mem_initial_data_class_of_locally_bounded_above_log_provider
      lam g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
  exact hfor (AppendixC.stationaryDatum g) hmem

/-- Corollary `cor:Busp2l`: at a fixed slope, the line limit holds for every
static initial datum on a common full-measure event. -/
theorem static_busemann_limit_fixed_slope_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (lam : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∃ hlam : lam ∈ equalSignDomain (B ω),
        ∀ g ∈ staticInitialDataClass lam,
          is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g) := by
  exact static_busemann_limit_fixed_slope_provider_of_deps
    line_busemann_limit_fixed_slope_provider ι P W hW hrecall Z hZ B hB lam

end KPZErgodicity

end
