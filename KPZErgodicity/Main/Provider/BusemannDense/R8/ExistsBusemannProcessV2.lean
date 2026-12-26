module
public import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess
public import KPZErgodicity.Main.Provider.BusemannDense.R13.ExistsBusemannProcessV2Rat
public import KPZErgodicity.Main.Provider.BusemannDense.R7.ExistsOriginalNoiseBusemannV2

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.Busemann.OriginalPastNoise
public import KPZErgodicity.Frozen.Main.Busemann.OriginalFutureNoise
public import KPZErgodicity.Frozen.Main.Busemann.BusemannPastSigma
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannEndpointContinuity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSpatialMonotonicity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannCocycleIdentity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSignedSideLimits
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannGreenRecovery

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The process of `main:Bus`, using `exists_busemann_process_v2_rat_provider` and the dense-slope transfer of `original_noise_busemann_dense_limits_v2`. -/
theorem exists_busemann_process_v2_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann_v2 D P.1 W Z B ∧
      (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T)
          (HermiteSobolev.completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
        lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign) (BM : Measure C(ℝ, ℝ)),
        PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0 →
        @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
          (fun ω => signedSpatialIncrements (B ω) lam sig t)
          (fun f => brownianSpatialIncrements f lam)
          (HermiteSobolev.completedMeasure P.1) BM) ∧
      ∃ E : Set HermiteSobolev.HDual,
        @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
        HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        busemann_endpoint_continuity (B ω) ∧
        busemann_spatial_monotonicity (B ω) ∧
        busemann_cocycle_identity (B ω) ∧
        busemann_signed_side_limits (B ω) ∧
        busemann_green_recovery (Z ω) (B ω) :=
by
  -- Retain the v1 process and all its common-event properties.
  obtain ⟨B, hB, hrest⟩ := exists_busemann_process_v2_rat_provider ι P W hW hrecall Z hZ
  -- Transfer the Green ratio limits to the prescribed dense slope set.
  have hlimits := original_noise_busemann_dense_limits_v2 D (Set.to_countable D) ι P W hW hrecall Z hZ B hB
  -- Reassemble the v2 characterization for the same process.
  obtain ⟨hcompleted, hnoise, hfactor, _⟩ := hB
  exact ⟨B, ⟨hdense.nonempty, Set.to_countable D, hdense, hcompleted, hnoise, hfactor, hlimits⟩, hrest⟩

end KPZErgodicity

end
