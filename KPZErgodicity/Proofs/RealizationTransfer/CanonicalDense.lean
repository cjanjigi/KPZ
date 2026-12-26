module

public import KPZErgodicity.Main.Provider.BusemannDense.R7.ExistsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R8.ExistsBusemannProcessV2
public import KPZErgodicity.Main.Provider.BusemannDense.R3.OriginalNoiseBusemannAeUniqueV2
public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2
public import KPZErgodicity.Main.Provider.GreenReconstruction.OriginalNoiseBusemannAeUnique

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- `cor:what→w` gives the canonical reconstruction on any prescribed countable dense set. -/
theorem canonical_exists_original_noise_busemann_v2_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W : GreensCDRP.SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HDual → SignedCocycle, is_original_noise_busemann_v2 D P.1 W Z B := by
  exact KPZErgodicity.exists_original_noise_busemann_v2_provider D hdense ι P W hW hrecall Z hZ

/-- `main:Bus` specializes its process and shared path event to the canonical carrier. -/
theorem canonical_exists_busemann_process_v2_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W : GreensCDRP.SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HDual → SignedCocycle,
      is_original_noise_busemann_v2 D P.1 W Z B ∧
      (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T) (completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂completedMeasure P.1, lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign) (BM : Measure C(ℝ, ℝ)),
        PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0 →
        @IdentDistrib HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
          (completedSigma P.1) inferInstance inferInstance
          (fun ω => signedSpatialIncrements (B ω) lam sig t)
          (fun f => brownianSpatialIncrements f lam) (completedMeasure P.1) BM) ∧
      ∃ E : Set HDual,
        @MeasurableSet _ (completedSigma P.1) E ∧ completedMeasure P.1 E = 1 ∧
        ∀ ω ∈ E, busemann_endpoint_continuity (B ω) ∧ busemann_spatial_monotonicity (B ω) ∧
          busemann_cocycle_identity (B ω) ∧ busemann_signed_side_limits (B ω) ∧
          busemann_green_recovery (Z ω) (B ω) := by
  exact KPZErgodicity.exists_busemann_process_v2_provider D hdense ι P W hW hrecall Z hZ

/-- As a canonical consequence of the reconstruction in `cor:what→w`, the accepted `OriginalNoiseBusemannAeUniqueV2` provider identifies the common dense ratios and one-sided limits, hence any two v2 reconstructions agree almost surely. -/
theorem canonical_original_noise_busemann_ae_unique_v2_provider (D : Set ℝ)
    (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual) (B₁ B₂ : HDual → SignedCocycle)
    (h₁ : is_original_noise_busemann_v2 D P W Z B₁)
    (h₂ : is_original_noise_busemann_v2 D P W Z B₂) :
    ∀ᵐ ω ∂completedMeasure P, B₁ ω = B₂ ω := by
  exact KPZErgodicity.original_noise_busemann_ae_unique_v2_provider D P W Z B₁ B₂ h₁ h₂

/-- As a canonical consequence of the reconstruction in `cor:what→w`, the accepted `ExtendedBusemannEqOriginalAeV2` provider compares the extension with the original field after pullback along the completed base projection. -/
theorem canonical_extended_busemann_eq_original_ae_v2_provider
    (D : Set ℝ) (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (B : HDual → SignedCocycle) (hB : is_original_noise_busemann_v2 D P W Z B)
    (ν : Measure (ExtendedSpace HDual D)) [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (completedSigma P)
      extendedBase (extendedProbability ν) (completedMeasure P))
    (F : ExtendedSpace HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a)
    (hpoint : ∃ E, is_extended_point_busemann_limit_event ν Z F E) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) := by
  exact KPZErgodicity.extended_busemann_eq_original_ae_v2_provider
    D P W Z B hB ν hbase F hF hag hpoint

/-- `eq:buslimhat` identifies the rational-slope values, and the one-sided law in `main:Bus` extends that identification to every slope and both signs; the accepted v1 `OriginalNoiseBusemannAeUnique` provider concludes almost-sure uniqueness. -/
theorem canonical_original_noise_busemann_ae_unique_provider (P : Measure HDual)
    (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (B₁ B₂ : HDual → SignedCocycle)
    (hB₁ : is_original_noise_busemann P W Z B₁)
    (hB₂ : is_original_noise_busemann P W Z B₂) :
    ∀ᵐ ω ∂completedMeasure P, B₁ ω = B₂ ω := by
  exact KPZErgodicity.original_noise_busemann_ae_unique_provider P W Z B₁ B₂ hB₁ hB₂

end KPZErgodicity.RealizationTransfer.Proofs

end
