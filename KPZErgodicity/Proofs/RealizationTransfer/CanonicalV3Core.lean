module

public import KPZErgodicity.Proofs.RealizationTransfer.Compat
public import KPZErgodicity.Main.Provider.BusemannDense.R7.ExistsOriginalNoiseBusemannV2
public import KPZErgodicity.Main.Provider.BusemannDense.R8.ExistsBusemannProcessV2
public import KPZErgodicity.Main.Provider.BusemannDense.R3.OriginalNoiseBusemannAeUniqueV2
public import KPZErgodicity.Main.Provider.BusemannDense.R4.ExtendedBusemannEqOriginalAeV2
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBrownianMarginal
public import KPZErgodicity.Frozen.Main.RealizationTransfer.BusemannPathProperties

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology

/-- The canonical existence result of `cor:what→w` in the v3 formulation. -/
theorem canonical_exists_original_noise_busemann_v3_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W : GreensCDRP.SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HDual → SignedCocycle,
      @is_original_noise_busemann_v3 HDual (completedSigma P.1) D (completedMeasure P.1) W Z B := by
  -- Convert the same canonical v2 witness using the compatibility theorem.
  obtain ⟨B, hB⟩ := KPZErgodicity.exists_original_noise_busemann_v2_provider D hdense ι P W hW _hrecall Z hZ
  exact ⟨B, (canonical_v3_iff_v2_provider D P.1 W Z B).2 hB⟩

/-- The canonical process of `main:Bus` in the v3 formulation. -/
theorem canonical_exists_busemann_process_v3_provider
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ι : Inclusion) (P : CanonicalMeasure ι) (W : GreensCDRP.SpaceTimeNoise HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HDual → SignedCocycle,
      @is_original_noise_busemann_v3 HDual (completedSigma P.1) D (completedMeasure P.1) W Z B ∧
      (∀ T : ℝ, busemannPastSigma B T ≤ originalPastNoise P.1 W T ∧
        Indep (busemannPastSigma B T) (originalFutureNoise P.1 W T) (completedMeasure P.1)) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂completedMeasure P.1, lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign),
        @HasBrownianMarginal HDual (completedSigma P.1) (completedMeasure P.1) B t lam sig) ∧
      ∃ E : Set HDual,
        @MeasurableSet _ (completedSigma P.1) E ∧ completedMeasure P.1 E = 1 ∧
        ∀ ω ∈ E, BusemannPathProperties (Z ω) (B ω) := by
  -- Retain the v2 process and its common event.
  obtain ⟨B, hB, hrest⟩ := KPZErgodicity.exists_busemann_process_v2_provider D hdense ι P W hW _hrecall Z hZ
  exact ⟨B, (canonical_v3_iff_v2_provider D P.1 W Z B).2 hB, hrest⟩

/-- The canonical uniqueness result of `cor:what→w` in the v3 formulation. -/
theorem canonical_original_noise_busemann_ae_unique_v3_provider
    (D : Set ℝ)
    (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual) (B₁ B₂ : HDual → SignedCocycle)
    (h₁ : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z B₁)
    (h₂ : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z B₂) :
    ∀ᵐ ω ∂completedMeasure P, B₁ ω = B₂ ω := by
  -- Convert both versions and apply v2 uniqueness.
  exact KPZErgodicity.original_noise_busemann_ae_unique_v2_provider D P W Z B₁ B₂
    ((canonical_v3_iff_v2_provider D P W Z B₁).1 h₁)
    ((canonical_v3_iff_v2_provider D P W Z B₂).1 h₂)

/-- The canonical extension identity of `cor:what→w` in the v3 formulation. -/
theorem canonical_extended_busemann_eq_original_ae_v3_provider
    (D : Set ℝ) (P : Measure HDual) (W : GreensCDRP.SpaceTimeNoise HDual)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (B : HDual → SignedCocycle)
    (hB : @is_original_noise_busemann_v3 HDual (completedSigma P) D (completedMeasure P) W Z B)
    (ν : Measure (ExtendedSpace HDual D)) [IsProbabilityMeasure ν]
    (hbase : @MeasurePreserving _ _ (extendedSigma ν) (completedSigma P)
      extendedBase (extendedProbability ν) (completedMeasure P))
    (F : ExtendedSpace HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hag : ∀ a : DenseSlopeIndex D, ∀ᵐ p ∂extendedProbability ν,
      F p a.1 .minus = extendedBusemann p a ∧ F p a.1 .plus = extendedBusemann p a)
    (hpoint : ∃ E, is_extended_point_busemann_limit_event ν Z F E) :
    ∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p) := by
  -- Convert the original version and apply the v2 extension theorem.
  exact KPZErgodicity.extended_busemann_eq_original_ae_v2_provider D P W Z B
    ((canonical_v3_iff_v2_provider D P W Z B).1 hB) ν hbase F hF hag hpoint

end KPZErgodicity.RealizationTransfer.Proofs

end
