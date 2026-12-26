module

public import KPZErgodicity.Proofs.RealizationTransfer.BusemannProcessCore
public import KPZErgodicity.Proofs.RealizationTransfer.OriginalBusemannCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.StrictPastReadout

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The Busemann process on an admissible realization has the properties of `main:Bus`. -/
theorem exists_busemann_process_provider {Ω : Type*} [MeasurableSpace Ω] (D : Set ℝ) (hcount : D.Countable) (hdense : Dense D)
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B ∧
      (∀ T : ℝ, pastBusemann B T ≤ pastNoise P W T ∧
        Indep (pastBusemann B T) (futureNoise P W T) P) ∧
      (∀ lam : ℝ, ∀ᵐ ω ∂P,
        lam ∈ equalSignDomain (B ω)) ∧
      (∀ (t lam : ℝ) (sig : BusemannSign), HasBrownianMarginal P B t lam sig) ∧
      ∃ E : Set Ω, MeasurableSet E ∧ P E = 1 ∧
        ∀ ω ∈ E, BusemannPathProperties (Z ω) (B ω) :=
  exists_busemann_process_provider_of_deps exists_original_noise_busemann_provider
    reconstructs_on_provider canonical_pair_ae past_busemann_le_strict_past D hcount hdense P W hW Z hZ

end KPZErgodicity.RealizationTransfer.Proofs

end
