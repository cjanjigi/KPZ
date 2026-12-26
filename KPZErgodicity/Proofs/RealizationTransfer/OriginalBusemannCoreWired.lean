module

public import KPZErgodicity.Proofs.RealizationTransfer.OriginalBusemannCore
public import KPZErgodicity.Proofs.RealizationTransfer.Dual
public import KPZErgodicity.Proofs.RealizationTransfer.Reconstruction

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Existence on the original noise realization, from `cor:what->w`. -/
theorem exists_original_noise_busemann_provider {Ω : Type*} [MeasurableSpace Ω] (D : Set ℝ) (hc : D.Countable) (hd : Dense D)
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ B : Ω → SignedCocycle, is_original_noise_busemann_v3 D P W Z B :=
  exists_original_noise_busemann_provider_of_deps raw_noise_factor reconstructs_pullback D hc hd P W hW Z hZ

/-- The measurable Green factor from `cor:what->w` agrees with the extension and has the same joint law by descent along the supplied map. -/
theorem exists_original_noise_busemann_of_extension_provider {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {D : Set ℝ}
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    {ν : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π ν P)
    {Z' : GreensCDRP.NormalizedGreenField Ω'} (hz : Z' =ᵐ[ν] Z ∘ π)
    (F : Ω' → SignedCocycle) (hF : Reconstructs D ν Z' F) :
    ∃ B : Ω → SignedCocycle,
      is_original_noise_busemann_v3 D P W Z B ∧ F =ᵐ[ν] B ∘ π ∧
      IdentDistrib (fun p => (Z' p, F p)) (fun ω => (Z ω, B ω)) ν P :=
  exists_original_noise_busemann_of_extension_provider_of_deps raw_noise_factor reconstructs_pullback
    extended_busemann_descent_provider P W hW Z hZ hπ hz F hF

end KPZErgodicity.RealizationTransfer.Proofs

end
