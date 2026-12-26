module

public import KPZErgodicity.Proofs.RealizationTransfer.ReconstructsOnCore
public import KPZErgodicity.Proofs.RealizationTransfer.Dual
public import KPZErgodicity.Proofs.RealizationTransfer.Reconstruction

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The reconstruction transfers to every countable dense set, as in the
transfer following `cor:what->w`. -/
theorem reconstructs_on_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B)
    (D : Set ℝ) (hc : D.Countable) (hd : Dense D) : Reconstructs D P Z B :=
  reconstructs_on_provider_of_deps raw_noise_factor reconstructs_pullback
    original_noise_busemann_ae_eq_comp_provider P W hW Z hZ B hB D hc hd

end KPZErgodicity.RealizationTransfer.Proofs

end
