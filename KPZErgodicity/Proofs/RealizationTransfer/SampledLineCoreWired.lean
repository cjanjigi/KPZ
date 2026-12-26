module

public import KPZErgodicity.Proofs.RealizationTransfer.SampledLineCore
public import KPZErgodicity.Proofs.RealizationTransfer.SyncLineCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SyncFamilyCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Sampled line attraction in `1f1s-cv`, using `line_ratios_ae` from `l2p-buslim` and `l2p-bnds`, and `exists_past_attractor_family` from `f-la6`. -/
theorem sampled_line_attraction_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N) (hD : is_she_cocycle M N D)
    (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T) :
    ∀ᵐ ω ∂M.probability, ∀ lam ∉ exceptionalSlopes (B ω), ∀ sig : BusemannSign,
      ∀ (f : T → AppendixCExtension.Profile),
        (fun t => positiveProfile (f t)) ∈ sampledInitialDataClass lam T →
        ∃ u : State, IsAttractorClass (B ω) lam sig u ∧
          Tendsto (fun t : T => sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
            (AppendixCExtension.normalize (f t))) (sampledPositiveInfinity T) (𝓝 u) := by
  exact sampled_line_attraction_provider_of_deps line_ratios_ae exists_past_attractor_family M B hB N D hD T hT hunbounded

end KPZErgodicity.RealizationTransfer.Proofs

end
