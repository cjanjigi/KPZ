module

public import KPZErgodicity.Proofs.RealizationTransfer.SampledLineCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Provider for `KPZErgodicity.RealizationTransfer.sampled_line_attraction`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.sampled_line_attraction_provider`. -/
theorem sampled_line_attraction_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B)
    (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N) (hD : is_she_cocycle M N D)
    (T : Set ℝ≥0) (hT : T.Countable) (hunbounded : ¬ BddAbove T) :
    ∀ᵐ ω ∂M.probability, ∀ lam ∉ exceptionalSlopes (B ω), ∀ sig : BusemannSign,
      ∀ (f : T → AppendixCExtension.Profile),
        (fun t => positiveProfile (f t)) ∈ sampledInitialDataClass lam T →
        ∃ u : State, IsAttractorClass (B ω) lam sig u ∧
          Tendsto (fun t : T => sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
            (AppendixCExtension.normalize (f t))) (sampledPositiveInfinity T) (𝓝 u) :=
by apply KPZErgodicity.RealizationTransfer.Proofs.sampled_line_attraction_provider <;> assumption

end KPZErgodicity.RealizationTransfer

end
