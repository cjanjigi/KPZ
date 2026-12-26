-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.Synchronization.SamplewiseAttractorBasin
public import KPZErgodicity.Frozen.Main.Synchronization.SampledPositiveInfinity
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import KPZErgodicity.Frozen.Main.Synchronization.PastGreenSigma
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamilySigma
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Main.Synchronization.SimultaneousAttractionProvider

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

theorem simultaneous_attraction
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual),
      M.probability = HermiteSobolev.completedMeasure P.1 →
      (∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 f) ω = HermiteSobolev.evaluation f ω) →
      ∀ (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann P.1 M.noise M.green B →
      ∀ (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N),
      is_she_cocycle M N D →
    ∃ A : HermiteSobolev.HDual → AttractorFamily,
      @Measurable _ _ (pastGreenSigma M.green) attractorFamilySigma A ∧
      ∀ (T : Set ℝ≥0), T.Countable → ¬ BddAbove T →
        ∃ E : Set HermiteSobolev.HDual,
          @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
          M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
          is_attractor_state (B ω) lam sig (A ω lam sig) ∧
          A ω lam sig ∈ samplewiseAttractorBasin
            (fun r ω => M.noiseShift r ω) lam T ω ∧
          (∀ x : ℝ, 0 < attractorProfile (B ω) lam sig x) ∧
          Continuous (attractorProfile (B ω) lam sig) ∧
          attractorProfile (B ω) lam sig 0 = 1 ∧
          (∀ s ∈ T, ∀ t ∈ T, s ≤ t →
            sheCocyclePhi D (t - s) (M.noiseShift (s : ℝ) ω)
              (A (M.noiseShift (s : ℝ) ω) lam sig) =
                A (M.noiseShift (t : ℝ) ω) lam sig) ∧
          (lam ∉ exceptionalSlopes (B ω) →
            ∀ g ∈ globalAttractorBasin (fun r ω => M.noiseShift r ω) lam T,
              Tendsto (fun t : T => sheCocyclePhi D t.1
                (M.noiseShift (-(t.1 : ℝ)) ω)
                (g (M.noiseShift (-(t.1 : ℝ)) ω)))
                (sampledPositiveInfinity T) (𝓝 (A ω lam sig))) ∧
          (lam ∈ exceptionalSlopes (B ω) →
            (∀ x : ℝ, 0 < x →
              attractorProfile (B ω) lam .minus x < attractorProfile (B ω) lam .plus x) ∧
            ∀ x : ℝ, x < 0 →
              attractorProfile (B ω) lam .plus x < attractorProfile (B ω) lam .minus x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.simultaneous_attraction_provider ι P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
