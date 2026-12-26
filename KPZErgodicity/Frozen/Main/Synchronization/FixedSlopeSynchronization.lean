-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.Main.Synchronization.StateHasSlopeGrowth
public import KPZErgodicity.Frozen.Main.Synchronization.IsPositiveTimeBorelSheState
public import KPZErgodicity.Frozen.Main.Synchronization.PositiveSampledInfinity
public import KPZErgodicity.Frozen.Main.Synchronization.BorelSlopeClass
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import KPZErgodicity.Main.Synchronization.FixedSlopeSynchronizationProvider

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

theorem fixed_slope_synchronization
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual),
      M.probability = HermiteSobolev.completedMeasure P.1 →
      (∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω) →
      ∀ (B : HermiteSobolev.HDual → SignedCocycle),
      is_original_noise_busemann P.1 M.noise M.green B →
      ∀ (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N), is_she_cocycle M N D → ∀ (lam : ℝ),
    ∃ f : HermiteSobolev.HDual → AppendixCExtension.State,
      (∀ᵐ ω ∂M.probability,
        is_attractor_state (B ω) lam .minus (f ω) ∧
        is_attractor_state (B ω) lam .plus (f ω)) ∧
      is_she_invariant_graph D f ∧
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (f ω) lam) ∧
      (∀ g : HermiteSobolev.HDual → AppendixCExtension.State,
        is_she_invariant_graph D g →
        (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) → g =ᵐ[M.probability] f) ∧
      (∀ g ∈ borelSlopeClass lam,
        ∃ U : AppendixC.PositiveReal → HermiteSobolev.HDual → AppendixCExtension.State,
          (∀ t : AppendixC.PositiveReal, Measurable (U t) ∧
            ∀ᵐ ω ∂M.probability,
              is_positive_time_borel_she_state (M.green ω) t g (U t ω)) ∧
          TendstoInMeasure M.probability
            (fun t ω => @dist AppendixCExtension.State D.1.toPseudoMetricSpace.toDist
              (U t ω) (f (M.noiseShift (t : ℝ) ω)))
            AppendixC.positiveInfinity (fun _ => (0 : ℝ))) ∧
      ∀ (T : Set ℝ≥0), T.Countable → ¬ BddAbove T →
        ∃ E : Set HermiteSobolev.HDual, MeasurableSet E ∧ M.probability E = 1 ∧
          ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
            ∃ U : PositiveSampledTime T → AppendixCExtension.State,
              (∀ t : PositiveSampledTime T,
                is_positive_time_borel_she_state
                  (M.green (M.noiseShift (-(t.1 : ℝ)) ω))
                  ⟨(t.1 : ℝ), t.2.2⟩ g (U t)) ∧
              Tendsto U (positiveSampledInfinity T) (𝓝 (f ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.fixed_slope_synchronization_provider ι P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
