module

public import KPZErgodicity.Main.Synchronization.StateValuedFamily
public import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
public import KPZErgodicity.Main.Synchronization.SampledBasinMembership
public import KPZErgodicity.Main.Synchronization.EternalEvolutionSampledTimes
public import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence
public import KPZErgodicity.Main.Synchronization.SignSeparation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

/-- Simultaneous attraction for the single past-Green measurable family, assembled from the accepted steps of thm:1f1s. -/
theorem simultaneous_attraction_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 f) ω = HermiteSobolev.evaluation f ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
      (_hD : is_she_cocycle M N D),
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
              attractorProfile (B ω) lam .plus x < attractorProfile (B ω) lam .minus x)  := by
  intro M hP hrecall B hB N D hD
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- Choose the family before the sampled time set.
  obtain ⟨A, hAm, _, hA⟩ := exists_stateValuedFamily ι P M hP hrecall B hB
  refine ⟨A, hAm, ?_⟩
  intro T hT hUnbounded
  -- Intersect the simultaneous profile, basin, evolution and separation events.
  have hCommon : ∀ᵐ ω ∂M.probability, ∀ lam sig,
      is_attractor_state (B ω) lam sig (A ω lam sig) ∧
      A ω lam sig ∈ samplewiseAttractorBasin (fun r ω => M.noiseShift r ω) lam T ω ∧
      (∀ x, 0 < attractorProfile (B ω) lam sig x) ∧
      Continuous (attractorProfile (B ω) lam sig) ∧
      attractorProfile (B ω) lam sig 0 = 1 ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        sheCocyclePhi D (t - s) (M.noiseShift (s : ℝ) ω)
          (A (M.noiseShift (s : ℝ) ω) lam sig) = A (M.noiseShift (t : ℝ) ω) lam sig) ∧
      (lam ∉ exceptionalSlopes (B ω) → ∀ g ∈ globalAttractorBasin (fun r ω => M.noiseShift r ω) lam T,
        Tendsto (fun t : T => sheCocyclePhi D t.1 (M.noiseShift (-(t.1 : ℝ)) ω)
          (g (M.noiseShift (-(t.1 : ℝ)) ω))) (sampledPositiveInfinity T) (𝓝 (A ω lam sig))) ∧
      (lam ∈ exceptionalSlopes (B ω) →
        (∀ x : ℝ, 0 < x → attractorProfile (B ω) lam .minus x < attractorProfile (B ω) lam .plus x) ∧
        ∀ x : ℝ, x < 0 → attractorProfile (B ω) lam .plus x < attractorProfile (B ω) lam .minus x) := by
    filter_upwards [hA, signed_growth_initial_data ι P M hP hrecall B hB,
      sampled_basin_membership ι P M hP hrecall B hB A hA T hT hUnbounded,
      eternal_evolution_sampled_times ι P M hP hrecall B hB N D hD A hA T hT,
      global_basin_state_convergence ι P M hP hrecall B hB N D hD A hA T hT hUnbounded,
      attractor_sign_separation ι P M hP hrecall B hB] with ω hs hg hb he hc hsep
    intro lam sig
    obtain ⟨_, _, _, hp, hcont, hzero, _⟩ := hg lam sig
    exact ⟨hs lam sig, hb lam sig, hp, hcont, hzero, he lam sig,
      fun hn => hc lam hn sig, hsep lam⟩
  -- Replace the null exceptional set by a measurable null superset.
  obtain ⟨N₀, hsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hCommon)
  refine ⟨N₀ᶜ, hNm.compl, ?_, ?_⟩
  · rw [measure_compl hNm (measure_ne_top _ _), hNzero, measure_univ, tsub_zero]
  · intro ω hω
    classical
    by_contra hbad
    exact hω (hsub hbad)

end KPZErgodicity

end
