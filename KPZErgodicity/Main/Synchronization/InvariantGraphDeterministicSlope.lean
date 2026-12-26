module

public import KPZErgodicity.Main.Synchronization.EternalEvolutionSampledTimes
public import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph

@[expose] public section

namespace KPZErgodicity

open MeasureTheory AppendixCExtension HermiteSobolev
open scoped ENNReal NNReal

/-- At a deterministic slope the signed attractors agree, have the stated growth,
 and form an invariant graph (`cor:1f1s`, `fi-inv`, `th:La.b`). -/
theorem invariant_graph_deterministic_slope
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∀ (M : SHEModel HDual), M.probability = completedMeasure P.1 →
      (∀ (h : H) (ω : HDual), M.noise (ι.1 h) ω = evaluation h ω) →
    ∀ (B : HDual → SignedCocycle), is_original_noise_busemann P.1 M.noise M.green B →
    ∀ (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N),
      is_she_cocycle M N D →
    ∀ (A : HDual → AttractorFamily),
      (∀ lam sig, Measurable (fun ω => A ω lam sig)) →
      (∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig)) →
    ∀ lam : ℝ,
      (∀ᵐ ω ∂M.probability, is_attractor_state (B ω) lam .minus (A ω lam .minus) ∧
        is_attractor_state (B ω) lam .plus (A ω lam .minus)) ∧
      is_she_invariant_graph D (fun ω => A ω lam .minus) ∧
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (A ω lam .minus) lam) := by
  intro M hP hrecall B hB N D hD A hAm hA lam
  let : MeasurableSpace HDual := completedSigma P.1
  -- Transfer fixed-slope sign agreement from the canonical fields to the model.
  obtain ⟨W, Z, B₀, hW, hrec, hZ, hB₀, _, hfields⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  have hsign : ∀ᵐ ω ∂M.probability, lam ∈ equalSignDomain (B ω) := by
    have h := original_noise_busemann_fixed_slope_sign_eq ι P W hW hrec Z hZ B₀ hB₀ lam
    rw [← hP] at h
    filter_upwards [h, hfields] with ω hω hf
    simpa only [← hf.2] using hω
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hA, hsign] with ω ha hs
    refine ⟨ha lam .minus, ?_⟩
    intro x
    rw [ha lam .minus x]
    simp only [equalSignDomain, Set.mem_ofPred_eq] at hs
    simp only [attractorProfile, normalizedBusemannSpatialProfile, hs]
  -- Sample eternal evolution at zero and an arbitrary positive time.
  · refine ⟨hAm lam .minus, ?_⟩
    intro t ht
    have he := eternal_evolution_sampled_times ι P M hP hrecall B hB N D hD A hA
      ({0, t} : Set ℝ≥0) (Set.toFinite _).countable
    filter_upwards [he] with ω he
    have h := he lam .minus 0 (by simp) t (by simp) (by simp)
    simpa [hD.2.1, M.shift_zero, sheCocyclePhi] using h
  -- The growth witness has the same profile, hence is the chosen state.
  · filter_upwards [hA, signed_growth_initial_data ι P M hP hrecall B hB] with ω ha hg
    obtain ⟨_, _, _, _, _, _, u, hu, hug⟩ := hg lam .minus
    have heq : A ω lam .minus = u := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact (ha lam .minus x).trans (hu x).symm
    simpa only [heq] using hug

end KPZErgodicity

end
