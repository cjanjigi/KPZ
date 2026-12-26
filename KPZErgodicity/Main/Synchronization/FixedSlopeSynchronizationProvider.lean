module

public import KPZErgodicity.Main.Synchronization.StateValuedFamily
public import KPZErgodicity.Main.Synchronization.InvariantGraphDeterministicSlope
public import KPZErgodicity.Main.Synchronization.InvariantCompetitorIdentification
public import KPZErgodicity.Main.Synchronization.BorelInputPullback
public import KPZErgodicity.Main.Synchronization.ErrorLawForwardTransport

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

/-- Fixed-slope synchronization and attraction, as in `cor:1f1s`. -/
theorem fixed_slope_synchronization_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
      (_hD : is_she_cocycle M N D) (lam : ℝ),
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
by
  intro M hP hrecall B hB N D hD lam
  obtain ⟨A, _, hAm, hA⟩ := exists_stateValuedFamily ι P M hP hrecall B hB
  -- Choose the minus representative once and establish its invariant graph properties.
  have hF := invariant_graph_deterministic_slope ι P M hP hrecall B hB N D hD A hAm hA lam
  refine ⟨fun ω => A ω lam .minus, hF.1, hF.2.1, hF.2.2, ?_, ?_, ?_⟩
  -- Identify every invariant competitor with this graph.
  · intro g hg hgrowth
    exact invariant_competitor_identification ι P M hP hrecall B hB N D hD A hA lam g hg hgrowth
  -- Transport the Borel input error law to forward time.
  · exact error_law_forward_transport ι P M hP hrecall B hB N D hD lam (fun ω => A ω lam .minus) hF.1 hF.2.1
  -- Use the same graph for the simultaneous sampled pullback limit.
  · exact borel_input_pullback ι P M hP hrecall B hB lam (fun ω => A ω lam .minus) hF.1

end KPZErgodicity

end
