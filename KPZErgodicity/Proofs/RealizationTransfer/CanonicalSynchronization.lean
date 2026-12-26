module

public import KPZErgodicity.Main.Synchronization.FixedSlopeSynchronizationProvider
public import KPZErgodicity.Main.Synchronization.SimultaneousAttractionProvider
public import KPZErgodicity.Main.Provider.RealizationTransfer.SignedCocycleMeasurability
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasForwardLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasSampledPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsNormalizedSignedProfile
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsSampledProfileInvariant
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasBasinPullbackLimit
public import KPZErgodicity.Frozen.Main.RealizationTransfer.HasStrictAttractorSeparation

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- Canonical specialization of `cor:1f1s`, using
`KPZErgodicity.fixed_slope_synchronization_provider`. -/
theorem canonical_fixed_slope_synchronization_provider
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HDual)
      (_hP : M.probability = completedMeasure P.1)
      (_hrecall : ∀ (h : H) (ω : HDual),
        M.noise (ι.1 h) ω = evaluation h ω)
      (B : HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
      (hD : is_she_cocycle M N D) (lam : ℝ),
    ∃ f : HDual → AppendixCExtension.State,
      (∀ᵐ ω ∂M.probability,
        is_attractor_state (B ω) lam .minus (f ω) ∧
        is_attractor_state (B ω) lam .plus (f ω)) ∧
      is_she_invariant_graph D f ∧
      (∀ᵐ ω ∂M.probability, state_has_slope_growth (f ω) lam) ∧
      (∀ g : HDual → AppendixCExtension.State,
        is_she_invariant_graph D g →
        (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) → g =ᵐ[M.probability] f) ∧
      (∀ g ∈ borelSlopeClass lam,
        HasForwardLimit M D hD.1 g f) ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set HDual, MeasurableSet E ∧ M.probability E = 1 ∧
          ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
            HasSampledPullbackLimit M T hunbounded ω g (f ω) := by
  intro M hP hrecall B hB N D hD lam
  exact KPZErgodicity.fixed_slope_synchronization_provider ι P M hP hrecall B hB N D hD lam

/-- Canonical specialization of `thm:1f1s`, using
`KPZErgodicity.simultaneous_attraction_provider`. -/
theorem canonical_simultaneous_attraction_provider
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HDual)
      (_hP : M.probability = completedMeasure P.1)
      (_hrecall : ∀ (f : H) (ω : HDual),
        M.noise (ι.1 f) ω = evaluation f ω)
      (B : HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B)
      (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N)
      (_hD : is_she_cocycle M N D),
    ∃ A : HDual → AttractorFamily,
      @Measurable _ _ (pastGreenSigma M.green) attractorFamilySigma A ∧
      ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
        ∃ E : Set HDual,
          MeasurableSet E ∧
          M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
          is_attractor_state (B ω) lam sig (A ω lam sig) ∧
          A ω lam sig ∈ samplewiseAttractorBasin
            (fun r ω => M.noiseShift r ω) lam T ω ∧
          IsNormalizedSignedProfile (B ω) lam sig ∧
          IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
          (lam ∉ exceptionalSlopes (B ω) →
            HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
          (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) := by
  intro M hP hrecall B hB N D hD
  obtain ⟨A, hAm, hA⟩ :=
    KPZErgodicity.simultaneous_attraction_provider ι P M hP hrecall B hB N D hD
  refine ⟨A, hAm, ?_⟩
  intro T hT hunbounded
  simpa [IsNormalizedSignedProfile, IsSampledProfileInvariant,
    HasBasinPullbackLimit, HasStrictAttractorSeparation, ← and_assoc] using
      hA T hT hunbounded

end KPZErgodicity.RealizationTransfer.Proofs

end
