module

public import KPZErgodicity.Proofs.RealizationTransfer.Model
public import KPZErgodicity.Proofs.RealizationTransfer.FixedSlopeCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.SimultaneousCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Fixed-slope synchronization on the given realization, `cor:1f1s`. -/
theorem fixed_slope_synchronization_provider {Ω : Type*} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B) :
    let M := R.sheModel Z hZ
    ∃ (N : AppendixE.WhiteNoiseBase R.probability) (D : SHECocycle N)
      (hD : is_she_cocycle M N D), (∀ r ω, N.theta r ω = R.action (.shift r 0) ω) ∧
      ∀ lam : ℝ,
      ∃ f : Ω → AppendixCExtension.State,
        (∀ᵐ ω ∂M.probability,
          IsAttractorClass (B ω) lam .minus (f ω) ∧
          IsAttractorClass (B ω) lam .plus (f ω)) ∧
        is_she_invariant_graph D f ∧
        (∀ᵐ ω ∂M.probability, state_has_slope_growth (f ω) lam) ∧
        (∀ g : Ω → AppendixCExtension.State,
          is_she_invariant_graph D g →
          (∀ᵐ ω ∂M.probability, state_has_slope_growth (g ω) lam) → g =ᵐ[M.probability] f) ∧
        (∀ g ∈ borelSlopeClass lam,
          HasForwardLimit M D hD.1 g f) ∧
        ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
          ∃ E : Set Ω, MeasurableSet E ∧ M.probability E = 1 ∧
            ∀ ω ∈ E, ∀ g ∈ borelSlopeClass lam,
              HasSampledPullbackLimit M T hunbounded ω g (f ω)
 := by
  -- Construct the cocycle and its exact temporal action once.
  obtain ⟨N, D, hD, htheta⟩ := AdmissibleRealization.exists_she_cocycle_provider R Z hZ
  refine ⟨N, D, hD, htheta, ?_⟩
  -- Apply fixed-slope synchronization to those witnesses and the supplied B.
  intro lam
  exact fixed_slope_synchronization_of_cocycle_provider (R.sheModel Z hZ) B hB N D hD lam

/-- Simultaneous attraction on the given realization, `thm:1f1s`. -/
theorem simultaneous_attraction_provider {Ω : Type*} [MeasurableSpace Ω]
    (R : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField R.probability R.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D R.probability Z B) :
    let M := R.sheModel Z hZ
    ∃ (N : AppendixE.WhiteNoiseBase R.probability) (D : SHECocycle N),
      is_she_cocycle M N D ∧ (∀ r ω, N.theta r ω = R.action (.shift r 0) ω) ∧
      ∃ A : Ω → AttractorFamily,
        @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
        ∀ (T : Set ℝ≥0), T.Countable → ∀ hunbounded : ¬ BddAbove T,
          ∃ E : Set Ω,
            MeasurableSet E ∧
            M.probability E = 1 ∧ ∀ ω ∈ E, ∀ (lam : ℝ) (sig : BusemannSign),
            IsAttractorClass (B ω) lam sig (A ω lam sig) ∧
            A ω lam sig ∈ samplewiseAttractorBasin
              (fun r ω => M.noiseShift r ω) lam T ω ∧
            IsNormalizedSignedProfile (B ω) lam sig ∧
            IsSampledProfileInvariant M D T ω (fun ω' => A ω' lam sig) ∧
            (lam ∉ exceptionalSlopes (B ω) →
              HasBasinPullbackLimit M D T hunbounded ω lam (A ω lam sig)) ∧
            (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) := by
  -- Construct the cocycle and its exact temporal action once.
  obtain ⟨N, D, hD, htheta⟩ := AdmissibleRealization.exists_she_cocycle_provider R Z hZ
  refine ⟨N, D, hD, htheta, ?_⟩
  -- Apply simultaneous attraction to those witnesses and the supplied B.
  exact simultaneous_attraction_of_cocycle_provider (R.sheModel Z hZ) B hB N D hD

end KPZErgodicity.RealizationTransfer.Proofs

end
