module

public import KPZErgodicity.Proofs.RealizationTransfer.Synchronization

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal

/-- Provider for `KPZErgodicity.RealizationTransfer.simultaneous_attraction`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.simultaneous_attraction_provider`. -/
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
            (lam ∈ exceptionalSlopes (B ω) → HasStrictAttractorSeparation (B ω) lam) :=
by apply KPZErgodicity.RealizationTransfer.Proofs.simultaneous_attraction_provider; assumption

end KPZErgodicity.RealizationTransfer

end
