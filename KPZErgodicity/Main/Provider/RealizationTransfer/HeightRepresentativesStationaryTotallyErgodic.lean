module

public import KPZErgodicity.Proofs.RealizationTransfer.HeightStationarityCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- Provider for `KPZErgodicity.RealizationTransfer.height_representatives_stationary_totally_ergodic`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.height_representatives_stationary_totally_ergodic_provider`. -/
theorem height_representatives_stationary_totally_ergodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    (∀ (ω : TupleSample B lam) (t : ℝ) (i : Fin n) (x : ℝ),
      (heightRepresentatives (fun t i => logDensityState (densityTuple B lam ω t i)) t i).1 x =
        B ω.1 (lam i) .minus ((t,0),(t,x))) ∧
    StationaryTotallyErgodic (Measure.map heightRepresentatives H) :=
by apply KPZErgodicity.RealizationTransfer.Proofs.height_representatives_stationary_totally_ergodic_provider <;> assumption

end KPZErgodicity.RealizationTransfer

end
