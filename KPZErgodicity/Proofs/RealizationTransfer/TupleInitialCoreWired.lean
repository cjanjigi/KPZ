module

public import KPZErgodicity.Proofs.RealizationTransfer.TupleInitialCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannMeasurabilityCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.DensityLaw
public import KPZErgodicity.Proofs.RealizationTransfer.TupleEvolutionLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- Transfer the initial tuple law and forward evolution from `thm:inv-n.i` and `Sols-n`. -/
theorem busemann_tuple_initial_stationary_totally_ergodic_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B)
    (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let Q := densityPathLaw A.probability B lam hm hdom
    let ν := densityClassLaw Q 0
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure ν ∧ ν (continuousTupleClasses n) = 1 ∧
    ∃ S : QuotientEvolution Ω, IsSols Z S ∧
      forwardDensityClassLaw Q = tuplePathLaw A.probability ν S ∧
      ForwardStationaryTotallyErgodic (tuplePathLaw A.probability ν S) := by
  exact busemann_tuple_initial_stationary_totally_ergodic_provider_of_deps
    canonical_pair_ae busemann_version_measurable_provider
    tuple_path_law_eq_of_green_law A Z hZ B hB n lam

end KPZErgodicity.RealizationTransfer.Proofs

end
