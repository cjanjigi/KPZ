module

public import KPZErgodicity.Proofs.RealizationTransfer.TupleStationarityCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannMeasurabilityCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The restricted tuple path law and its profile law are stationary and totally
ergodic, as in `thm:inv-n.i`. -/
theorem busemann_tuple_stationary_totally_ergodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let Q := densityPathLaw A.probability B lam hm hdom
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (tupleSampleMeasure A.probability B lam hdom) ∧
    IsProbabilityMeasure Q ∧ IsProbabilityMeasure (densityProfilePathLaw Q) ∧
    StationaryTotallyErgodic Q ∧
    StationaryTotallyErgodic (densityProfilePathLaw Q) :=
  busemann_tuple_stationary_totally_ergodic_provider_of_deps
    canonical_pair_ae busemann_version_measurable_provider A Z hZ B hB n lam

end KPZErgodicity.RealizationTransfer.Proofs

end
