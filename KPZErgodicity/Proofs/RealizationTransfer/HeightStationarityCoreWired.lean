module

public import KPZErgodicity.Proofs.RealizationTransfer.HeightStationarityCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannMeasurabilityCoreWired
public import KPZErgodicity.Proofs.RealizationTransfer.HeightEvolutionLaw

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The Busemann height tuple and its forward evolution are stationary and totally
 ergodic, as in `thm:KPZinv-n.i`. -/
theorem busemann_height_tuple_stationary_totally_ergodic_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D A.probability Z B) (n : ℕ) (lam : Fin n → ℝ) :
    ∃ hm : Measurable B, ∃ hdom : MeasurableSet {ω | B ω ∈ busemannTupleDomain lam},
    let H := heightPathLaw (densityPathLaw A.probability B lam hm hdom)
    (∀ᵐ ω ∂A.probability, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (heightClassLaw H 0) ∧ IsProbabilityMeasure H ∧
    StationaryTotallyErgodic H ∧
    let M := A.sheModel Z hZ
    let ν := heightClassLaw H 0
    is_invariant_height_tuple_initial M ν ∧
    forwardHeightClassLaw H = heightTuplePathLaw M ν ∧
    ForwardStationaryTotallyErgodic (heightTuplePathLaw M ν) :=
  busemann_height_tuple_stationary_totally_ergodic_provider_of_deps
    canonical_pair_ae busemann_version_measurable_provider height_tuple_path_law_eq_provider
    A Z hZ B hB n lam

/-- The normalized Busemann height representatives are stationary and totally
 ergodic, as in `thm:KPZinv-n.i`. -/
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
  height_representatives_stationary_totally_ergodic_provider_of_deps
    canonical_pair_ae busemann_version_measurable_provider A Z hZ B hB n lam

end KPZErgodicity.RealizationTransfer.Proofs

end
