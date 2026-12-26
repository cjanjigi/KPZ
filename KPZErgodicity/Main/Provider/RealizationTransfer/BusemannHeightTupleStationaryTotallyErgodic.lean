module

public import KPZErgodicity.Proofs.RealizationTransfer.HeightStationarityCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open AppendixCExtension
open scoped Topology NNReal ENNReal
open scoped RealizationTransferSignedCocycle

/-- Provider for `KPZErgodicity.RealizationTransfer.busemann_height_tuple_stationary_totally_ergodic`; the proof is `KPZErgodicity.RealizationTransfer.Proofs.busemann_height_tuple_stationary_totally_ergodic_provider`. -/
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
by apply KPZErgodicity.RealizationTransfer.Proofs.busemann_height_tuple_stationary_totally_ergodic_provider; assumption

end KPZErgodicity.RealizationTransfer

end
