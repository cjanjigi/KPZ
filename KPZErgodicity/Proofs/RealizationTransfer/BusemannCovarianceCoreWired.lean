module

public import KPZErgodicity.Proofs.RealizationTransfer.BusemannCovarianceCore
public import KPZErgodicity.Proofs.RealizationTransfer.BusemannFactorCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The realization covariance identities transfer from the canonical field in `thm:bcov.i`–`thm:bcov.iii`. -/
theorem busemann_covariance_provider {Ω : Type*} [MeasurableSpace Ω]
    (A : AdmissibleRealization Ω) (B : Ω → SignedCocycle)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField A.probability A.noise Z)
    (hB : ∃ D, Reconstructs D A.probability Z B) :
    (∀ r z : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShift r z (B (A.action (.shift (-r) (-z)) ω)) = B ω) ∧
    (∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleReflection (B (A.action .spaceReflection ω)) = B ω) ∧
    ∀ r c : ℝ, ∃ E : Set Ω, MeasurableSet E ∧ A.probability E = 1 ∧
      ∀ ω ∈ E, signedCocycleShear r c (B (A.action (.shear r c) ω)) = B ω :=
  busemann_covariance_provider_of_deps
    exists_busemann_noise_factor_provider A B Z hZ hB

end KPZErgodicity.RealizationTransfer.Proofs

end
