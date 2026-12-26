module

public import KPZErgodicity.Proofs.RealizationTransfer.SyncShiftCore
public import KPZErgodicity.Proofs.RealizationTransfer.CanonicalPairCoreWired

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

/-- The signed Busemann profile shifts with the noise, as in `thm:bcov.i`.
This applies the joint canonical realization result from KM-PROVE-RT-PAIR-WIRE. -/
theorem shifted_profile_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B) (r : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
      B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) =
        B ω lam sig ((r, 0), (r, x)) := by
  exact shifted_profile_coordinates_of_deps canonical_pair_ae M B hB r

end KPZErgodicity.RealizationTransfer.Proofs

end
