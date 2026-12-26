module

public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
import KPZErgodicity.Main.Synchronization.LineRatiosOneEvent
import KPZErgodicity.Proofs.RealizationTransfer.Dual
import KPZErgodicity.Proofs.RealizationTransfer.GreenComp
import KPZErgodicity.Proofs.RealizationTransfer.TupleClassificationCoreAux
import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP HermiteSobolev KPZErgodicity MeasureTheory
open KPZErgodicity.RealizationTransfer.Proofs

/-- The `l2p-bnds` part of `KPZErgodicity.model_line_ratios_one_event` holds on any
white-noise realization. Only the Green field needs to agree along the noise factor. -/
theorem line_source_majorant_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
      F ∈ AppendixC.initialDataClass lam →
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R → ∀ x : ℝ, ∃ v : ℝ,
          is_line_source_ratio (Z ω) F r 0 0 0 x v ∧ v ≤ K * Real.exp (c * |x|) := by
  -- Choose the canonical noise, Green field and Busemann field together.
  obtain ⟨ι, Q, W₀, hW₀, hrecall, Z₀, hZ₀, B₀, hB₀⟩ := exists_canonical_classification_inputs
  have hMajorant : ∀ᵐ ω ∂Q.1, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
      F ∈ AppendixC.initialDataClass lam →
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R → ∀ x : ℝ, ∃ v : ℝ,
          is_line_source_ratio (Z₀ ω) F r 0 0 0 x v ∧ v ≤ K * Real.exp (c * |x|) := by
    -- Retain the chosen Green field in the completed canonical model.
    obtain ⟨U₀, hU, _⟩ := L2Actions.exists_unique
    let U : L2Actions := ⟨U₀, hU⟩
    obtain ⟨T₀, hT, _⟩ := TestActions.exists_unique ι U
    let T : TestActions ι U := ⟨T₀, hT⟩
    obtain ⟨G, hG, _⟩ := TestActions.exists_unique_dualAutomorphisms ι U T
    obtain ⟨_, _, _, M, _, _, hMP, hMW, _⟩ :=
      exists_canonical_ergodicity_models_provider ι U T Q W₀ G hW₀ hrecall hG
    have hZ₀c := isNormalizedGreenField_completion hZ₀
    let : MeasurableSpace HDual := completedSigma Q.1
    have hZM : IsNormalizedGreenField M.probability M.noise Z₀ := by
      rw [hMP, hMW]
      exact hZ₀c
    let M₀ : AppendixCExtension.SHEModel HDual := { M with green := Z₀, rnField := hZM }
    have hM₀P : M₀.probability = completedMeasure Q.1 := hMP
    -- Keep the all-slope majorant and use equality of the completed and raw ae filters.
    have hLine := model_line_ratios_one_event ι Q M₀ hM₀P
      (fun f ω => by simpa only [M₀, hMW] using hrecall f ω)
      B₀ (by simpa only [M₀, hMW] using hB₀)
    rw [hM₀P] at hLine
    exact hLine.mono fun _ hω lam F hF => (hω lam F hF).2
  -- Pull back the entire event and use the almost-sure equality of Green fields.
  obtain ⟨π, hπ, hnoise⟩ := raw_noise_factor P W hW ι Q W₀ hW₀ hrecall
  have hGreen := green_eq_of_noise_factor hπ hW hnoise hZ hZ₀
  filter_upwards [hπ.quasiMeasurePreserving.ae hMajorant, hGreen] with ω hω hz
  change Z ω = Z₀ (π ω) at hz
  rwa [hz]

end PathLaws.KS

end
