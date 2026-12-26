module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Main.Synchronization.ShiftedBusemannCoordinates
import HermiteSobolev.Space.Inclusion
import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms
import HermiteSobolev.Symmetry.L2Actions
import HermiteSobolev.Symmetry.TestActions
import HermiteSobolev.Symmetry.NoiseCovariance
import HermiteSobolev.Space.DualBorel
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import GreensCDRP.Setting.Provider.RnFieldRegular
import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle
universe u

set_option linter.unusedVariables false in
/-- The time-zero coordinates shift as in `thm:bcov.i`, assuming the joint
projection `canonical_pair_ae` from `KM-PROVE-RT-PAIR-WIRE`. -/
theorem shifted_profile_coordinates_of_deps
    (h_canonical_pair_ae :
      ∀ {Ω : Type u} [MeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise μ W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField μ W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D μ Z B)
          (ι : Inclusion) (P : CanonicalMeasure ι)
          (W₀ : GreensCDRP.SpaceTimeNoise HDual) (hW₀ : GreensCDRP.IsWhiteNoise P.1 W₀)
          (hrecall : ∀ f ω, W₀ (ι.1 f) ω = evaluation f ω)
          (Z₀ : GreensCDRP.NormalizedGreenField HDual)
          (hZ₀ : GreensCDRP.IsNormalizedGreenField P.1 W₀ Z₀)
          (B₀ : HDual → SignedCocycle) (hB₀ : is_original_noise_busemann P.1 W₀ Z₀ B₀),
      ∃ π : Ω → HDual,
            @MeasurePreserving _ _ _ (completedSigma P.1) π μ (completedMeasure P.1) ∧
            (∀ f, W f =ᵐ[μ] W₀ f ∘ π) ∧
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω))) {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B) (r : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
      B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) =
        B ω lam sig ((r, 0), (r, x)) := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  -- Choose the canonical reference noise, Green field and signed field.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨p, hp, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨p, hp⟩
  let : IsProbabilityMeasure P.1 := P.2.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension_provider ι P
  obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField _ P.1 W₀ hW₀
  obtain ⟨B₀, hB₀, _⟩ := exists_busemann_process_provider ι P W₀ hW₀ hrecall Z₀ hZ₀
  obtain ⟨π, hπ, hnoise, hfields⟩ :=
    h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green M.rnField B hB
      ι P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀
  obtain ⟨u, hu, _⟩ := exists_unique_l2_actions_provider
  let U : L2Actions := ⟨u, hu⟩
  obtain ⟨a, ha, _⟩ := exists_unique_test_actions_provider ι U
  let R : TestActions ι U := ⟨a, ha⟩
  obtain ⟨G, hG, _⟩ := exists_unique_dual_automorphisms_provider ι U R
  let q : Symmetry := .shift r 0
  -- Compare each fixed test on the two shifted projections.
  have htest (h : H) : ∀ᵐ ω ∂M.probability,
      evaluation h (π (M.noiseShift r ω)) = evaluation h (G q (π ω)) := by
    let f : L2 := ι.1 h
    let g : L2 := U.1 (inverseSymmetry q) f
    have hplane : planeAction (inverseSymmetry q) f = GreensCDRP.shiftFun (-r) 0 f := by
      funext ⟨t, x⟩
      simp only [q, inverseSymmetry, neg_zero, planeAction, GreensCDRP.shiftFun]
    have hg : (g : Plane → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-r) 0 f :=
      hplane ▸ U.2 (inverseSymmetry q) f
    have hmodel := M.noise_covariance r f g hg
    have hdual := white_noise_symmetry_completion ι U R P W₀ hW₀ hrecall G hG q f
    have hpull := (M.shiftPreserving r).quasiMeasurePreserving.ae_eq_comp (hnoise f)
    have hd := by
      letI : MeasurableSpace HDual := completedSigma P.1
      exact hπ.quasiMeasurePreserving.ae hdual
    filter_upwards [hpull, hmodel, hnoise g, hd] with ω hp hm hn hd
    calc
      evaluation h (π (M.noiseShift r ω)) = W₀ f (π (M.noiseShift r ω)) := (hrecall h _).symm
      _ = M.noise f (M.noiseShift r ω) := hp.symm
      _ = M.noise g ω := hm
      _ = W₀ g (π ω) := hn
      _ = W₀ f (G q (π ω)) := hd.symm
      _ = evaluation h (G q (π ω)) := hrecall h _
  -- A countable dense test family determines the dual point.
  let : TopologicalSpace.SeparableSpace H := separableSpace_H_provider
  let d := TopologicalSpace.denseSeq H
  have hdense : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  have htests : ∀ᵐ ω ∂M.probability, ∀ n : ℕ,
      evaluation (d n) (π (M.noiseShift r ω)) = evaluation (d n) (G q (π ω)) :=
    ae_all_iff.mpr (fun n => htest (d n))
  have haction : ∀ᵐ ω ∂M.probability, π (M.noiseShift r ω) = G q (π ω) := by
    filter_upwards [htests] with ω hω
    have he := hdense.equalizer (π (M.noiseShift r ω)).continuous (G q (π ω)).continuous (funext hω)
    exact ContinuousLinearMap.ext (congrFun he)
  -- Pull back the joint field equality and the reference covariance event.
  have hshiftfields := (M.shiftPreserving r).quasiMeasurePreserving.ae hfields
  obtain ⟨E, hE, hEone, hcov⟩ :=
    busemann_shift_covariance_provider ι U R P W₀ hW₀ hrecall Z₀ hZ₀ B₀ hB₀ (-r) 0
  have hEae : @Filter.Eventually HDual (fun ω => ω ∈ E) (MeasureTheory.ae (completedMeasure P.1)) := by
    let : MeasurableSpace HDual := completedSigma P.1
    let : IsProbabilityMeasure (completedMeasure P.1) := ⟨(Measure.completion_apply P.1 Set.univ).trans measure_univ⟩
    exact ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hEone)
  have hEp := by
    let : MeasurableSpace HDual := completedSigma P.1
    exact hπ.quasiMeasurePreserving.ae hEae
  have hG_apply (ω : HDual) : G q ω = dualSymmetry R q ω :=
    congrArg (fun T : HDual →L[ℝ] HDual => T ω) (hG q)
  filter_upwards [haction, hfields, hshiftfields, hEp] with ω hshift hb hbshift hω
  intro lam sig x
  have hcoord : B₀ (G q (π ω)) lam sig ((0, 0), (0, x)) =
      B₀ (π ω) lam sig ((r, 0), (r, x)) := by
    rw [hG_apply]
    simpa only [q, signedCocycleShift, ContinuousMap.coe_mk, neg_neg, neg_zero,
      add_neg_cancel, add_zero] using hcov r 0 r x lam sig (π ω) hω
  rw [hbshift.2, hshift, hb.2]
  exact hcoord

end KPZErgodicity.RealizationTransfer.Proofs
end
