module

public import KPZErgodicity.Main.Synchronization.LineRatiosOneEvent
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import HermiteSobolev.Gaussian.WhiteNoiseExtension
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.CanonicalNoise.SHEModel
public import GreensCDRP.CanonicalNoise.Covariances
public import GreensCDRP.CanonicalNoise.GreenFieldPullback
public import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms
public import HermiteSobolev.Symmetry.ShiftGroupLaws
public import HermiteSobolev.Symmetry.TestActions

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open KPZErgodicity.RealizationTransfer
open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

private theorem reference_model
    (ι : Inclusion) (P : CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HDual) (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ f ω, W (ι.1 f) ω = evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∃ M : SHEModel HDual, M.probability = completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z := by
  -- Complete the canonical dual action and retain the prescribed noise and Green field.
  obtain ⟨U, hU, _⟩ := exists_unique_l2_actions_provider
  obtain ⟨R, hR, _⟩ := exists_unique_test_actions_provider ι ⟨U, hU⟩
  obtain ⟨G, hG, _⟩ := exists_unique_dual_automorphisms_provider ι ⟨U, hU⟩ ⟨R, hR⟩
  have hWH := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P.1 W).mpr hW
  obtain ⟨hprob, hcomplete, hwhite, hpres, hcov, _⟩ :=
    GreensCDRP.canonical_cdrp_covariances_aux ι ⟨U, hU⟩ ⟨R, hR⟩ P W G hWH hrecall hG
  have hinv := generated_dual_group_measurePreserving_completion ι ⟨U, hU⟩ ⟨R, hR⟩ P G hG
  have hlaw := dual_shift_zero_add ι ⟨U, hU⟩ ⟨R, hR⟩ G hG
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HDual := completedSigma P.1
  let : PolishSpace HDual := polishSpace_HDual
  let := hprob
  have hborel : borel HDual ≤ completedSigma P.1 :=
    fun _ hs => (show @MeasurableSet HDual instMeasurableSpaceHDual _ from hs).nullMeasurableSet
  let θ : ℝ → HDual ≃ᵐ HDual := fun u =>
    { toEquiv := (G (.shift u 0)).toEquiv
      measurable_toFun := (hpres (.shift u 0)).measurable
      measurable_invFun := (hinv _ (Subgroup.inv_mem _
        (Subgroup.subset_closure ⟨.shift u 0, rfl⟩))).measurable }
  have hadd (u v : ℝ) (ω : HDual) : θ (u + v) ω = θ u (θ v ω) := by
    change G (.shift (u + v) 0) ω = G (.shift u 0) (G (.shift v 0) ω)
    simpa only [add_zero] using hlaw.2 u 0 v 0 ω
  have hshift (u : ℝ) (f g : L2)
      (hg : (g : Plane → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-u) 0 f) :
      (fun ω => W f (θ u ω)) =ᵐ[completedMeasure P.1] W g := by
    change (fun ω => W f (G (.shift u 0) ω)) =ᵐ[completedMeasure P.1] W g
    simpa only [neg_neg, neg_zero] using hcov (-u) 0 f g hg
  obtain ⟨M, _, hMP, hMW, hMZ, _⟩ := exists_sheModel_with_green (completedMeasure P.1)
    hcomplete hborel W hwhite Z hZc θ
      hlaw.1 hadd (fun u => (G (.shift u 0)).continuous) (fun u => hpres (.shift u 0)) hshift
  exact ⟨M, hMP, hMW, hMZ⟩


universe u

set_option linter.unusedVariables false in
/-- The common line event of `eq:buslim2` and `l2p-bnds`, assuming
`canonical_pair_ae` from KM-PROVE-RT-PAIR-WIRE. -/
theorem line_ratios_ae_of_deps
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
    (hB : ∃ D, Reconstructs D M.probability M.green B) :
    ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (F : AppendixC.InitialDatum),
      F ∈ AppendixC.initialDataClass lam →
      (lam ∉ exceptionalSlopes (B ω) →
        ∃ heq : lam ∈ equalSignDomain (B ω),
          is_line_busemann_limit (M.green ω) (B ω) ⟨lam, heq⟩ F) ∧
      ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
        ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
          ∀ x : ℝ, ∃ v : ℝ,
            is_line_source_ratio (M.green ω) F r 0 0 0 x v ∧
            v ≤ K * Real.exp (c * |x|)
 := by
  classical
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  -- Construct the reference noise, Green field, and Busemann field together.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨μ, hμ, _⟩ := exists_unique_canonical_law_provider ι
  let P : CanonicalMeasure ι := ⟨μ, hμ⟩
  let : IsProbabilityMeasure P.1 := hμ.1
  obtain ⟨W, hW, hr⟩ := exists_white_noise_extension_provider ι P
  have hw := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P.1 W).mp hW
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W hw
  obtain ⟨B₀, hB₀⟩ := KPZErgodicity.exists_original_noise_busemann_provider ι P W hw hr Z hZ
  obtain ⟨M₀, hP, hMW, hMZ⟩ := reference_model ι P W hw hr Z hZ
  -- Pull the common reference event through the simultaneous pair coupling.
  obtain ⟨π, hπ, _, hpair⟩ := h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green M.rnField B hB ι P W hw hr Z hZ B₀ hB₀
  let : MeasurableSpace HDual := completedSigma P.1
  have hevent := KPZErgodicity.model_line_ratios_one_event ι P M₀ hP (by simpa [hMW] using hr) B₀ (by simpa [hMW, hMZ] using hB₀)
  rw [hP, hMZ] at hevent
  filter_upwards [hπ.quasiMeasurePreserving.ae hevent, hpair] with ω hline ⟨hz, hb⟩
  rw [← hz, ← hb] at hline
  exact hline

end KPZErgodicity.RealizationTransfer.Proofs

end
