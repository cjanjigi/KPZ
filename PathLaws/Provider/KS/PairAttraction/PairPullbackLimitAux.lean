module

public import PathLaws.Frozen.KS.PairAttraction.HeightStationaryDatum
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
public import PathLaws.Provider.KS.PairAttraction.HeightStationaryDatumMem
import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalErgodicityModels
import KPZErgodicity.Main.Provider.LineLimit.LineBusemannLimitFixedSlope
import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann
import KPZErgodicity.Main.Synchronization.StateValuedFamily
import KPZErgodicity.Main.Synchronization.LineRatiosOneEvent
import KPZErgodicity.Proofs.RealizationTransfer.Dual
import KPZErgodicity.Proofs.RealizationTransfer.GreenComp
import HermiteSobolev.Gaussian.WhiteNoiseExtension
import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP HermiteSobolev KPZErgodicity MeasureTheory Set
open scoped Topology

/-- The common line and envelope event for two fixed directions in S, Proposition 2.11,
KS-E13–14. Uses `line_busemann_limit_fixed_slope_provider`,
`model_line_ratios_one_event`, and `exists_stateValuedFamily` on the canonical space,
then transfers the event by `raw_noise_factor` and `green_eq_of_noise_factor`. -/
theorem pair_pullback_line_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z)
    (lower upper : ℝ) :
    ∀ᵐ ω ∂P, ∀ lam : ℝ, lam = lower ∨ lam = upper →
      ∃ (b : SignedCocycle) (he : lam ∈ equalSignDomain b) (v : AppendixCExtension.State),
        is_attractor_state b lam .minus v ∧
        ∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
          is_line_busemann_limit (Z ω) b ⟨lam, he⟩ f ∧
          ∃ K c R : ℝ, 0 < K ∧ 0 < c ∧ R < 0 ∧
            ∀ (r : AppendixC.NonpositiveTime), r.1 ≤ R →
              ∀ x : ℝ, ∃ v : ℝ, is_line_source_ratio (Z ω) f r 0 0 0 x v ∧
                v ≤ K * Real.exp (c * |x|) := by
  -- Construct the canonical reference noise, Green field, and Busemann process.
  obtain ⟨i, hi, _⟩ := exists_unique_inclusion_provider
  let ι : Inclusion := ⟨i, hi⟩
  obtain ⟨Q₀, hQ, _⟩ := exists_unique_canonical_law_provider ι
  let Q : CanonicalMeasure ι := ⟨Q₀, hQ⟩
  let : IsProbabilityMeasure Q.1 := hQ.1
  obtain ⟨W₀, hW₀, hrecall⟩ := exists_white_noise_extension_provider ι Q
  have hw := (hermiteSobolev_isWhiteNoise_iff_aux Q.1 W₀).mp hW₀
  obtain ⟨Z₀, hZ₀, _⟩ := Provider.exists_regular_normalizedGreenField HDual Q.1 W₀ hw
  obtain ⟨B, hB⟩ := exists_original_noise_busemann_provider ι Q W₀ hw hrecall Z₀ hZ₀
  -- Retain this Green field when constructing the model used by the ratio-envelope theorem.
  obtain ⟨U₀, hU, _⟩ := exists_unique_l2_actions_provider
  let U : L2Actions := ⟨U₀, hU⟩
  obtain ⟨V₀, hV, _⟩ := exists_unique_test_actions_provider ι U
  let V : TestActions ι U := ⟨V₀, hV⟩
  obtain ⟨G, hG, _⟩ := exists_unique_dual_automorphisms_provider ι U V
  obtain ⟨hprob, _, _, M₀, _, _, hMP, hMW, _⟩ :=
    exists_canonical_ergodicity_models_provider ι U V Q W₀ G hW₀ hrecall hG
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ₀
  -- The noise factor is measure preserving for the raw canonical law.
  obtain ⟨π, hπ, hnoise⟩ :=
    KPZErgodicity.RealizationTransfer.Proofs.raw_noise_factor P W hW ι Q W₀ hw hrecall
  have hgreen :=
    KPZErgodicity.RealizationTransfer.Proofs.green_eq_of_noise_factor hπ hW hnoise hZ hZ₀
  have hpull (q : HDual → Prop) (hq : ∀ᵐ ω ∂Q.1, q ω) : ∀ᵐ ω ∂P, q (π ω) :=
    hπ.quasiMeasurePreserving.ae hq
  let : MeasurableSpace HDual := completedSigma Q.1
  have hfixed (lam : ℝ) :
      ∀ᵐ ω ∂completedMeasure Q.1, ∃ he : lam ∈ equalSignDomain (B ω),
        ∀ f, f ∈ AppendixC.initialDataClass lam →
          is_line_busemann_limit (Z₀ ω) (B ω) ⟨lam, he⟩ f := by
    obtain ⟨E, hE, hone, hline⟩ :=
      line_busemann_limit_fixed_slope_provider ι Q W₀ hw hrecall Z₀ hZ₀ B hB lam
    let : IsProbabilityMeasure (completedMeasure Q.1) := hprob
    have hae : ∀ᵐ ω ∂completedMeasure Q.1, ω ∈ E := (mem_ae_iff_prob_eq_one hE).2 hone
    exact hae.mono hline
  let M : @AppendixCExtension.SHEModel HDual (completedSigma Q.1) :=
    { M₀ with green := Z₀, rnField := by rw [hMP, hMW]; exact hZc }
  have hmodelP : M.probability = completedMeasure Q.1 := hMP
  have hmodelRecall (f : HermiteSobolev.H) (ω : HDual) :
      M.noise (ι.1 f) ω = evaluation f ω := by
    change M₀.noise (ι.1 f) ω = _
    rw [hMW]
    exact hrecall f ω
  have hmodelB : is_original_noise_busemann Q.1 M.noise M.green B := by
    change is_original_noise_busemann Q.1 M₀.noise Z₀ B
    rwa [hMW]
  have hEnvelope := model_line_ratios_one_event ι Q M hmodelP hmodelRecall B hmodelB
  obtain ⟨A, _, _, hA⟩ := exists_stateValuedFamily ι Q M hmodelP hmodelRecall B hmodelB
  rw [hmodelP] at hEnvelope hA
  -- Completion leaves the almost-sure filter unchanged, so the raw factor pulls back the event.
  have hcommon := (hfixed lower).and ((hfixed upper).and (hEnvelope.and hA))
  filter_upwards [hpull _ hcommon, hgreen] with ω hω hz
  obtain ⟨hl, hu, henv, ha⟩ := hω
  intro lam hlam
  obtain ⟨he, hline⟩ : ∃ he : lam ∈ equalSignDomain (B (π ω)),
      ∀ f, f ∈ AppendixC.initialDataClass lam →
        is_line_busemann_limit (Z₀ (π ω)) (B (π ω)) ⟨lam, he⟩ f := by
    rcases hlam with rfl | rfl
    · exact hl
    · exact hu
  refine ⟨B (π ω), he, A (π ω) lam .minus, ha lam .minus, fun f hf => ?_⟩
  rw [hz]
  exact ⟨hline f hf, (henv lam f hf).2⟩

end PathLaws.KS

end
