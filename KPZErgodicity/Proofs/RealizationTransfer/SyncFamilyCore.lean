module

public import KPZErgodicity.Frozen.Main.RealizationTransfer.PastGreenField
public import KPZErgodicity.Frozen.Main.RealizationTransfer.Reconstructs
public import KPZErgodicity.Frozen.Main.RealizationTransfer.IsAttractorClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Main.GreenReconstruction.GreenSignedFamily
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Ratio
public import KPZErgodicity.Main.Provider.BusemannDense.R1.Slopes
public import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
public import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
public import KPZErgodicity.CanonicalNoise.Provider.ExistsCompletedErgodicityModel
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory ProbabilityTheory Filter HermiteSobolev AppendixCExtension
open scoped Topology NNReal ENNReal RealizationTransferSignedCocycle

universe u

-- As in PastGreenCoordinates, fill the unused future coordinates with zero.
private noncomputable def pastCountableGreenReadout (z : GreensCDRP.NormalizedGreenFunction) :
    CountableGreenReadout :=
  fun q => if q.1.2.1 ≤ 0 then countableGreenReadout z q else 0

private theorem measurable_pastCountableGreenReadout
    {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω) :
    @Measurable _ _ (pastGreenField Z) _ (fun ω => pastCountableGreenReadout (Z ω)) := by
  let : MeasurableSpace Ω := pastGreenField Z
  apply Measurable.of_eval
  intro q
  by_cases hq : q.1.2.1 ≤ 0
  · let p : PastGreenEndpoint :=
      ⟨rationalCocycleEndpoint q.1, Rat.cast_lt.mpr q.2, Rat.cast_nonpos.mpr hq⟩
    have hp : Measurable (fun ω => GreensCDRP.sheGreen (Z ω) 1
        ⟨(p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2), p.2.1⟩) :=
      Measurable.of_comap_le (le_iSup (fun p : PastGreenEndpoint =>
        MeasurableSpace.comap (fun ω => GreensCDRP.sheGreen (Z ω) 1
          ⟨(p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2), p.2.1⟩) (borel ℝ)) p)
    simpa only [pastCountableGreenReadout, ite_eq_left hq, countableGreenReadout,
      p, rationalCocycleEndpoint] using hp
  · simp only [pastCountableGreenReadout, ite_eq_right hq]
    exact measurable_const

-- The two endpoints in each guarded Green ratio have terminal time zero.
private theorem pastCountableGreenRatio_eq (z : GreensCDRP.NormalizedGreenFunction)
    (lam q : ℚ) (n : ℕ) :
    countableGreenRatio lam ((0, 0), (0, q)) n (pastCountableGreenReadout z) =
      countableGreenRatio lam ((0, 0), (0, q)) n (countableGreenReadout z) := by
  unfold countableGreenRatio
  split_ifs
  · simp only [pastCountableGreenReadout, le_refl, ite_true]
  · rfl

-- Take the logarithm of the rational ray limit as in eq:buslimhat.
private theorem pastGreen_log_readout_eq (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℚ) (b : ContinuousCocycle) (h : is_dense_green_ratio_limit z lam b) (q : ℚ) :
    rationalCocycleLogReadout lam (pastCountableGreenReadout z) ((0, 0), (0, q)) =
      b ((0, 0), (0, (q : ℝ))) := by
  obtain ⟨v, hv, ht⟩ := h ((0, 0), (0, q))
  have hratio := countableGreenRatio_eventually_eq z lam ((0, 0), (0, q)) v hv
  have hlimit := ht.congr' (hratio.mono fun n hn =>
    ((pastCountableGreenRatio_eq z lam q n).trans hn).symm)
  have hread := countableGreenRatioLimit_eq_of_tendsto lam ((0, 0), (0, q))
    (pastCountableGreenReadout z) _ hlimit
  simp only [rationalCocycleLogReadout, hread, Real.log_exp, rationalCocycleEndpoint, Rat.cast_zero]

private noncomputable def pastGreenApprox {Ω : Type*}
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (lam : ℝ) (sig : BusemannSign) (q : ℚ) (n : ℕ) (ω : Ω) : ℝ :=
  rationalCocycleLogReadout (greenSignedApprox sig n lam)
    (pastCountableGreenReadout (Z ω)) ((0, 0), (0, q))

private theorem exists_pastGreen_profile_coordinates
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : GreensCDRP.NormalizedGreenField Ω} {B : Ω → SignedCocycle}
    (hB : Reconstructs rationalBusemannSlopes P Z B) :
    ∃ L : Ω → ℝ → BusemannSign → ℚ → ℝ,
      (∀ lam sig q, @Measurable _ _ (pastGreenField Z) _ (fun ω => L ω lam sig q)) ∧
      (∀ᵐ ω ∂P, ∀ lam sig q, L ω lam sig q = attractorProfile (B ω) lam sig (q : ℝ)) := by
  refine ⟨fun ω lam sig q => Real.exp (limUnder atTop (fun n => pastGreenApprox Z lam sig q n ω)),
    ?_, ?_⟩
  · -- Form the scalar limits in the raw past Green field.
    intro lam sig q
    let : MeasurableSpace Ω := pastGreenField Z
    have hf (n : ℕ) : Measurable (pastGreenApprox Z lam sig q n) :=
      (measurable_pi_apply ((0, 0), (0, q))).comp
        ((measurable_rationalCocycleLogReadout (greenSignedApprox sig n lam)).comp
          (measurable_pastCountableGreenReadout Z))
    exact Real.measurable_exp.comp
      (StronglyMeasurable.limUnder (l := atTop) (fun n => (hf n).stronglyMeasurable)).measurable
  · -- On the reconstruction event, Buscont identifies both signed limits.
    filter_upwards [hB.2.2.2] with ω hω
    intro lam sig q
    let a (n : ℕ) : DenseSlopeIndex rationalBusemannSlopes :=
      ⟨(greenSignedApprox sig n lam : ℝ), ⟨greenSignedApprox sig n lam, rfl⟩⟩
    have ha : Tendsto a atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (match sig with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_greenSignedApprox lam sig)
    have hsigned := hω.2 lam sig ((0, 0), (0, (q : ℝ)))
    have hlim : Tendsto (fun n => B ω (a n : ℝ) .minus ((0, 0), (0, (q : ℝ)))) atTop
        (𝓝 (B ω lam sig ((0, 0), (0, (q : ℝ))))) := by
      cases sig <;> simp only [dense_signed_limit] at hsigned <;> exact hsigned.comp ha
    have hread_eq (n : ℕ) :
        pastGreenApprox Z lam sig q n ω = B ω (a n : ℝ) .minus ((0, 0), (0, (q : ℝ))) :=
      pastGreen_log_readout_eq _ _ _
        ((is_dense_green_ratio_limit_v2_rat_provider _ (greenSignedApprox sig n lam) _).mp
          (hω.1 (a n))) q
    have hread := hlim.congr' (Eventually.of_forall fun n => (hread_eq n).symm)
    change Real.exp (limUnder atTop (fun n => pastGreenApprox Z lam sig q n ω)) =
      Real.exp (B ω lam sig ((0, 0), (0, (q : ℝ))))
    rw [hread.limUnder_eq]

private theorem pastGreenField_le {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    pastGreenField M.green ≤ (inferInstance : MeasurableSpace Ω) := by
  apply iSup_le
  intro q
  apply Measurable.comap_le
  exact ((ContinuousMap.measurable_eval
    (⟨(q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2), q.2.1.le⟩, (1 : ℝ))).comp M.rnField.1).const_mul _

private theorem isAttractorClass_of_is_attractor_state
    {b : SignedCocycle} {lam : ℝ} {sig : BusemannSign} {u : State}
    (hu : is_attractor_state b lam sig u) : IsAttractorClass b lam sig u := by
  refine ⟨u.1, hu, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change u.1.1 x / u.1.1 0 = u.1.1 x
  rw [u.2, div_one]

-- The settled dependency signatures retain the names of their premises.
set_option linter.unusedVariables false in
/-- The family in `f-la6` and `thm:1f1s` is measurable from raw past Green
evaluations. The manuscript cites `main:Bus(Bproc.indep)` for past-noise
measurability; KE22 repairs the raw past-Green reconstruction via the readout
`exists_pastGreen_profile_coordinates`. The measurable retraction recovers the
state supplied by `signed_growth_initial_data` on the common `bus:exp3` event
pulled back by `canonical_pair_ae` from KM-PROVE-RT-PAIR-WIRE. The readout uses
`reconstructs_on_provider` from KM-PROVE-RT-REBASE-WIRE to change to rational
slopes. -/
theorem exists_past_attractor_family_of_deps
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
            (∀ᵐ ω ∂μ, Z ω = Z₀ (π ω) ∧ B ω = B₀ (π ω)))
    (h_reconstructs_on_provider :
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
          (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
          (B : Ω → SignedCocycle) (hB : ∃ D, Reconstructs D P Z B)
          (D : Set ℝ) (hc : D.Countable) (hd : Dense D),
      Reconstructs D P Z B) {Ω : Type u} [MeasurableSpace Ω]
    (M : SHEModel Ω) (B : Ω → SignedCocycle)
    (hB : ∃ D, Reconstructs D M.probability M.green B) :
    ∃ A : Ω → AttractorFamily,
      @Measurable _ _ (pastGreenField M.green) attractorFamilySigma A ∧
      (∀ lam sig, Measurable (fun ω => A ω lam sig)) ∧
      ∀ᵐ ω ∂M.probability, ∀ lam sig, IsAttractorClass (B ω) lam sig (A ω lam sig) := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  let : M.probability.IsComplete := M.complete
  -- Change to the rational dense slopes and recover the past profile coordinates.
  have hrat : Reconstructs rationalBusemannSlopes M.probability M.green B :=
    h_reconstructs_on_provider M.probability M.noise M.whiteNoise M.green M.rnField B hB
      rationalBusemannSlopes countable_rationalBusemannSlopes_provider dense_rationalBusemannSlopes_provider
  obtain ⟨L, hL, hLeq⟩ := exists_pastGreen_profile_coordinates hrat
  -- Extend the inverse of rational state coordinates using the constant unit profile.
  have hunit : (fun _ : ℝ => (1 : ℝ)) ∈ GreensCDRP.cicm := by
    refine ⟨continuous_const, fun _ => zero_lt_one, fun a ha => ?_⟩
    simp only [mul_one, ← neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  let unitState : State := ⟨⟨_, hunit⟩, rfl⟩
  obtain ⟨R, hR, hRid⟩ := exists_measurable_stateRationalRetraction unitState
  let A : Ω → AttractorFamily := fun ω lam sig => R (L ω lam sig)
  have hpast (lam sig) : @Measurable _ _ (pastGreenField M.green) _ (fun ω => A ω lam sig) := by
    let : MeasurableSpace Ω := pastGreenField M.green
    exact hR.comp (Measurable.of_eval (hL lam sig))
  -- The family sigma-algebra is generated by the slope and sign profiles.
  refine ⟨A, ?_, fun lam sig => (hpast lam sig).mono (pastGreenField_le M) le_rfl, ?_⟩
  · have hprofile : Measurable stateContinuousProfile := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact (continuous_profile_value_provider.comp
        (continuous_subtype_val.prodMk continuous_const)).measurable
    apply Measurable.of_comap_le
    rw [attractorFamilySigma, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro lam
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro sig
    rw [MeasurableSpace.comap_comp]
    exact (hprofile.comp (hpast lam sig)).comap_le
  -- Use the same reference Green field for the paired law and signed growth.
  · obtain ⟨ι, _, _, P, W₀, _, hW₀, hrecall, _, _, _, _, M₀, _, _, hP, hnoise, _⟩ :=
      exists_completed_ergodicity_model_provider
    have hwhite := (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P.1 W₀).mp hW₀
    let : IsProbabilityMeasure P.1 := P.2.1
    obtain ⟨Z₀, hZ₀, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P.1 W₀ hwhite
    obtain ⟨B₀, hB₀⟩ := exists_original_noise_busemann_provider ι P W₀ hwhite hrecall Z₀ hZ₀
    obtain ⟨π, hπ, _, hpair⟩ := h_canonical_pair_ae M.probability M.noise M.whiteNoise M.green
      M.rnField B hB ι P W₀ hwhite hrecall Z₀ hZ₀ B₀ hB₀
    have hZ₀c := GreensCDRP.isNormalizedGreenField_completion hZ₀
    let : MeasurableSpace HDual := completedSigma P.1
    have hfield : GreensCDRP.IsNormalizedGreenField M₀.probability M₀.noise Z₀ := by
      rw [hP, hnoise]
      exact hZ₀c
    let Mref : SHEModel HDual := { M₀ with green := Z₀, rnField := hfield }
    have hP_ref : Mref.probability = completedMeasure P.1 := hP
    have hrecall_ref (f : H) (ω : HDual) : Mref.noise (ι.1 f) ω = evaluation f ω := by
      change M₀.noise (ι.1 f) ω = evaluation f ω
      rw [hnoise]
      exact hrecall f ω
    have hB_ref : is_original_noise_busemann P.1 Mref.noise Mref.green B₀ := by
      change is_original_noise_busemann P.1 M₀.noise Z₀ B₀
      rw [hnoise]
      exact hB₀
    have hgrowth := signed_growth_initial_data ι P Mref hP_ref hrecall_ref B₀ hB_ref
    rw [hP_ref] at hgrowth
    -- Pull the common growth event back under the measure-preserving pair.
    have hstate : ∀ᵐ ω ∂completedMeasure P.1,
        ∀ lam sig, ∃ v : State, is_attractor_state (B₀ ω) lam sig v := by
      filter_upwards [hgrowth] with ω hω
      intro lam sig
      obtain ⟨_, _, _, _, _, _, v, hv, _⟩ := hω lam sig
      exact ⟨v, hv⟩
    have hstate_ae := hπ.quasiMeasurePreserving.ae hstate
    filter_upwards [hLeq, hpair, hstate_ae] with ω hω hpairω hstateω
    intro lam sig
    obtain ⟨v, hv⟩ := hstateω lam sig
    rw [← hpairω.2] at hv
    -- The retraction recovers this state from the ambient rational coordinates.
    have heq : L ω lam sig = fun q : ℚ => v.1.1 q := by
      funext q
      exact (hω lam sig q).trans (hv q).symm
    change IsAttractorClass (B ω) lam sig (R (L ω lam sig))
    rw [heq, hRid]
    exact isAttractorClass_of_is_attractor_state hv

end KPZErgodicity.RealizationTransfer.Proofs

end
