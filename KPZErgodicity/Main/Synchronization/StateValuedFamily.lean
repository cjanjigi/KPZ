module

public import KPZErgodicity.Main.Synchronization.PastGreenCoordinates
public import KPZErgodicity.Main.Synchronization.SignedGrowthInitialData
public import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamilySigma

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter AppendixCExtension
open scoped Topology ENNReal

/-- The time-zero profiles in `f-la6` (1490) form the family in `thm:1f1s`
(1640–1643). Its proof (5754–5755) cites `main:Bus(Bproc.indep)` for past-noise
measurability; KE22 repairs this to raw past-Green measurability. The S1 readout
`exists_pastGreen_coordinates` supplies rational coordinates, and a measurable
retraction recovers the normalized state supplied by S2's
`signed_growth_initial_data` on their common event. The coordinate-generated
family sigma-field then gives one measurable family before the time set is chosen. -/
theorem exists_stateValuedFamily
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∀ (M : SHEModel HermiteSobolev.HDual)
      (_hP : M.probability = HermiteSobolev.completedMeasure P.1)
      (_hrecall : ∀ (h : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
        M.noise (ι.1 h) ω = HermiteSobolev.evaluation h ω)
      (B : HermiteSobolev.HDual → SignedCocycle)
      (_hB : is_original_noise_busemann P.1 M.noise M.green B),
    ∃ A : HermiteSobolev.HDual → AttractorFamily,
      @Measurable _ _ (pastGreenSigma M.green) attractorFamilySigma A ∧
      (∀ lam sig, Measurable (fun ω => A ω lam sig)) ∧
      (∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig)) := by
  intro M hP hrecall B hB
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  obtain ⟨L, hL, hLeq⟩ := exists_pastGreen_coordinates ι P M hP B hB
  -- Use the constant unit profile to extend the inverse off the coordinate range.
  have hunit : (fun _ : ℝ => (1 : ℝ)) ∈ GreensCDRP.cicm := by
    refine ⟨continuous_const, fun _ => zero_lt_one, fun a ha => ?_⟩
    simp only [mul_one, ← neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  let unitState : State := ⟨⟨_, hunit⟩, rfl⟩
  obtain ⟨R, hR, hRstate⟩ := exists_measurable_stateRationalRetraction unitState
  let A : HermiteSobolev.HDual → AttractorFamily := fun ω lam sig => R (L ω lam sig)
  have hpast (lam sig) : @Measurable _ _ (pastGreenSigma M.green) _ (fun ω => A ω lam sig) :=
    by
      let : MeasurableSpace HermiteSobolev.HDual := pastGreenSigma M.green
      exact hR.comp (Measurable.of_eval (hL lam sig))
  -- Duplicates the private `measurable_stateContinuousProfile` in the Core provider.
  have hprofile : Measurable stateContinuousProfile := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (continuous_profile_value_provider.comp
      (continuous_subtype_val.prodMk continuous_const)).measurable
  -- Every past Green evaluation is measurable in the completed sample space.
  have hle : pastGreenSigma M.green ≤ HermiteSobolev.completedSigma P.1 := by
    apply iSup_le
    intro q
    apply Measurable.comap_le
    exact ((ContinuousMap.measurable_eval (⟨(q.1.1.1,q.1.1.2,q.1.2.1,q.1.2.2), q.2.1.le⟩, (1 : ℝ))).comp M.rnField.1).const_mul _
  refine ⟨A, ?_, fun lam sig => (hpast lam sig).mono hle le_rfl, ?_⟩
  · apply Measurable.of_comap_le
    rw [attractorFamilySigma, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro lam
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro sig
    rw [MeasurableSpace.comap_comp]
    exact (hprofile.comp (hpast lam sig)).comap_le
  -- S2 provides a state whose rational coordinates agree with S1.
  · filter_upwards [hLeq, signed_growth_initial_data ι P M hP hrecall B hB] with ω hω hg
    intro lam sig
    obtain ⟨F, hF, hFeq, hpos, hcont, hzero, u, hu, hgrowth⟩ := hg lam sig
    have heq : L ω lam sig = fun q : ℚ => u.1.1 q := by
      funext q
      exact (hω lam sig q).trans (hu q).symm
    change is_attractor_state (B ω) lam sig (R (L ω lam sig))
    rw [heq, hRstate]
    exact hu

end KPZErgodicity

end
