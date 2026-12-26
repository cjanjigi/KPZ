module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
import HermiteSobolev.Space.DualBorel
import HermiteSobolev.Symmetry.DualActions.ExistsUniqueDualAutomorphisms
import HermiteSobolev.Symmetry.L2Actions
import HermiteSobolev.Symmetry.NoiseCovariance
import HermiteSobolev.Symmetry.TestActions
import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftCovariance
import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs

@[expose] public section

namespace KPZErgodicity

open MeasureTheory HermiteSobolev

/-- For each fixed time shift, the shifted time-zero Busemann coordinates agree
with the coordinates at the shifted time, simultaneously for all slopes, signs,
and spatial endpoints. This is the time translation of `thm:bcov.i` used in
`thm:1f1s`, transferred to the supplied model by
`exists_canonical_busemann_inputs` and `busemann_shift_covariance_provider`. -/
theorem shifted_busemann_coordinates
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∀ (M : AppendixCExtension.SHEModel HDual),
      M.probability = completedMeasure P.1 →
      (∀ (h : H) (ω : HDual), M.noise (ι.1 h) ω = evaluation h ω) →
    ∀ (B : HDual → SignedCocycle),
      is_original_noise_busemann P.1 M.noise M.green B →
    ∀ r : ℝ, ∀ᵐ ω ∂M.probability, ∀ (lam : ℝ) (sig : BusemannSign) (x : ℝ),
      B (M.noiseShift r ω) lam sig ((0, 0), (0, x)) =
        B ω lam sig ((r, 0), (r, x)) := by
  intro M hP hrecall B hB
  let : MeasurableSpace HDual := completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- Use the raw representatives from C1 and choose the canonical actions.
  obtain ⟨W₀, Z₀, B₀, hW₀, hrecall₀, hZ₀, hB₀, hnoise, hfields⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  obtain ⟨u, hu, _⟩ := exists_unique_l2_actions_provider
  let U : L2Actions := ⟨u, hu⟩
  obtain ⟨a, ha, _⟩ := exists_unique_test_actions_provider ι U
  let R : TestActions ι U := ⟨a, ha⟩
  obtain ⟨G, hG, _⟩ := exists_unique_dual_automorphisms_provider ι U R
  intro r
  let q : Symmetry := .shift r 0
  -- Both noise laws translate a fixed test by the same inverse time shift.
  have htest (h : H) : ∀ᵐ ω ∂M.probability,
      evaluation h (M.noiseShift r ω) = evaluation h (G q ω) := by
    let f : L2 := ι.1 h
    let g : L2 := U.1 (inverseSymmetry q) f
    have hplane : planeAction (inverseSymmetry q) f = GreensCDRP.shiftFun (-r) 0 f := by
      funext ⟨t, x⟩
      simp only [q, inverseSymmetry, neg_zero, planeAction, GreensCDRP.shiftFun]
    have hg : (g : Plane → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-r) 0 f :=
      hplane ▸ U.2 (inverseSymmetry q) f
    have hmodel := M.noise_covariance r f g hg
    have hdual : ∀ᵐ ω ∂M.probability, W₀ f (G q ω) = W₀ g ω := by
      rw [hP]
      exact white_noise_symmetry_completion ι U R P W₀ hW₀ hrecall₀ G hG q f
    -- The model shift preserves the fixed-test equality of the representatives.
    have hpull := (M.shiftPreserving r).quasiMeasurePreserving.ae_eq_comp (hnoise f)
    filter_upwards [hpull, hmodel, hnoise g, hdual] with ω hp hm hn hd
    calc
      evaluation h (M.noiseShift r ω) = W₀ f (M.noiseShift r ω) := (hrecall₀ h _).symm
      _ = M.noise f (M.noiseShift r ω) := hp
      _ = M.noise g ω := hm
      _ = W₀ g ω := hn.symm
      _ = W₀ f (G q ω) := hd.symm
      _ = evaluation h (G q ω) := hrecall₀ h _
  -- Intersect on countably many tests and extend equality by continuity.
  let : TopologicalSpace.SeparableSpace H := separableSpace_H_provider
  let d := TopologicalSpace.denseSeq H
  have hdense : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  have htests : ∀ᵐ ω ∂M.probability, ∀ n : ℕ,
      evaluation (d n) (M.noiseShift r ω) = evaluation (d n) (G q ω) :=
    ae_all_iff.mpr (fun n => htest (d n))
  have haction : ∀ᵐ ω ∂M.probability, M.noiseShift r ω = G q ω := by
    filter_upwards [htests] with ω hω
    have he := hdense.equalizer (M.noiseShift r ω).continuous (G q ω).continuous (funext hω)
    exact ContinuousLinearMap.ext (congrFun he)
  -- The canonical shift preserves the full event where the signed fields agree.
  have hpres : MeasurePreserving (G q) M.probability M.probability := by
    rw [hP]
    exact generated_dual_group_measurePreserving_completion ι U R P G hG _
      (Subgroup.subset_closure ⟨q, rfl⟩)
  have hB_eq : B₀ =ᵐ[M.probability] B := hfields.mono fun _ hω => hω.2
  have hB_shift : ∀ᵐ ω ∂M.probability, B₀ (G q ω) = B (G q ω) :=
    hpres.quasiMeasurePreserving.ae_eq_comp hB_eq
  -- Apply the covariance at time r with translation -r and zero spatial shift.
  obtain ⟨E, hE, hEone, hcov⟩ :=
    busemann_shift_covariance_provider ι U R P W₀ hW₀ hrecall₀ Z₀ hZ₀ B₀ hB₀ (-r) 0
  have hEae : ∀ᵐ ω ∂M.probability, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr (hP.symm ▸ hEone))
  have hG_apply (ω : HDual) : G q ω = dualSymmetry R q ω :=
    congrArg (fun T : HDual →L[ℝ] HDual => T ω) (hG q)
  filter_upwards [haction, hB_eq, hB_shift, hEae] with ω hshift hb hbshift hω
  intro lam sig x
  have hcoord : B₀ (G q ω) lam sig ((0, 0), (0, x)) =
      B₀ ω lam sig ((r, 0), (r, x)) := by
    rw [hG_apply]
    simpa only [q, signedCocycleShift, ContinuousMap.coe_mk, neg_neg, neg_zero,
      add_neg_cancel, add_zero] using hcov r 0 r x lam sig ω hω
  rw [hshift, ← hbshift, ← hb]
  exact hcoord

end KPZErgodicity

end
