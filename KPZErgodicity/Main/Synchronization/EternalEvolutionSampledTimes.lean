module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.Synchronization.AttractorFamily
public import KPZErgodicity.Frozen.Main.Synchronization.IsAttractorState
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
import KPZErgodicity.Main.Provider.Busemann.OriginalBusemannProperties
import KPZErgodicity.Main.Provider.SHECocycle.SheCocycleRegular
import KPZErgodicity.Main.Synchronization.CanonicalBusemannInputs
import KPZErgodicity.Main.Synchronization.ShiftedBusemannCoordinates

@[expose] public section

namespace KPZErgodicity

open MeasureTheory AppendixCExtension HermiteSobolev
open scoped ENNReal NNReal

/-- The Busemann attractor family evolves under the SHE cocycle on a common
full-probability event for each countable set of sampled times
(`thm:1f1s.phi-inv`, 5766–5772). The family identification comes from
`exists_stateValuedFamily`. -/
theorem eternal_evolution_sampled_times
    (ι : Inclusion) (P : CanonicalMeasure ι) :
    letI : MeasurableSpace HDual := completedSigma P.1
    ∀ (M : SHEModel HDual),
      M.probability = completedMeasure P.1 →
      (∀ (h : H) (ω : HDual), M.noise (ι.1 h) ω = evaluation h ω) →
    ∀ (B : HDual → SignedCocycle),
      is_original_noise_busemann P.1 M.noise M.green B →
    ∀ (N : AppendixE.WhiteNoiseBase M.probability) (D : SHECocycle N),
      is_she_cocycle M N D →
    ∀ (A : HDual → AttractorFamily),
      (∀ᵐ ω ∂M.probability, ∀ lam sig, is_attractor_state (B ω) lam sig (A ω lam sig)) →
    ∀ (T : Set ℝ≥0), T.Countable →
      ∀ᵐ ω ∂M.probability, ∀ lam sig, ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        sheCocyclePhi D (t - s) (M.noiseShift (s : ℝ) ω)
          (A (M.noiseShift (s : ℝ) ω) lam sig) =
            A (M.noiseShift (t : ℝ) ω) lam sig := by
  intro M hP hrecall B hB N D hD A hA T hT
  let : MeasurableSpace HDual := completedSigma P.1
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- Identify the canonical recovery law with the supplied fields.
  obtain ⟨W₀, Z₀, B₀, hW₀, hrecall₀, hZ₀, hB₀, _, hfields⟩ :=
    exists_canonical_busemann_inputs ι P M hP hrecall B hB
  obtain ⟨F, hFm, hFone, hF⟩ :=
    (original_busemann_properties_provider ι P W₀ hW₀ hrecall₀ Z₀ hZ₀ B₀ hB₀).2.2.2
  have hFae : ∀ᵐ ω ∂M.probability, ω ∈ F :=
    (mem_ae_iff_prob_eq_one hFm).mpr (hP.symm ▸ hFone)
  -- At each sampled shift, the physical formula and the representative hold
  -- by measure preservation. Intersect with both fixed-shift covariance events.
  have hphysical := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    (M.shiftPreserving (r : ℝ)).quasiMeasurePreserving.ae hD.2.2.2.2)
  have hstate := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    (M.shiftPreserving (r : ℝ)).quasiMeasurePreserving.ae hA)
  have hgreen := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    green_shift_covariance_provider M (r : ℝ))
  have hcoord := (ae_ball_iff hT).mpr (fun (r : ℝ≥0) _ =>
    shifted_busemann_coordinates ι P M hP hrecall B hB (r : ℝ))
  filter_upwards [hfields, hFae, hphysical, hstate, hgreen, hcoord]
    with ω hωfields hωF hωphysical hωstate hωgreen hωcoord
  obtain ⟨hz, hb⟩ := hωfields
  have hprops := hF ω hωF
  rw [hz, hb] at hprops
  obtain ⟨_, _, hadd, _, hrecover⟩ := hprops
  intro lam sig s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · -- The coincident-time case is the identity at zero duration.
    rw [tsub_self, (she_cocycle_regular_provider D).1]
  -- The shifted representative is the Busemann profile anchored at its sampled time.
  let b := B ω lam sig
  have hprofile (r : ℝ≥0) (hr : r ∈ T) (x : ℝ) :
      (A (M.noiseShift (r : ℝ) ω) lam sig).1.1 x =
        Real.exp (b (((r : ℝ), 0), ((r : ℝ), x))) :=
    (hωstate r hr lam sig x).trans (congrArg Real.exp (hωcoord r hr lam sig x))
  let f := A (M.noiseShift (s : ℝ) ω) lam sig
  have hf : f.1.1 = fun y => Real.exp (b (((s : ℝ), 0), ((s : ℝ), y))) :=
    funext (hprofile s hs)
  have hduration : 0 < t - s := tsub_pos_of_lt hlt
  have hstR : (s : ℝ) < (t : ℝ) := by exact_mod_cast hlt
  have haddtime : ((t - s : ℝ≥0) : ℝ) + (s : ℝ) = (t : ℝ) := by
    rw [NNReal.coe_sub hst, sub_add_cancel]
  obtain ⟨d, hd, hnum⟩ := hωphysical s hs (t - s) hduration f
  -- Green covariance transports both the numerator and the denominator.
  have hvalue (x v : ℝ)
      (hv : GreensCDRP.she_solution_value (M.green (M.noiseShift (s : ℝ) ω))
        1 0 (t - s : ℝ≥0) x hduration f.1.1 v) :
      v = Real.exp (b (((s : ℝ), 0), ((t : ℝ), x))) := by
    have hkernel (y : ℝ) :
        GreensCDRP.greenFunction (M.green (M.noiseShift (s : ℝ) ω))
          1 0 y (t - s : ℝ≥0) x hduration =
        GreensCDRP.greenFunction (M.green ω) 1 (s : ℝ) y (t : ℝ) x hstR := by
      simpa only [zero_add, haddtime] using hωgreen s hs 0 y (t - s : ℝ≥0) x hduration
    -- The physical real integral becomes the recovery integral after the
    -- Green shift and the identification of the initial profile.
    have hphysicalValue := hv.2.2.2.2.2.2
    have hintegral :
        (∫ y, GreensCDRP.greenFunction (M.green (M.noiseShift (s : ℝ) ω))
          1 0 y (t - s : ℝ≥0) x hduration * f.1.1 y) =
        ∫ y, signedRecoveryIntegrand (M.green ω) b s 0 s t x hstR y := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hkernel y, hf]
      rfl
    exact hphysicalValue.trans (hintegral.trans (hrecover s t s 0 x lam sig hstR).2.2.symm)
  have hden := hvalue 0 d hd
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨n, hn, hratio⟩ := hnum x
  -- Additivity at the terminal spatial origin cancels its positive exponential.
  have hcancel :
      b (((s : ℝ), 0), ((t : ℝ), 0)) + b (((t : ℝ), 0), ((t : ℝ), x)) =
        b (((s : ℝ), 0), ((t : ℝ), x)) :=
    hadd lam sig s 0 t 0 t x
  calc
    _ = n / d := hratio
    _ = Real.exp (b (((t : ℝ), 0), ((t : ℝ), x))) := by
      rw [hvalue x n hn, hden, ← hcancel, Real.exp_add,
        mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
    _ = _ := (hprofile t ht x).symm

end KPZErgodicity

end
