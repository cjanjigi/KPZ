module

public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalRate
import KPZErgodicity.Main.Provider.GreenShape.GreenShape
import PathLaws.Provider.KS.ForwardShape.ForwardInteriorIntervalLowerAux

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

/-- The compact interior lower bound in Dunlap–Sørensen, Lemma 2.6
(`lem:shapefn`, KS-E12). The forward Green error is controlled on the
event from `green_shape_provider`, and `exists_compact_velocityInterval_rate`
supplies the interval on which to integrate the pointwise lower bound. -/
theorem forward_interior_interval_lower_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (C : ℝ), 0 ≤ C →
      ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ velocityInterval I ∧
        ∀ᶠ t : ℝ in atTop, 0 < t ∧
          ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C, ∀ htr : 0 < t + r,
            IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
              (Set.Icc (t * a) (t * b)) ∧
            Real.exp (t * (velocityIntervalRate θ I - ε)) ≤
              ∫ x in Set.Icc (t * a) (t * b),
                tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x := by
  -- Work on the common event for positivity and the expanding-box shape.
  filter_upwards [green_shape_provider P W hW Z hZ] with ω hω
  obtain ⟨hz, hshape⟩ := hω
  let z : PositiveGreenFunction := ⟨Z ω, hz⟩
  intro θ I C hC ε hε
  -- Choose the compact interval near the supremum before fixing the Green tolerance.
  obtain ⟨a, b, hab, hsub, hrate⟩ :=
    exists_compact_velocityInterval_rate θ I (ε / 4) (by positivity)
  let R : ℝ := max |a| |b|
  have hR : 0 ≤ R := (abs_nonneg a).trans (le_max_left _ _)
  have hwindow (v : ℝ) (hv : v ∈ Set.Icc a b) : |v| ≤ |R| := by
    rw [abs_of_nonneg hR]
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hv.1)
    · exact hv.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
  obtain ⟨η, hη, _, hsmall⟩ := exists_small_velocity_perturbation R (ε / 4) (by positivity)
  obtain ⟨A, hA, hlog⟩ := forward_tilted_log_uniform z (hshape 1 one_pos) θ C η hC hη
  refine ⟨a, b, hab, hsub, ?_⟩
  -- Use one time cutoff for the Green estimate and the logarithm of the interval length.
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * |Real.log (b - a)| / ε)] with t htA ht1 htLength
  have ht : 0 < t := hA.trans_le htA
  refine ⟨ht, ?_⟩
  intro r hr y hy htr
  let f := tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr
  let c := Real.exp (t * (velocityIntervalRate θ I - ε / 2))
  have hlow (x : ℝ) (hx : x ∈ Set.Icc (t * a) (t * b)) : c ≤ f x := by
    -- At the velocity x/t the compact rate bound controls the source integrand.
    let v := x / t
    have hv : v ∈ Set.Icc a b := by
      exact ⟨(le_div_iff₀ ht).mpr (by rw [mul_comm a t]; exact hx.1),
        (div_le_iff₀ ht).mpr (by rw [mul_comm b t]; exact hx.2)⟩
    have hxv : t * v = x := by
      dsimp only [v]
      rw [mul_comm, div_mul_cancel₀ _ ht.ne']
    have hquad := hrate v hv
    have herror := hsmall v (hwindow v hv)
    have hrate' : velocityIntervalRate θ I - ε / 2 ≤
        integralQuadraticRate θ v - η * (1 + v ^ 2) := by
      linarith only [hquad, herror]
    have hscaled := mul_le_mul_of_nonneg_left hrate' ht.le
    have henv := (abs_le.mp (hlog t r y v htA (abs_le.mpr hr) (abs_le.mpr hy) htr)).1
    rw [hxv] at henv
    have hlogf : t * (velocityIntervalRate θ I - ε / 2) ≤ Real.log (f x) := by
      change t * (velocityIntervalRate θ I - ε / 2) ≤
        Real.log (tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr x)
      linarith only [hscaled, henv]
    calc
      c ≤ Real.exp (Real.log (f x)) := Real.exp_le_exp.mpr hlogf
      _ = f x := Real.exp_log (tiltedVelocityIntegrand_pos z θ 0 (t + r) y x htr)
  -- Continuity gives integrability on the compact source interval.
  have hf : IntegrableOn f (Set.Icc (t * a) (t * b)) :=
    (continuous_tiltedVelocityIntegrand z θ 0 (t + r) y htr).integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ => c) (Set.Icc (t * a) (t * b)) :=
    continuous_const.integrableOn_Icc
  have hmass := setIntegral_mono_on hc hf measurableSet_Icc hlow
  -- Integrating the constant gives the interval length with scaling factor t.
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hlength : t * b - t * a = t * (b - a) := by ring
  rw [setIntegral_const, measureReal_def, Real.volume_Icc, hlength,
    ENNReal.toReal_ofReal (mul_nonneg ht.le hlen.le), smul_eq_mul] at hmass
  -- The remaining half of the error absorbs the logarithm of the length.
  have hlengthLog : -t * (ε / 2) ≤ Real.log (b - a) := by
    have hle := (div_le_iff₀ hε).mp htLength
    linarith only [hle, neg_abs_le (Real.log (b - a))]
  refine ⟨hf, ?_⟩
  calc
    _ ≤ Real.exp (t * (velocityIntervalRate θ I - ε / 2) + Real.log (b - a)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hlengthLog]
    _ = (b - a) * c := by
      rw [Real.exp_add, Real.exp_log hlen]
      exact mul_comm _ _
    _ ≤ (t * (b - a)) * c :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hlen.le ht1) (Real.exp_pos _).le
    _ ≤ _ := hmass

end PathLaws.KS

end
