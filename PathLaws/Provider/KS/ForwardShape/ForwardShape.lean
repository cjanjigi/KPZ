module

public import PathLaws.Frozen.KS.ForwardShape.ForwardSourceInterval
import KPZErgodicity.Main.Provider.GreenShape.GreenShape
import PathLaws.Provider.KS.ForwardShape.ForwardShapeAux

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

private theorem forwardSourceInterval_eq_velocitySourceInterval (I : VelocityInterval)
    (t : ℝ) (ht : 0 < t) :
    forwardSourceInterval I ⟨t, ht⟩ =
      velocitySourceInterval I ⟨-t, neg_lt_zero.mpr ht⟩ := by
  -- Divide by the positive real time in the extended-real endpoint inequalities.
  ext x
  change (I.1.1 * (t : EReal) < (x : EReal) ∧ (x : EReal) < I.1.2 * (t : EReal)) ↔
    (I.1.1 < ((x / |-t| : ℝ) : EReal) ∧ ((x / |-t| : ℝ) : EReal) < I.1.2)
  rw [abs_neg, abs_of_pos ht, EReal.coe_div]
  have ht' : 0 < (t : EReal) := EReal.coe_pos.mpr ht
  rw [EReal.lt_div_iff ht' (EReal.coe_ne_top _), EReal.div_lt_iff ht' (EReal.coe_ne_top _)]

/-- Dunlap–Sørensen, Lemma 2.6 (`lem:shapefn`, KS-E12), on a single event
for all tilts, extended intervals and compact windows. The pathwise input is
`green_shape_provider` (JRS `thm:Z-cont`). The compact, exterior Gaussian and
interior estimates are supplied by `velocityInterval_scaled_laplace_bounds`. -/
theorem forward_shape_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (C : ℝ), 0 ≤ C →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
        ∀ (ht : 0 < t), ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ htr : 0 < t + r,
            IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
              (forwardSourceInterval I ⟨t, ht⟩) ∧
            0 < (∫ x in forwardSourceInterval I ⟨t, ht⟩,
              tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) ∧
            |t⁻¹ * Real.log (∫ x in forwardSourceInterval I ⟨t, ht⟩,
              tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) -
              velocityIntervalRate θ I| < ε := by
  -- Take the Green box event before choosing the slope, interval or window.
  filter_upwards [green_shape_provider P W hW Z hZ] with ω hω
  obtain ⟨hz, hshape⟩ := hω
  let z : PositiveGreenFunction := ⟨Z ω, hz⟩
  intro θ I C hC ε hε
  obtain ⟨η, l, u, L, hη, _, _, _, hlap⟩ :=
    velocityInterval_scaled_laplace_bounds θ I (ε / 2) (by positivity)
  obtain ⟨A, _, henv⟩ :=
    forward_tiltedVelocityIntegrand_log_uniform z (hshape 1 one_pos) θ C η hC hη
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop L] with t htA htL
  intro ht r hr y hy htr
  let g := tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr
  let f : ℝ → ℝ := fun v => g (t * v)
  -- Express the kernel in velocity coordinates and exponentiate its log bounds.
  have hf : Measurable f :=
    ((continuous_tiltedVelocityIntegrand z θ 0 (t + r) y htr).comp
      (continuous_const.mul continuous_id)).measurable
  have hpos (v : ℝ) : 0 < f v := tiltedVelocityIntegrand_pos z θ 0 (t + r) y (t * v) htr
  have hnn : ∀ v ∈ velocityInterval I, 0 ≤ f v := fun v _ => (hpos v).le
  have hbounds (v : ℝ) :
      Real.exp (t * (integralQuadraticRate θ v - η * (1 + v ^ 2))) ≤ f v ∧
        f v ≤ Real.exp (t * (integralQuadraticRate θ v + η * (1 + v ^ 2))) := by
    have hlog := abs_le.mp (henv t r y v htA (abs_le.mpr hr) (abs_le.mpr hy) htr)
    change -(η * t * (1 + v ^ 2)) ≤ Real.log (f v) - t * integralQuadraticRate θ v ∧
      Real.log (f v) - t * integralQuadraticRate θ v ≤ η * t * (1 + v ^ 2) at hlog
    rw [← Real.exp_log (hpos v)]
    exact ⟨Real.exp_le_exp.mpr (by linarith only [hlog.1]),
      Real.exp_le_exp.mpr (by linarith only [hlog.2])⟩
  -- Combine the compact and exterior upper estimates and retain the interior interval below.
  obtain ⟨hupper, hlower⟩ := hlap t htL
  have hup := fun v (_ : v ∈ velocityInterval I) => (hbounds v).2
  obtain ⟨hfi, _, hmass_hi⟩ := hupper f hf hnn hup
  have hmass_lo := (hlower f (fun v (_ : v ∈ Set.Icc l u) => (hbounds v).1)).2.2 hf hnn hup
  -- Return to the forward source interval with the positive Jacobian t.
  have hchange := velocitySourceInterval_change_of_variables I ⟨-t, neg_lt_zero.mpr ht⟩ g
  simp only [abs_neg, abs_of_pos ht] at hchange
  rw [← forwardSourceInterval_eq_velocitySourceInterval I t ht] at hchange
  have hgi := hchange.1.mpr hfi
  have hmass := hchange.2 hfi
  have hlo : Real.exp (t * (velocityIntervalRate θ I - ε / 2)) ≤
      ∫ x in forwardSourceInterval I ⟨t, ht⟩, g x := hmass.symm ▸ hmass_lo.2
  have hhi : (∫ x in forwardSourceInterval I ⟨t, ht⟩, g x) ≤
      Real.exp (t * (velocityIntervalRate θ I + ε / 2)) := hmass.symm ▸ hmass_hi
  have hmass_pos := (Real.exp_pos _).trans_le hlo
  refine ⟨hgi, hmass_pos, ?_⟩
  -- Take the logarithm of the positive mass and normalize by the scaling time.
  have hlog_lo := Real.log_le_log (Real.exp_pos _) hlo
  have hlog_hi := Real.log_le_log hmass_pos hhi
  rw [Real.log_exp] at hlog_lo hlog_hi
  change |t⁻¹ * Real.log (∫ x in forwardSourceInterval I ⟨t, ht⟩, g x) -
    velocityIntervalRate θ I| < ε
  rw [inv_mul_eq_div]
  have hscaled_lo := (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hlog_lo)
  have hscaled_hi := (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hlog_hi)
  exact abs_lt.mpr ⟨by linarith only [hscaled_lo, hε], by linarith only [hscaled_hi, hε]⟩

end PathLaws.KS

end
