module

public import PathLaws.Frozen.KS.ForwardShape.ForwardCompactRegion
public import PathLaws.Frozen.KS.ForwardShape.ForwardBoxErrorScaled
import KPZErgodicity.Frozen.Main.GreenShape.GreenShape
import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity

private theorem forwardBoxRadius_le_of_abs_velocity_le (C A t v : ℝ)
    (hC : 0 ≤ C) (hCt : C < t) (ht : 1 ≤ t) (hCt₂ : 2 * C ≤ t)
    (hv : |v| ≤ A) :
    (forwardBoxRadius ⟨C, hC⟩ ⟨t, hCt⟩ (t * v) : ℝ) ≤ (A + 4) * t := by
  -- The compact velocity window bounds the spatial contribution to the box radius.
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hx : |t * v| ≤ t * A := by
    rw [abs_mul, abs_of_nonneg ht₀]
    exact mul_le_mul_of_nonneg_left hv ht₀
  have harg : 0 ≤ t + 2 * C + |t * v| + 1 := by positivity
  have hceil := Nat.ceil_lt_add_one harg
  change (↑(⌈t + 2 * C + |t * v| + 1⌉₊) : ℝ) ≤ (A + 4) * t
  linarith only [hceil, hx, ht, hCt₂]

private theorem forward_greenShapeLogError_eq (z : PositiveGreenFunction)
    (t r y x : ℝ) (htr : 0 < t + r) :
    greenShapeLogError z ⟨(0, x, t + r, y), htr.le⟩ =
      Real.log (physicalGreen z.1 (t + r) y 0 x htr) +
        (t + r) / 24 - Real.log (heat (t + r) (y - x)) := by
  -- Identify the physical box error with the normalized error in the log formula.
  have hheat := HeatKernel.heat_pos htr (y - x)
  have hz : 0 < normalizedGreen z.1 1 0 x (t + r) y htr.le :=
    z.2 ⟨(0, x, t + r, y), htr.le⟩
  rw [physicalGreen, greenFunction, sub_zero, Real.log_mul hheat.ne' hz.ne']
  simp only [greenShapeLogError, sub_zero]
  ring

private theorem forwardCompactRegion_eq_image (I : VelocityInterval) (t A : ℝ)
    (ht : 0 < t) (hA : 0 ≤ A) :
    (fun v : ℝ => t * v) '' (velocityInterval I ∩ Set.Icc (-A) A) =
      forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩ := by
  -- Dividing by positive t preserves both velocity restrictions, also at infinite endpoints.
  have hcoe : 0 < (t : EReal) := EReal.coe_pos.mpr ht
  have hmem (x : ℝ) :
      x ∈ forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩ ↔
        x / t ∈ velocityInterval I ∩ Set.Icc (-A) A := by
    change (I.1.1 * (t : EReal) < (x : EReal) ∧ (x : EReal) < I.1.2 * (t : EReal)) ∧
        (-(A * t) ≤ x ∧ x ≤ A * t) ↔
      (I.1.1 < ((x / t : ℝ) : EReal) ∧ ((x / t : ℝ) : EReal) < I.1.2) ∧
        (-A ≤ x / t ∧ x / t ≤ A)
    rw [EReal.coe_div, EReal.lt_div_iff hcoe (EReal.coe_ne_top _),
      EReal.div_lt_iff hcoe (EReal.coe_ne_top _), le_div_iff₀ ht, div_le_iff₀ ht, neg_mul]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hmem, mul_div_cancel_left₀ _ ht.ne']
    exact hv
  · intro hx
    exact ⟨x / t, (hmem x).mp hx, mul_div_cancel₀ x ht.ne'⟩

private theorem forward_compact_integral_le (I : VelocityInterval) (t A c : ℝ)
    (ht : 0 < t) (hA : 0 ≤ A) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : Continuous f)
    (hupper : ∀ v ∈ velocityInterval I ∩ Set.Icc (-A) A, f (t * v) ≤ c) :
    IntegrableOn f (forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩) ∧
      (∫ x in forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩, f x) ≤ (2 * A * t) * c := by
  -- Continuity gives integrability on the compact window and on its restriction.
  refine ⟨hf.integrableOn_Icc.mono_set Set.inter_subset_right, ?_⟩
  let S := velocityInterval I ∩ Set.Icc (-A) A
  have hS : MeasurableSet S := (measurableSet_velocityInterval I).inter measurableSet_Icc
  have hscaled : Continuous (fun v => f (t * v)) :=
    hf.comp (continuous_const.mul continuous_id)
  have hfi : IntegrableOn (fun v => f (t * v)) S :=
    hscaled.integrableOn_Icc.mono_set Set.inter_subset_right
  -- Apply the one-dimensional change of variables with constant Jacobian t.
  have hd : ∀ v ∈ S, HasDerivWithinAt (fun v : ℝ => t * v) t S v := by
    intro v _
    simpa using ((hasDerivAt_id v).const_mul t).hasDerivWithinAt
  have hinj : Set.InjOn (fun v : ℝ => t * v) S :=
    fun _ _ _ _ h => mul_left_cancel₀ ht.ne' h
  have hchange := integral_image_eq_integral_abs_deriv_smul hS hd hinj f
  rw [show (fun v : ℝ => t * v) '' S = forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩
    from forwardCompactRegion_eq_image I t A ht hA] at hchange
  simp only [abs_of_pos ht, smul_eq_mul, integral_const_mul] at hchange
  -- Integrate the constant envelope over a set of length at most 2A.
  have hlength : volume.real S ≤ 2 * A := calc
    volume.real S ≤ volume.real (Set.Icc (-A) A) :=
      measureReal_mono Set.inter_subset_right isCompact_Icc.measure_lt_top.ne
    _ = 2 * A := by rw [Real.volume_real_Icc_of_le (by linarith only [hA])]; ring
  have hci : IntegrableOn (fun _ : ℝ => c) S :=
    continuous_const.integrableOn_Icc.mono_set Set.inter_subset_right
  have hint := setIntegral_mono_on hfi hci hS hupper
  rw [setIntegral_const, smul_eq_mul] at hint
  calc
    _ = t * ∫ v in S, f (t * v) := hchange
    _ ≤ t * ((2 * A) * c) :=
      mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_right hlength hc)) ht.le
    _ = (2 * A * t) * c := by ring

/-- The compact-window upper bound in Dunlap–Sørensen, Lemma 2.6 (`lem:shapefn`,
with KS-E12). Combine the sealed `forward_box_error_scaled` estimate with
`gaussian_log_prefactor_uniform` and `gaussian_scaled_quadratic_bound`. The interval
rate bounds the exponent, and the velocity substitution supplies the length factor. -/
theorem forward_compact_velocity_upper_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ : ℝ) (I : VelocityInterval) (C : ℝ), 0 ≤ C →
      ∀ (A : ℝ) (hA : 0 ≤ A), ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
        ∀ (ht : 0 < t), ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ htr : 0 < t + r,
            IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
              (forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩) ∧
            (∫ x in forwardCompactRegion I ⟨t, ht⟩ ⟨A, hA⟩,
              tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) ≤
              Real.exp (t * (velocityIntervalRate θ I + ε)) := by
  -- Work on the common event for the forward box bound and kernel positivity.
  filter_upwards [forward_box_error_scaled P W hW Z hZ,
    green_shape P W hW Z hZ] with ω hbox hω
  obtain ⟨hz, _⟩ := hω
  let z : PositiveGreenFunction := ⟨Z ω, hz⟩
  intro θ I C hC A hA ε hε
  let η := ε / (8 * (A + 4))
  let K := (3 * C + C ^ 2) * (1 + A ^ 2) + C
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L, _, hpref⟩ := gaussian_log_prefactor_uniform (ε / 8) (by positivity)
  filter_upwards [hbox C hC η hη, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * C), eventually_ge_atTop L,
    eventually_ge_atTop (8 * K / ε), eventually_ge_atTop (16 * A / ε ^ 2)]
    with t hbox_t ht₁ htC htL htK htA
  obtain ⟨hCt, hbox_t⟩ := hbox_t
  intro ht r hr y hy htr
  let f := tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr
  let c := Real.exp (t * (velocityIntervalRate θ I + ε / 2))
  -- The box, prefactor and bounded-coordinate errors fit in half the rate slack.
  have hupper (v : ℝ) (hv : v ∈ velocityInterval I ∩ Set.Icc (-A) A) :
      f (t * v) ≤ c := by
    have hvA := abs_le.mpr hv.2
    have hrad := forwardBoxRadius_le_of_abs_velocity_le C A t v hC hCt ht₁ htC hvA
    have herror := (hbox_t r hr y hy (t * v) htr hCt).2
    rw [← forward_greenShapeLogError_eq z t r y (t * v) htr] at herror
    have hg := (div_le_div_iff_of_pos_right ht).mp herror
    have hηeq : η * (A + 4) = ε / 8 := by
      have hd : A + 4 ≠ 0 := by positivity
      dsimp [η]
      field_simp
    have hgreen : greenShapeLogError z ⟨(0, t * v, t + r, y), htr.le⟩ ≤
        ε / 8 * t := by
      calc
        _ ≤ |greenShapeLogError z ⟨(0, t * v, t + r, y), htr.le⟩| :=
          le_abs_self _
        _ ≤ η * (forwardBoxRadius ⟨C, hC⟩ ⟨t, hCt⟩ (t * v) : ℝ) := hg
        _ ≤ η * ((A + 4) * t) := mul_le_mul_of_nonneg_left hrad hη.le
        _ = ε / 8 * t := by rw [← mul_assoc, hηeq]
    have hp := (abs_le.mp (hpref t (t + r) htL
      (by linarith only [hr.1, htC]) (by linarith only [hr.2, htC, hC]))).1
    have hquad := (abs_le.mp (gaussian_scaled_quadratic_bound C t r y v
      hC ht₁ htC (abs_le.mpr hr) (abs_le.mpr hy))).1
    have hv₂ : v ^ 2 ≤ A ^ 2 := sq_le_sq' hv.2.1 hv.2.2
    have hquadA := mul_le_mul_of_nonneg_left (add_le_add_left hv₂ 1)
      (show 0 ≤ 3 * C + C ^ 2 by positivity)
    have hK : K ≤ ε / 8 * t := by
      have h := (div_le_iff₀ hε).mp htK
      linarith only [h]
    have hrate := mul_le_mul_of_nonneg_left
      (integralQuadraticRate_le_velocityIntervalRate θ I hv.1) ht.le
    -- Restore the tilted integrand by exponentiating its logarithmic bound.
    have hpos := tiltedVelocityIntegrand_pos z θ 0 (t + r) y (t * v) htr
    change tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr (t * v) ≤ c
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [log_tiltedVelocityIntegrand, sub_zero]
    dsimp [integralQuadraticRate] at hrate
    dsimp [K] at hK
    nlinarith only [hgreen, hp, hquad, hquadA, hK, hrate, hr.1, hC,
      mul_nonneg hε.le ht.le]
  -- The substitution gives the factor 2At. Absorb it in the remaining rate slack.
  obtain ⟨hfi, hbound⟩ := forward_compact_integral_le I t A c ht hA
    (Real.exp_pos _).le f (continuous_tiltedVelocityIntegrand z θ 0 (t + r) y htr) hupper
  refine ⟨hfi, hbound.trans ?_⟩
  have hlength : 2 * A * t ≤ Real.exp (t * (ε / 2)) := by
    have hscale := (div_le_iff₀ (sq_pos_of_pos hε)).mp htA
    have hsq : 2 * A * t ≤ (t * (ε / 2)) ^ 2 / 2 := by
      have h := mul_le_mul_of_nonneg_left hscale ht.le
      nlinarith only [h]
    have hnonneg : 0 ≤ t * (ε / 2) := by positivity
    have hexp := Real.quadratic_le_exp_of_nonneg hnonneg
    exact hsq.trans (by linarith only [hexp, hnonneg])
  calc
    (2 * A * t) * c ≤ Real.exp (t * (ε / 2)) * c :=
      mul_le_mul_of_nonneg_right hlength (Real.exp_pos _).le
    _ = Real.exp (t * (velocityIntervalRate θ I + ε)) := by
      dsimp [c]
      rw [← Real.exp_add]
      congr 1
      ring

end PathLaws.KS

end
