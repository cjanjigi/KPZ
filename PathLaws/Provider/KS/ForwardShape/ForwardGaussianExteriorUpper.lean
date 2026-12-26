module

public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.TiltedVelocityIntegrand
public import PathLaws.Frozen.KS.ForwardShape.ForwardExteriorRegion
import KPZErgodicity.Main.Provider.GreenShape.GreenShape
import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Filter KPZErgodicity
open scoped Topology

-- On the exterior the displacement from the terminal point is at least
-- half the source coordinate in absolute value.
private theorem forward_heat_quadratic_le {t r y C A x : ℝ}
    (ht : 0 < t) (htr : 0 < t + r) (hr : r ≤ C) (hy : |y| ≤ C)
    (htC : 2 * C ≤ t) (hA : 1 ≤ A) (hx : A * t < |x|) :
    x ^ 2 / (16 * t) ≤ (y - x) ^ 2 / (2 * (t + r)) := by
  have ht_x : t ≤ |x| := by
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ A * t := mul_le_mul_of_nonneg_right hA ht.le
      _ ≤ |x| := hx.le
  have htriangle : |x| ≤ |y - x| + |y| := by
    simpa only [sub_add_cancel, abs_sub_comm x y] using abs_add_le (x - y) y
  have hdist : |x| ≤ 2 * |y - x| := by
    linarith only [htriangle, hy, htC, ht_x]
  have hsq : x ^ 2 ≤ 4 * (y - x) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hdist 2
    rw [sq_abs, mul_pow, sq_abs] at h
    norm_num at h
    exact h
  have hs : 2 * (t + r) ≤ 4 * t := by linarith only [hr, htC, ht]
  calc
    x ^ 2 / (16 * t) ≤ (4 * (y - x) ^ 2) / (16 * t) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ = (y - x) ^ 2 / (4 * t) := by ring
    _ ≤ (y - x) ^ 2 / (2 * (t + r)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hs

-- Spend half the quadratic on the linear tilt and box error. Split the
-- remainder between the cutoff exponent and an integrable Gaussian.
private theorem forward_exterior_exponent_le {t A x θ B : ℝ}
    (ht : 0 < t) (hA : 1 ≤ A) (hθ : 32 * (|θ| + 1) ≤ A)
    (hB : 64 * (4 + |B|) ≤ A) (hx : A * t < |x|) :
    3 * t + (|θ| + 1) * |x| - x ^ 2 / (16 * t) ≤
      t * (B - 1) - (1 / (64 * t)) * x ^ 2 := by
  have hlinear : (|θ| + 1) * |x| ≤ x ^ 2 / (32 * t) := by
    apply (le_div_iff₀ (show 0 < 32 * t by positivity)).mpr
    have hscale := (mul_le_mul_of_nonneg_right hθ ht.le).trans hx.le
    have hmul := mul_le_mul_of_nonneg_right hscale (abs_nonneg x)
    rw [← pow_two, sq_abs] at hmul
    linarith only [hmul]
  have hcutoff : t * (4 + |B|) ≤ x ^ 2 / (64 * t) := by
    apply (le_div_iff₀ (show 0 < 64 * t by positivity)).mpr
    have hscale := (mul_le_mul_of_nonneg_right hB ht.le).trans hx.le
    have ht_x : t ≤ |x| := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hA ht.le).trans hx.le
    calc
      t * (4 + |B|) * (64 * t) = (64 * (4 + |B|) * t) * t := by ring
      _ ≤ |x| * t := mul_le_mul_of_nonneg_right hscale ht.le
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_left ht_x (abs_nonneg x)
      _ = x ^ 2 := by rw [← pow_two, sq_abs]
  have hBabs : -|B| ≤ B := neg_abs_le B
  have hrate := mul_le_mul_of_nonneg_left hBabs ht.le
  have hsplit : x ^ 2 / (16 * t) =
      x ^ 2 / (32 * t) + 2 * (1 / (64 * t) * x ^ 2) := by ring
  rw [div_eq_mul_one_div, mul_comm (x ^ 2)] at hcutoff
  rw [hsplit]
  linarith only [hlinear, hcutoff, hrate]

-- The Gaussian retained in the majorant contributes at most exp(t) to the mass.
private theorem forward_gaussian_integral_le {t : ℝ} (ht : 1 ≤ t)
    (htπ : 64 * Real.pi ≤ t) :
    Integrable (fun x : ℝ => Real.exp (-(1 / (64 * t)) * x ^ 2)) ∧
    (∫ x : ℝ, Real.exp (-(1 / (64 * t)) * x ^ 2)) ≤ Real.exp t := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  refine ⟨integrable_exp_neg_mul_sq (by positivity), ?_⟩
  rw [integral_gaussian]
  have hdiv : Real.pi / (1 / (64 * t)) = 64 * Real.pi * t := by
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [hdiv]
  calc
    _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right htπ htpos.le)
    _ = t := Real.sqrt_sq htpos.le
    _ ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]

/-- Dunlap–Sørensen, Lemma 2.6 (`lem:shapefn`, KS-E12). The JRS
`thm:Z-cont` box estimate from `KPZErgodicity.green_shape_provider` and
the heat quadratic give integrability on the forward exterior and an
upper exponential rate below any prescribed real rate at large cutoffs. -/
theorem forward_gaussian_exterior_upper_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : SpaceTimeNoise Ω) (hW : IsWhiteNoise P W)
    (Z : NormalizedGreenField Ω) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (θ C : ℝ), 0 ≤ C → ∀ B : ℝ, ∀ᶠ A : ℝ in atTop,
      ∃ hA : 0 ≤ A, ∀ᶠ t : ℝ in atTop, 0 < t ∧
        ∀ (ht : 0 < t), ∀ r ∈ Set.Icc (-C) C, ∀ y ∈ Set.Icc (-C) C,
          ∀ htr : 0 < t + r,
          IntegrableOn (tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr)
            (forwardExteriorRegion ⟨t, ht⟩ ⟨A, hA⟩) ∧
          (∫ x in forwardExteriorRegion ⟨t, ht⟩ ⟨A, hA⟩,
            tiltedVelocityIntegrand (Z ω) θ 0 (t + r) y htr x) ≤
            Real.exp (t * B) := by
  -- The box estimate and positivity are available on a single event.
  filter_upwards [green_shape_provider P W hW Z hZ] with ω hω
  obtain ⟨hz, hshape⟩ := hω
  let z : PositiveGreenFunction := ⟨Z ω, hz⟩
  obtain ⟨K, hK, herror⟩ :=
    greenShapeLogError_le_coordinate_sum z (hshape 1 one_pos) 1 one_pos
  obtain ⟨T, _, hprefactor⟩ := gaussian_log_prefactor_uniform 1 one_pos
  intro θ C hC B
  -- Fix a velocity cutoff that absorbs the linear growth and supplies rate B.
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (32 * (|θ| + 1)),
    eventually_ge_atTop (64 * (4 + |B|))] with A hA hθ hB
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨hA0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K + 2 * C),
    eventually_ge_atTop T, eventually_ge_atTop (64 * Real.pi)] with t ht1 htK htT htπ
  have htC : 2 * C ≤ t := by linarith only [htK, hK]
  refine ⟨zero_lt_one.trans_le ht1, ?_⟩
  intro ht r hr y hy htr
  let S := forwardExteriorRegion ⟨t, ht⟩ ⟨A, hA0⟩
  let f := tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hpos (x : ℝ) : 0 < f x := tiltedVelocityIntegrand_pos z θ 0 (t + r) y x htr
  have hyabs : |y| ≤ C := abs_le.mpr hy
  -- The coordinate-linear box error applies at (0, x, t+r, y) for every x.
  have hlog (x : ℝ) (hx : x ∈ S) :
      Real.log (f x) ≤ t * (B - 1) - (1 / (64 * t)) * x ^ 2 := by
    have hbox := (le_abs_self _).trans (herror 0 x (t + r) y htr.le)
    rw [one_mul, abs_zero, add_zero, abs_of_pos htr] at hbox
    have hbox' : greenShapeLogError z ⟨(0, x, t + r, y), htr.le⟩ ≤
        2 * t + |x| := by
      linarith only [hbox, htK, hr.2, hyabs]
    have hpref := (abs_le.mp (hprefactor t (t + r) htT
      (by linarith only [htC, hr.1]) (by linarith only [htC, hr.2, hC]))).1
    have hquad := forward_heat_quadratic_le ht htr hr.2 hyabs htC hA hx
    have htilt : θ * x ≤ |θ| * |x| := by rw [← abs_mul]; exact le_abs_self _
    change Real.log (tiltedVelocityIntegrand z.1 θ 0 (t + r) y htr x) ≤ _
    rw [log_tiltedVelocityIntegrand, sub_zero]
    exact (show _ ≤ 3 * t + (|θ| + 1) * |x| - x ^ 2 / (16 * t) by
      linarith only [hbox', hpref, hquad, htilt, htr]).trans
      (forward_exterior_exponent_le ht hA hθ hB hx)
  -- Domination gives integrability and allows integration of the same bound.
  let g : ℝ → ℝ := fun x =>
    Real.exp (t * (B - 1)) * Real.exp (-(1 / (64 * t)) * x ^ 2)
  obtain ⟨hGaussian, hmass⟩ := forward_gaussian_integral_le ht1 htπ
  have hg : Integrable g := hGaussian.const_mul _
  have hg0 (x : ℝ) : 0 ≤ g x := by dsimp [g]; positivity
  have hfg (x : ℝ) (hx : x ∈ S) : f x ≤ g x := by
    dsimp [g]
    rw [← Real.exp_add, ← Real.log_le_iff_le_exp (hpos x), neg_mul, ← sub_eq_add_neg]
    exact hlog x hx
  have hf : IntegrableOn f S :=
    hg.integrableOn.mono'
      (continuous_tiltedVelocityIntegrand z θ 0 (t + r) y htr).aestronglyMeasurable
      ((ae_restrict_mem hS).mono fun x hx => by
        rw [Real.norm_of_nonneg (hpos x).le]
        exact hfg x hx)
  refine ⟨hf, ?_⟩
  calc
    (∫ x in S, f x) ≤ ∫ x in S, g x :=
      setIntegral_mono_on hf hg.integrableOn hS hfg
    _ ≤ ∫ x, g x := setIntegral_le_integral hg (ae_of_all _ hg0)
    _ ≤ Real.exp (t * (B - 1)) * Real.exp t := by
      dsimp [g]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le
    _ = Real.exp (t * B) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)

end PathLaws.KS

end
