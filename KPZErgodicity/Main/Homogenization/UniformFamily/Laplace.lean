module

public import KPZErgodicity.Main.Homogenization.UniformFamily.Cost

@[expose] public section

namespace KPZErgodicity.UniformFamily

open MeasureTheory Filter
open scoped Topology

-- Use half the available radius to turn the strict modulus into a closed interval estimate.
private theorem common_radius (A : Set HomogenizationPotential)
    (hA : UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ)))
    (T R δ : ℝ) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ (U : A) (t : Set.Ioi (0 : ℝ)), t.1 ≤ T → ∀ x z w : ℝ,
        |z| ≤ R → |w - z| ≤ r →
        w ^ 2 / 2 + U.1.1 (x + Real.sqrt t.1 * w) ≤
          z ^ 2 / 2 + U.1.1 (x + Real.sqrt t.1 * z) + δ := by
  -- Use the common modulus for the potential and compact continuity for the quadratic.
  obtain ⟨d, hd, hmod⟩ := Metric.uniformEquicontinuous_iff.mp hA (δ / 2) (by positivity)
  have hc : Continuous (fun w : ℝ => w ^ 2 / 2) := by fun_prop
  obtain ⟨s, hs, hq⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := -(R + 1)) (b := R + 1) |>.uniformContinuousOn_of_continuous
      hc.continuousOn) (δ / 2) (by positivity)
  let r := min 1 (min (s / 2) (d / 2 / Real.sqrt T))
  have hr : r ≤ 1 := min_le_left _ _
  refine ⟨r, by dsimp [r]; positivity, hr, ?_⟩
  intro U t ht x z w hz hw
  have hrs : r ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrd : r ≤ d / 2 / Real.sqrt T := (min_le_right _ _).trans (min_le_right _ _)
  -- The enlarged compact interval also contains the nearby point.
  have hwR : |w| ≤ R + 1 := by
    have h := abs_sub_le w z 0
    rw [sub_zero, sub_zero] at h
    linarith
  have hquad := hq w (abs_le.mp hwR) z (abs_le.mp (by linarith : |z| ≤ R + 1))
    (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at hquad
  have hdist : dist (x + Real.sqrt t.1 * w) (x + Real.sqrt t.1 * z) < d := by
    rw [dist_add_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt T * r := mul_le_mul (Real.sqrt_le_sqrt ht) hw (abs_nonneg _) (by positivity)
      _ ≤ d / 2 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hrd
      _ < d := by linarith
  have hu := hmod _ _ hdist U
  rw [Real.dist_eq] at hu
  linarith [(abs_lt.mp hu).2, (abs_lt.mp hquad).2]

-- The centered linear bound is absorbed by the quadratic, leaving a Gaussian
-- even with perturbation and a unit gap from the value at the origin.
private theorem tail (V : ℝ → ℝ) (m B : ℝ) (hB : 0 < B)
    (hg : ∀ w : ℝ, |V w - V 0| ≤ 1 + B * |w|)
    (hub : ∀ w : ℝ, -(w ^ 2 / 2 + V w) ≤ m)
    (w : ℝ) (hw : 16 * (1 + B) < |w|) :
    -(w ^ 2 / 2 + V w) + (1 + w ^ 2) / 16 ≤ m - 1 - (1 / 8) * w ^ 2 := by
  have hzero := hub 0
  norm_num at hzero
  have hlin := mul_le_mul_of_nonneg_right hw.le (abs_nonneg w)
  rw [← sq, sq_abs] at hlin
  have hlarge : 16 ≤ |w| := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hlarge 2
  rw [sq_abs] at hsq
  linarith [(abs_le.mp (hg w)).1, mul_nonneg hB.le (abs_nonneg w)]

-- One window contains all approximate optimizers, and the perturbation is
-- uniformly small on its unit enlargement.
private theorem comparisons (B R δ r η : ℝ) (hB : 0 < B) (hR : R = 16 * (1 + B))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hsmall : η * (1 + (R + 1) ^ 2) ≤ δ)
    (V F : ℝ → ℝ) (m a : ℝ) (ha : 1 ≤ a)
    (hg : ∀ w : ℝ, |V w - V 0| ≤ 1 + B * |w|)
    (hub : ∀ w : ℝ, -(w ^ 2 / 2 + V w) ≤ m)
    (hnear : ∃ z : ℝ, m - δ < -(z ^ 2 / 2 + V z))
    (hmod : ∀ z w : ℝ, |z| ≤ R → |w - z| ≤ r →
      w ^ 2 / 2 + V w ≤ z ^ 2 / 2 + V z + δ)
    (he : ∀ w : ℝ, |F w - (-(w ^ 2 / 2 + V w))| ≤ η * (1 + w ^ 2))
    (hi : Integrable (fun w : ℝ => Real.exp (a * F w))) :
    let f := fun w : ℝ => Real.exp (a * F w)
    let G := fun w : ℝ => Real.exp (-(1 / 8) * w ^ 2)
    Integrable G ∧
    (2 * r) * Real.exp (a * (m - 3 * δ)) ≤ (∫ w, f w) ∧
    (∫ w, f w) ≤ (2 * R + ∫ w, G w) * Real.exp (a * (m + δ)) := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by rw [hR]; positivity
  have hlocal : ∀ w : ℝ, |w| ≤ R + 1 → |F w - (-(w ^ 2 / 2 + V w))| ≤ δ := by
    intro w hw
    have hw2 := pow_le_pow_left₀ (abs_nonneg w) hw 2
    rw [sq_abs] at hw2
    exact (he w).trans ((mul_le_mul_of_nonneg_left (by linarith) hη.le).trans hsmall)
  -- Localize a near optimizer by comparison with the origin.
  obtain ⟨z, hz⟩ := hnear
  have hzR : |z| ≤ R := by
    by_contra! h
    rw [hR] at h
    linarith [tail V m B hB hg hub z h, sq_nonneg z]
  -- On a common interval pay δ each for optimization, continuity and perturbation.
  have hl : ∀ w : ℝ, |w - z| ≤ r →
      Real.exp (a * (m - 3 * δ)) ≤ Real.exp (a * F w) := by
    intro w hw
    have hwR : |w| ≤ R + 1 := by
      have h := abs_sub_le w z 0
      rw [sub_zero, sub_zero] at h
      linarith
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by
      linarith [hmod z w hzR hw, (abs_le.mp (hlocal w hwR)).1]) ha0.le
  have hlower := homogenization_integral_lower_of_interval _ hi
    (fun _ => (Real.exp_pos _).le) z r _ hr hl
  -- On the window the unperturbed exponent is everywhere at most m.
  have hc : ∀ w : ℝ, |w| ≤ R → Real.exp (a * F w) ≤ Real.exp (a * (m + δ)) := by
    intro w hw
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by
      linarith [hub w, (abs_le.mp (hlocal w (by linarith))).2]) ha0.le
  -- Outside, retain a fixed Gaussian factor since a is at least one.
  have ht : ∀ w : ℝ, R < |w| → Real.exp (a * F w) ≤
      Real.exp (a * (m + δ)) * Real.exp (-(1 / 8) * w ^ 2) := by
    intro w hw
    rw [← Real.exp_add, Real.exp_le_exp]
    rw [hR] at hw
    have herr := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ 1 + w ^ 2 by positivity)
    have hF : F w ≤ m + δ - (1 / 8) * w ^ 2 := by
      linarith [(abs_le.mp (he w)).2, tail V m B hB hg hub w hw]
    linarith [mul_le_mul_of_nonneg_left hF ha0.le, mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg w)]
  obtain ⟨hG, hu⟩ := homogenization_integral_upper_of_compact_gaussian _ hi R _ _ (1 / 8)
    hR0.le (Real.exp_pos _).le (by norm_num) hc ht
  refine ⟨hG, hlower, hu.trans ?_⟩
  exact le_of_eq (by ring)

-- Transfer both comparisons through logarithms after absorbing fixed constants.
private theorem log_bounds (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, ∀ I m : ℝ,
      L * Real.exp (a * (m - 3 * δ)) ≤ I → I ≤ M * Real.exp (a * (m + δ)) →
      0 < I ∧ |Real.log I / a - m| ≤ 4 * δ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (|Real.log L| / δ),
    eventually_ge_atTop (|Real.log M| / δ)] with a ha1 hl hm
  intro I m hlow hupp
  have ha : 0 < a := by linarith
  have hI := lt_of_lt_of_le (mul_pos hL (Real.exp_pos _)) hlow
  -- Positivity of the lower integral bound justifies both logarithms.
  have h1 := Real.log_le_log (mul_pos hL (Real.exp_pos _)) hlow
  have h2 := Real.log_le_log hI hupp
  rw [Real.log_mul hL.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  rw [Real.log_mul hM.ne' (Real.exp_ne_zero _), Real.log_exp] at h2
  have h3 := (abs_le.mp ((div_le_iff₀ hδ).mp hl)).1
  have h4 := (abs_le.mp ((div_le_iff₀ hδ).mp hm)).2
  refine ⟨hI, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ ha]
    linarith [mul_pos ha hδ]
  · rw [sub_le_comm, le_div_iff₀ ha]
    linarith

/-- The integral comparisons of `homogenization_uniform_laplace` (KE11, `cor:StHom`)
hold jointly for the transformed family. Integrability comes from the height formula. -/
theorem uniform_laplace (A : Set HomogenizationPotential)
    (hA : UniformEquicontinuous (fun U : A => (U.1.1 : ℝ → ℝ)))
    (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ a : ℝ in atTop,
      ∀ (U : A) (t : Set.Ioi (0 : ℝ)), t.1 ≤ T → ∀ (x : ℝ) (F : ℝ → ℝ),
        (∀ w : ℝ, |F w - (-(w ^ 2 / 2 + U.1.1 (x + Real.sqrt t.1 * w)))| ≤
          η * (1 + w ^ 2)) →
        Integrable (fun w : ℝ => Real.exp (a * F w)) →
        0 < (∫ w : ℝ, Real.exp (a * F w)) ∧
        |Real.log (∫ w : ℝ, Real.exp (a * F w)) / a -
          (t.1 / 24 - hopfLaxReadout U.1 t x)| ≤ ε := by
  -- Choose every radius and error tolerance before specifying potential, time or point.
  let δ := min 1 (ε / 4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨B, hB, hg⟩ := centered_growth A hA T hT
  let R := 16 * (1 + B)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨r, hr, hr1, hmod⟩ := common_radius A hA T R δ hT hδ
  let η := min (1 / 16) (δ / (1 + (R + 1) ^ 2))
  have hη : 0 < η := by dsimp [η]; positivity
  have hs : η * (1 + (R + 1) ^ 2) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  -- The Gaussian mass and interval length give fixed logarithmic errors.
  let G := fun w : ℝ => Real.exp (-(1 / 8) * w ^ 2)
  have hG : 0 ≤ ∫ w, G w := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    log_bounds (2 * r) (2 * R + ∫ w, G w) (by positivity) (by positivity) δ hδ] with a ha hlog
  intro U t ht x F he hi
  -- Apply the deterministic comparisons to the transformed Hopf–Lax problem.
  obtain ⟨hub, hnear⟩ := transformed_target U.1 t x δ hδ
  have hg' : ∀ w : ℝ, |U.1.1 (x + Real.sqrt t.1 * w) -
      U.1.1 (x + Real.sqrt t.1 * 0)| ≤ 1 + B * |w| := by
    simpa only [mul_zero, add_zero] using hg U t ht x
  obtain ⟨_, hl, hu⟩ := comparisons B R δ r η hB rfl hδ (min_le_left _ _) hr hr1
    hη (min_le_left _ _) hs (fun w => U.1.1 (x + Real.sqrt t.1 * w)) F _ a ha
    hg' hub hnear (hmod U t ht x) he hi
  have h := hlog _ _ hl hu
  exact ⟨h.1, h.2.trans (by linarith [show δ ≤ ε / 4 from min_le_right _ _])⟩

end KPZErgodicity.UniformFamily

end
