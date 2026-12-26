module

public import PathLaws.Whittaker.Defs
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Filter Set
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace PathLaws.Whittaker

noncomputable section

private lemma sq_div_four_le_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 4 ≤ Real.exp u := by
  nlinarith [Real.quadratic_le_exp_of_nonneg hu, sq_nonneg u]

private lemma exists_one_add_pow_le_exp (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : ℝ, 0 ≤ u → (1 + u) ^ d ≤ C * Real.exp (δ * u) := by
  let C : ℝ := (d.factorial : ℝ) * Real.exp δ / δ ^ d
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u hu
  have hpower := Real.pow_div_factorial_le_exp (δ * (1 + u))
    (show 0 ≤ δ * (1 + u) by positivity) d
  rw [mul_pow, div_le_iff₀ (by positivity)] at hpower
  calc
    (1 + u) ^ d ≤ Real.exp (δ * (1 + u)) * d.factorial / δ ^ d := by
      rw [le_div_iff₀ (pow_pos hδ d), mul_comm ((1 + u) ^ d)]
      exact hpower
    _ = C * Real.exp (δ * u) := by
      rw [mul_add, mul_one, Real.exp_add]
      dsimp [C]
      ring

private lemma weight_add_abs_sub_exp_le (a x : ℝ) (ha : 0 < a) (t : ℝ) :
    a * t + a * |t| - Real.exp (t - x) ≤
      4 * a ^ 2 * Real.exp x := by
  by_cases ht : t ≤ 0
  · rw [abs_of_nonpos ht]
    have hC : 0 ≤ 4 * a ^ 2 * Real.exp x := by positivity
    have he : 0 ≤ Real.exp (t - x) := Real.exp_nonneg _
    have hat : 0 ≤ a * (-t) := mul_nonneg ha.le (neg_nonneg.mpr ht)
    nlinarith
  · have ht0 : 0 ≤ t := le_of_not_ge ht
    rw [abs_of_nonneg ht0]
    have hq := sq_div_four_le_exp ht0
    have heq : Real.exp (t - x) = Real.exp t * Real.exp (-x) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hbound : Real.exp (-x) * t ^ 2 / 4 ≤ Real.exp (t - x) := by
      calc
        Real.exp (-x) * t ^ 2 / 4 = Real.exp (-x) * (t ^ 2 / 4) := by ring
        _ ≤ Real.exp (-x) * Real.exp t :=
          mul_le_mul_of_nonneg_left hq (Real.exp_nonneg _)
        _ = Real.exp (t - x) := by rw [heq]; ring
    have hx : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    have hid :
        4 * Real.exp (-x) *
            (4 * a ^ 2 * Real.exp x -
              (2 * a * t - Real.exp (-x) * t ^ 2 / 4)) =
          (Real.exp (-x) * t - 4 * a) ^ 2 := by
      calc
        4 * Real.exp (-x) *
            (4 * a ^ 2 * Real.exp x -
              (2 * a * t - Real.exp (-x) * t ^ 2 / 4)) =
            16 * a ^ 2 * (Real.exp x * Real.exp (-x)) -
              8 * a * (Real.exp (-x) * t) +
                (Real.exp (-x) * t) ^ 2 := by ring
        _ = (Real.exp (-x) * t - 4 * a) ^ 2 := by rw [hx]; ring
    have hnonneg :
        0 ≤ 4 * Real.exp (-x) *
          (4 * a ^ 2 * Real.exp x -
            (2 * a * t - Real.exp (-x) * t ^ 2 / 4)) := by
      rw [hid]
      exact sq_nonneg _
    have hfactor : 0 < 4 * Real.exp (-x) :=
      mul_pos (by norm_num) (Real.exp_pos (-x))
    have hquad :
        2 * a * t - Real.exp (-x) * t ^ 2 / 4 ≤
          4 * a ^ 2 * Real.exp x := by
      have hinner := nonneg_of_mul_nonneg_right hnonneg hfactor
      linarith
    linarith

private lemma norm_le_sum_abs {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ ≤ ∑ i, |v i| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

private lemma baxterKernel_norm (N : ℕ) (y : ℝ) (x τ : TodaState N) :
    ‖baxterKernel N y x τ‖ =
      Real.exp (-((∑ j, Real.exp (τ j - x j)) +
        ∑ j : Fin N, Real.exp (x j.succ - τ j.castSucc))) := by
  simp [baxterKernel, Complex.norm_exp, Complex.mul_re, - Complex.ofReal_sub, - Complex.ofReal_exp]

/-- Absolute convergence on the weighted domain, Astra (12). -/
theorem baxter_weighted_domain
    (N d : ℕ) (y : ℝ) (x : TodaState N) (α A : ℝ)
    (hα : 0 < α) (f : TodaState N → ℂ) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ τ ∂(volume : Measure (TodaState N)),
      ‖f τ‖ ≤ A * (1 + ‖τ‖)^d * Real.exp (α * trace τ)) :
    Integrable (fun τ => baxterKernel N y x τ * f τ) := by
  classical
  -- Absorb polynomial growth into a small exponential, as in Astra (12).
  obtain ⟨Cp, hCp, hCp_bound⟩ :=
    exists_one_add_pow_le_exp d
      (show 0 < α / 2 by positivity)
  let r : ℝ := α / 2
  let C : Fin (N + 1) → ℝ :=
    fun j => 4 * α ^ 2 * Real.exp (x j)
  let K : ℝ := |A| * Cp * ∏ j, Real.exp (C j)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  -- A product of one-dimensional exponential tails is integrable.
  have hprod : Integrable (fun τ : TodaState N =>
      ∏ j, Real.exp (-r * |τ j|)) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_abs r hr
  have hmajorant : Integrable (fun τ : TodaState N =>
      K * ∏ j, Real.exp (-r * |τ j|)) :=
    hprod.const_mul K
  refine hmajorant.mono' ?_ ?_
  · have hc : Continuous (fun τ : TodaState N => baxterKernel N (y : ℂ) x τ) := by
      unfold baxterKernel trace
      fun_prop
    exact hc.aestronglyMeasurable.mul hf
  · filter_upwards [hb] with τ hτ
    let P : ℝ := (1 + ‖τ‖) ^ d
    let Q : ℝ := ∑ j, Real.exp (τ j - x j)
    let R : ℝ := ∑ j : Fin N, Real.exp (x j.succ - τ j.castSucc)
    have hP : 0 ≤ P := by
      dsimp [P]
      positivity
    have hQ : 0 ≤ Q := by
      dsimp [Q]
      exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    have hR : 0 ≤ R := by
      dsimp [R]
      exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    have hτ' : ‖f τ‖ ≤ A * P * Real.exp (α * trace τ) := by
      simpa [P] using hτ
    have hk : ‖baxterKernel N y x τ‖ = Real.exp (-(Q + R)) := by
      simpa [Q, R] using baxterKernel_norm N y x τ
    have hnorm : ‖τ‖ ≤ ∑ j, |τ j| :=
      norm_le_sum_abs τ
    -- Split the exponential weight into independent coordinate factors.
    have hdecomp :
        Real.exp (r * ∑ j, |τ j|) * Real.exp (α * trace τ - Q) =
          ∏ j, Real.exp
            (α * τ j - Real.exp (τ j - x j) + r * |τ j|) := by
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      simp only [Q, trace, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    -- The kernel exponential absorbs the positive coordinate growth.
    have hprod_le :
        (∏ j, Real.exp
          (α * τ j - Real.exp (τ j - x j) + r * |τ j|)) ≤
        ∏ j, (Real.exp (C j) * Real.exp (-r * |τ j|)) := by
      simp only [← Real.exp_add, ← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      apply Finset.sum_le_sum
      intro j hj
      have hlinear :=
        weight_add_abs_sub_exp_le α (x j) hα (τ j)
      dsimp [C, r]
      nlinarith
    calc
      ‖baxterKernel N y x τ * f τ‖ =
          ‖baxterKernel N y x τ‖ * ‖f τ‖ := norm_mul _ _
      _ ≤ Real.exp (-(Q + R)) *
          (A * P * Real.exp (α * trace τ)) := by
        rw [hk]
        exact mul_le_mul_of_nonneg_left hτ' (Real.exp_nonneg _)
      _ = A * P * Real.exp (α * trace τ - (Q + R)) := by
        calc
          Real.exp (-(Q + R)) * (A * P * Real.exp (α * trace τ)) =
              A * P * (Real.exp (α * trace τ) * Real.exp (-(Q + R))) := by
            ring
          _ = A * P * Real.exp (α * trace τ + (-(Q + R))) := by
            rw [Real.exp_add]
          _ = A * P * Real.exp (α * trace τ - (Q + R)) := by
            rw [sub_eq_add_neg]
      _ ≤ |A| * P * Real.exp (α * trace τ - (Q + R)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self A) hP)
          (Real.exp_nonneg _)
      _ ≤ |A| * P * Real.exp (α * trace τ - Q) := by
        have he : Real.exp (α * trace τ - (Q + R)) ≤
            Real.exp (α * trace τ - Q) := by
          apply Real.exp_le_exp.mpr
          linarith
        exact mul_le_mul_of_nonneg_left he
          (mul_nonneg (abs_nonneg A) hP)
      _ ≤ |A| * (Cp * Real.exp (r * ‖τ‖)) *
          Real.exp (α * trace τ - Q) := by
        have hp : P ≤ Cp * Real.exp (r * ‖τ‖) := by
          have hh := hCp_bound ‖τ‖ (norm_nonneg τ)
          simpa [P, r] using hh
        have hp' : |A| * P ≤
            |A| * (Cp * Real.exp (r * ‖τ‖)) :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg A)
        exact mul_le_mul_of_nonneg_right hp' (Real.exp_nonneg _)
      _ ≤ |A| * (Cp * Real.exp (r * ∑ j, |τ j|)) *
          Real.exp (α * trace τ - Q) := by
        have he : Real.exp (r * ‖τ‖) ≤
            Real.exp (r * ∑ j, |τ j|) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left hnorm hr.le
        have hce : Cp * Real.exp (r * ‖τ‖) ≤
            Cp * Real.exp (r * ∑ j, |τ j|) :=
          mul_le_mul_of_nonneg_left he hCp
        have hh : |A| * (Cp * Real.exp (r * ‖τ‖)) ≤
            |A| * (Cp * Real.exp (r * ∑ j, |τ j|)) :=
          mul_le_mul_of_nonneg_left hce (abs_nonneg A)
        exact mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
      _ = |A| * Cp *
          (Real.exp (r * ∑ j, |τ j|) * Real.exp (α * trace τ - Q)) := by
        ring
      _ = |A| * Cp *
          ∏ j, Real.exp
            (α * τ j - Real.exp (τ j - x j) + r * |τ j|) := by
        rw [hdecomp]
      _ ≤ |A| * Cp *
          ∏ j, (Real.exp (C j) * Real.exp (-r * |τ j|)) := by
        exact mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg (abs_nonneg A) hCp)
      _ = K * ∏ j, Real.exp (-r * |τ j|) := by
        simp only [K, Finset.prod_mul_distrib]
        ring

/-- The endpoint Euler integral in Astra §6, with absolute
convergence from `Complex.GammaIntegral_convergent`. -/
private theorem baxter_endpoint_integral (s : ℂ) (a : ℝ) (hs : 0 < s.re) (ha : 0 < a) :
    Integrable (fun t : ℝ => Complex.exp (s * (t : ℂ) - ↑(a * Real.exp t))) ∧
    (∫ t : ℝ, Complex.exp (s * (t : ℂ) - ↑(a * Real.exp t))) =
      Complex.exp (-s * (Real.log a : ℂ)) * Complex.Gamma s := by
  let v : ℝ → ℝ := fun t => a * Real.exp t
  let g : ℝ → ℂ := fun u => (Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)
  -- The map v = a exp(t) has image the positive half-line and Jacobian v.
  have hpos (t : ℝ) : 0 < v t := mul_pos ha (Real.exp_pos _)
  have hv : v '' univ = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, -, rfl⟩
      exact hpos t
    · intro hu
      have hu' : 0 < u := hu
      refine ⟨Real.log (u / a), mem_univ _, ?_⟩
      dsimp [v]
      rw [Real.exp_log (div_pos hu' ha)]
      field_simp
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : HasDerivWithinAt v (v t) univ t :=
    ((Real.hasDerivAt_exp t).const_mul a).hasDerivWithinAt
  have hinj : InjOn v univ := by
    intro t _ u _ htu
    exact Real.exp_injective (mul_left_cancel₀ ha.ne' htu)
  have habs : Integrable (fun t => |v t| • g (v t)) := by
    rw [← integrableOn_univ, ← integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hd hinj, hv]
    exact Complex.GammaIntegral_convergent hs
  have hEuler : (∫ t, |v t| • g (v t)) = Complex.Gamma s := by
    rw [← setIntegral_univ, ← integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hd hinj, hv, Complex.Gamma_eq_integral hs]
    rfl
  -- The Jacobian changes the Euler power from s - 1 to s.
  have hfactor (t : ℝ) :
      Complex.exp (s * (t : ℂ) - ↑(v t)) =
        Complex.exp (-s * (Real.log a : ℂ)) * (|v t| • g (v t)) := by
    have hl : Real.log (v t) = Real.log a + t := by
      simp [v, Real.log_mul ha.ne' (Real.exp_ne_zero _)]
    have hvexp : (v t : ℂ) = Complex.exp (Real.log (v t) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (hpos t)]
    rw [abs_of_pos (hpos t), Complex.real_smul, show g (v t) =
      (Real.exp (-v t) : ℂ) * (v t : ℂ) ^ (s - 1) from rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos t).ne'),
      ← Complex.ofReal_log (hpos t).le, Complex.ofReal_exp, Complex.ofReal_neg]
    conv_rhs => enter [2, 1]; rw [hvexp]
    simp only [← Complex.exp_add, hl, Complex.ofReal_add]
    congr 1
    ring
  simp_rw [show ∀ t : ℝ, a * Real.exp t = v t from fun _ => rfl, hfactor]
  exact ⟨habs.const_mul _, by rw [integral_const_mul, hEuler]⟩

/-- The interior reflection in Astra §6 preserves the energy
and reverses the linear exponent. Both scalar integrals converge absolutely. -/
private theorem baxter_interior_reflection (s : ℂ) (a b : ℝ) (hs : 0 < s.re)
    (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => Complex.exp (s * (t : ℂ) -
      ↑(a * Real.exp t + b * Real.exp (-t)))) ∧
    Integrable (fun t : ℝ => Complex.exp (-(s * (t : ℂ)) -
      ↑(a * Real.exp t + b * Real.exp (-t)))) ∧
    (∫ t : ℝ, Complex.exp (s * (t : ℂ) - ↑(a * Real.exp t + b * Real.exp (-t)))) =
      Complex.exp (s * (Real.log (b / a) : ℂ)) *
        ∫ t : ℝ, Complex.exp (-(s * (t : ℂ)) - ↑(a * Real.exp t + b * Real.exp (-t))) := by
  let f : ℝ → ℂ := fun t => Complex.exp (s * (t : ℂ) -
    ↑(a * Real.exp t + b * Real.exp (-t)))
  let g : ℝ → ℂ := fun t => Complex.exp (-(s * (t : ℂ)) -
    ↑(a * Real.exp t + b * Real.exp (-t)))
  let c := Real.log (b / a)
  -- Dropping the nonnegative b term bounds the modulus by the Euler endpoint.
  have hdom : Integrable f := by
    refine (baxter_endpoint_integral s a hs ha).1.norm.mono' ?_ ?_
    · exact (show Continuous f by dsimp [f]; fun_prop).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      simp only [f, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      exact Real.exp_le_exp.mpr (by linarith [mul_nonneg hb.le (Real.exp_nonneg (-t))])
  let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight c)
  -- Reflection t ↦ c - t is negation followed by translation, so it preserves volume.
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_add_right volume c).comp (Measure.measurePreserving_neg volume)
  have hce : Real.exp c = b / a := Real.exp_log (div_pos hb ha)
  have henergy (t : ℝ) :
      a * Real.exp (c - t) + b * Real.exp (-(c - t)) =
        a * Real.exp t + b * Real.exp (-t) := by
    rw [show -(c - t) = t - c by ring, Real.exp_sub, Real.exp_sub, hce, Real.exp_neg]
    field_simp [ha.ne', hb.ne']
    exact add_comm _ _
  have hreflect (t : ℝ) : f (e t) = Complex.exp (s * (c : ℂ)) * g t := by
    change f (-t + c) = _
    rw [show -t + c = c - t by ring]
    simp only [f, g, henergy, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  -- Transfer absolute convergence to the reversed phase through the reflected integrand.
  have hreflect_inv (t : ℝ) : g t = Complex.exp (-(s * (c : ℂ))) * f (e t) := by
    rw [hreflect, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hg : Integrable g := by
    exact ((he.integrable_comp_of_integrable hdom).const_mul
      (Complex.exp (-(s * (c : ℂ))))).congr
        (Eventually.of_forall fun t => (hreflect_inv t).symm)
  refine ⟨hdom, hg, ?_⟩
  change (∫ t, f t) = Complex.exp (s * (c : ℂ)) * ∫ t, g t
  rw [← he.integral_comp' f, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hreflect)

/-- Baxter exchange in Kozlowski's `ecriture relation echange op L cal et La big`
at height one, with Astra's absolute convergence witnesses for both integrals. -/
theorem baxter_lambda_exchange (N : ℕ) (x : TodaState (N + 1)) (z : TodaState N)
    (y w : ℂ) (h : w.im < y.im) :
    Integrable (fun τ => baxterKernel (N + 1) y x τ * lambdaKernel N w τ z) ∧
    Integrable (fun u => lambdaKernel N w x u * baxterKernel N y u z) ∧
    (∫ τ, baxterKernel (N + 1) y x τ * lambdaKernel N w τ z) =
      Complex.Gamma (Complex.I * (w - y)) *
        ∫ u, lambdaKernel N w x u * baxterKernel N y u z := by
  let s := Complex.I * (w - y)
  have hs : 0 < s.re := by
    simpa [s, Complex.mul_re, Complex.sub_im] using sub_pos.mpr h
  -- Collect the coefficients of exp(t) and exp(-t) in each coordinate.
  let A : Fin (N + 2) → ℝ :=
    Fin.cases (Real.exp (-x 0)) (fun j => Real.exp (-x j.succ) + Real.exp (-z j))
  let B (j : Fin (N + 1)) := Real.exp (x j.succ) + Real.exp (z j)
  have hA (j : Fin (N + 2)) : 0 < A j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Real.exp_pos _
    · exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hB (j : Fin (N + 1)) : 0 < B j := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hpos (τ : TodaState (N + 1)) :
      (∑ j, A j * Real.exp (τ j)) =
        (∑ j, Real.exp (τ j - x j)) + ∑ j : Fin (N + 1), Real.exp (τ j.succ - z j) := by
    rw [Fin.sum_univ_succ (fun j => A j * Real.exp (τ j)),
      Fin.sum_univ_succ (fun j => Real.exp (τ j - x j))]
    simp only [A, Fin.cases_zero, Fin.cases_succ, add_mul, ← Real.exp_add, neg_add_eq_sub,
      Finset.sum_add_distrib]
    ring
  have hneg (u : TodaState N) :
      (∑ j, B j * Real.exp (-u j)) =
        (∑ j, Real.exp (x j.succ - u j)) + ∑ j, Real.exp (z j - u j) := by
    simp only [B, add_mul, ← Real.exp_add, ← sub_eq_add_neg, Finset.sum_add_distrib]
  let cL := Complex.I * y * (trace x : ℂ) - Complex.I * w * (trace z : ℂ)
  let cR := Complex.I * w * (trace x : ℂ) - Complex.I * y * (trace z : ℂ)
  let f (j : Fin (N + 1)) (t : ℝ) :=
    Complex.exp (s * (t : ℂ) - ↑(A j.castSucc * Real.exp t + B j * Real.exp (-t)))
  let g (j : Fin (N + 1)) (t : ℝ) :=
    Complex.exp (-(s * (t : ℂ)) - ↑(A j.castSucc * Real.exp t + B j * Real.exp (-t)))
  let F (t : ℝ) := Complex.exp (s * (t : ℂ) - ↑(A (Fin.last (N + 1)) * Real.exp t))
  let L : Fin (N + 2) → ℝ → ℂ := Fin.lastCases F f
  -- On the left, the final coordinate has only the positive exponential.
  have hleft (τ : TodaState (N + 1)) :
      baxterKernel (N + 1) y x τ * lambdaKernel N w τ z =
        Complex.exp cL * ∏ j, L j (τ j) := by
    rw [Fin.prod_univ_castSucc]
    simp only [L, Fin.lastCases_castSucc, Fin.lastCases_last, f, F, baxterKernel, lambdaKernel,
      ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hposτ := hpos τ
    rw [Fin.sum_univ_castSucc] at hposτ
    have hp := congrArg Complex.ofReal hposτ
    have hn := congrArg Complex.ofReal (hneg (fun j => τ j.castSucc))
    have ht := congrArg Complex.ofReal (Fin.sum_univ_castSucc τ)
    simp only [Complex.ofReal_add] at hp hn ht
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.ofReal_add,
      Finset.sum_add_distrib, ← Complex.ofReal_sum]
    dsimp [s, cL]
    simp only [trace, Complex.ofReal_sub, ht]
    linear_combination (norm := ring) hp + hn
  -- The right-hand kernel has the same coefficients and opposite coordinate phases.
  have hright (u : TodaState N) :
      lambdaKernel N w x u * baxterKernel N y u z =
        Complex.exp cR * ∏ j, g j (u j) := by
    simp only [g, baxterKernel, lambdaKernel, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hposA : ∑ j : Fin (N + 1), A j.castSucc * Real.exp (u j) =
        (∑ j, Real.exp (u j - x j.castSucc)) +
          ∑ j : Fin N, Real.exp (u j.succ - z j.castSucc) := by
      rw [Fin.sum_univ_succ (fun j => A j.castSucc * Real.exp (u j)),
        Fin.sum_univ_succ (fun j => Real.exp (u j - x j.castSucc))]
      simp only [A, Fin.castSucc_zero, Fin.cases_zero, ← Fin.succ_castSucc, Fin.cases_succ,
        add_mul, ← Real.exp_add, neg_add_eq_sub, Finset.sum_add_distrib, add_assoc]
    have hp := congrArg Complex.ofReal hposA
    have hn := congrArg Complex.ofReal (hneg u)
    simp only [Complex.ofReal_add] at hp hn
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Complex.ofReal_add, Finset.sum_add_distrib, ← Complex.ofReal_sum]
    dsimp [s, cR]
    simp only [trace, Complex.ofReal_sub]
    linear_combination (norm := ring) hp + hn
  -- Use the Euler endpoint and interior reflection with their absolute convergence witnesses.
  have hend := baxter_endpoint_integral s (A (Fin.last (N + 1))) hs (hA _)
  have hinterior (j : Fin (N + 1)) :=
    baxter_interior_reflection s (A j.castSucc) (B j) hs (hA _) (hB _)
  have hL (j : Fin (N + 2)) : Integrable (L j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [L, Fin.lastCases_last] using hend.1
    · simpa only [L, Fin.lastCases_castSucc] using (hinterior k).1
  have hG (j : Fin (N + 1)) : Integrable (g j) := (hinterior j).2.1
  have hLi := (Integrable.fintype_prod hL).const_mul (Complex.exp cL)
  have hGi := (Integrable.fintype_prod hG).const_mul (Complex.exp cR)
  refine ⟨hLi.congr (Eventually.of_forall fun τ => (hleft τ).symm),
    hGi.congr (Eventually.of_forall fun u => (hright u).symm), ?_⟩
  -- Telescope the logarithms by relating B_j to A_{j+1}.
  have hlog (j : Fin (N + 1)) :
      Real.log (B j / A j.castSucc) =
        Real.log (A j.succ) - Real.log (A j.castSucc) + x j.succ + z j := by
    have hcoeff : B j = A j.succ * Real.exp (x j.succ + z j) := by
      simp only [A, B, Fin.cases_succ, add_mul, ← Real.exp_add]
      rw [show -x j.succ + (x j.succ + z j) = z j by ring,
        show -z j + (x j.succ + z j) = x j.succ by ring, add_comm]
    rw [Real.log_div (hB j).ne' (hA _).ne', hcoeff,
      Real.log_mul (hA _).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have htel :
      (∑ j, Real.log (B j / A j.castSucc)) - Real.log (A (Fin.last (N + 1))) =
        trace x + trace z := by
    simp only [hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib, trace]
    have hstart := Fin.sum_univ_succ (fun j => Real.log (A j))
    have hlast := Fin.sum_univ_castSucc (fun j => Real.log (A j))
    have hzero : Real.log (A 0) = -x 0 := Real.log_exp _
    simp only [hzero] at hstart
    rw [Fin.sum_univ_succ x]
    linarith only [hstart, hlast]
  have hphase :
      cL + (∑ j, s * (Real.log (B j / A j.castSucc) : ℂ)) +
        -s * (Real.log (A (Fin.last (N + 1))) : ℂ) = cR := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    have hh := congrArg Complex.ofReal htel
    simp only [Complex.ofReal_sub, Complex.ofReal_add] at hh
    dsimp [cL, cR, s]
    linear_combination (norm := ring) (Complex.I * (w - y)) * hh
  -- Finite-product Fubini reduces the kernel identity to the scalar calculations.
  simp_rw [hleft, hright, integral_const_mul, integral_fintype_prod_volume_eq_prod]
  rw [Fin.prod_univ_castSucc]
  simp only [L, Fin.lastCases_castSucc, Fin.lastCases_last]
  have hF : (∫ t, F t) =
      Complex.exp (-s * (Real.log (A (Fin.last (N + 1))) : ℂ)) * Complex.Gamma s := hend.2
  have hf (j : Fin (N + 1)) :
      (∫ t, f j t) = Complex.exp (s * (Real.log (B j / A j.castSucc) : ℂ)) *
        ∫ t, g j t := (hinterior j).2.2
  simp only [hf, hF, Finset.prod_mul_distrib, ← Complex.exp_sum]
  rw [← hphase, Complex.exp_add, Complex.exp_add]
  ring

end

end PathLaws.Whittaker
