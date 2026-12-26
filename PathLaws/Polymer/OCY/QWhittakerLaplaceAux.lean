module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceDefs
public import PathLaws.Macdonald.Defs.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import PathLaws.Polymer.OCY.TodaWhittaker
public import Mathlib.MeasureTheory.Integral.Prod
import all PathLaws.Macdonald.QPochhammer
import all PathLaws.Macdonald.Eigenbasis
import all PathLaws.Polymer.OCY.OcyLaplaceTransform
import PathLaws.Macdonald.QBinomial
import PathLaws.Macdonald.Branching
import PathLaws.Macdonald.Plancherel
import PathLaws.Macdonald.Givental
import PathLaws.Polymer.OCY.QWhittakerPlancherelProbability
import PathLaws.Polymer.OCY.OcyLaplaceTransformAux

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY
noncomputable section

/-- In BCF `gwwprimeeqn`, the infinite q-Pochhammer denominator is
nonzero whenever none of its factors vanishes. -/
theorem qPochhammerInf_ne_zero_of_factors (q : QParameter) (w : ℂ)
    (hw : ∀ k : ℕ, 1 - w * (q.1 : ℂ) ^ k ≠ 0) : qPochhammerInf q w ≠ 0 := by
  apply qPochhammerInf_ne_zero q w
  intro k he
  apply hw k
  rw [he, inv_mul_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr q.2.1.ne')), sub_self]

private theorem qPochhammer_q_lower (q : QParameter) :
    0 < ‖qPochhammerInf q q.1‖ ∧
      ∀ n, ‖qPochhammerInf q q.1‖ ≤ ‖qPochhammer q q.1 n‖ := by
  have hq : ‖(q.1 : ℂ)‖ < 1 := by simpa only [Complex.norm_of_nonneg q.2.1.le] using q.2.2
  refine ⟨norm_pos_iff.mpr (PathLaws.Macdonald.qPochhammerInf_ne_zero q hq), fun n => ?_⟩
  rw [← PathLaws.Macdonald.qPochhammer_mul_tail q n, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have ha : q.1 ^ (n + 1) ∈ Ico (0 : ℝ) 1 :=
    ⟨pow_nonneg q.2.1.le _, pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero _)⟩
  obtain ⟨hcast, hlo, hhi⟩ := PathLaws.Macdonald.qPochhammerInf_ofReal_bounds q ha
  rw [← Complex.ofReal_pow, hcast, Complex.norm_of_nonneg ((Real.exp_pos _).le.trans hlo)]
  exact hhi.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ha.1 (sub_nonneg.mpr q.2.2.le))))

/-- The reciprocal q-binomial series used in BCF `abgCorproof`, with the
uniform coefficient bound from `(q;q)_∞` used to exchange sum and expectation. -/
theorem qLaplace_qBinomial (q : QParameter) (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => x ^ n / qPochhammer q q.1 n) (qPochhammerInf q x)⁻¹ ∧
      ∀ n, ‖x ^ n / qPochhammer q q.1 n‖ ≤ ‖x‖ ^ n / ‖qPochhammerInf q q.1‖ := by
  obtain ⟨hc, hP⟩ := qPochhammer_q_lower q
  -- Specialize the q-binomial theorem at zero numerator parameter.
  have hfinite (n : ℕ) : qPochhammer q 0 n = 1 := by simp [qPochhammer]
  refine ⟨?_, fun n => ?_⟩
  · simpa only [PathLaws.Macdonald.qBinomialCoeff, hfinite, zero_mul, mul_zero,
      PathLaws.Macdonald.qPochhammerInf_zero, one_div, div_eq_mul_inv,
      one_mul, mul_comm] using PathLaws.Macdonald.hasSum_qBinomial q 0 x hx
  · rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) hc (hP n)

/-- The finite-prefix and geometric-tail estimate for the q-Pochhammer
ratio in BCF `pochbound`. A uniform gap for every denominator factor gives
polynomial growth from the prefix and an arbitrarily small rate in the tail. -/
theorem norm_qPochhammerInf_div_le (q : QParameter) (z w : ℂ) (d : ℝ)
    (hd : 0 < d) (hgap : ∀ k : ℕ, d ≤ ‖1 - w * (q.1 : ℂ) ^ k‖) (n : ℕ) :
    ‖qPochhammerInf q z / qPochhammerInf q w‖ ≤
      (1 + ‖z - w‖ / d) ^ n * Real.exp (‖z - w‖ / d * q.1 ^ n / (1 - q.1)) := by
  let Q : ℂ := q.1
  let b := ‖z - w‖ / d
  let f := fun k : ℕ => (1 - z * Q ^ k) / (1 - w * Q ^ k)
  have hb : 0 ≤ b := by positivity
  have hw := qPochhammerInf_ne_zero_of_factors q w fun k => norm_pos_iff.mp (hd.trans_le (hgap k))
  -- The denominator gap bounds the deviation of the factor ratio from one.
  have hfactor (k : ℕ) : ‖f k‖ ≤ 1 + b * q.1 ^ k := by
    have hne : 1 - w * Q ^ k ≠ 0 := norm_pos_iff.mp (hd.trans_le (hgap k))
    rw [show f k = 1 + (w - z) * Q ^ k / (1 - w * Q ^ k) by
      dsimp only [f]
      rw [add_div' _ _ _ hne]
      congr 1
      ring]
    apply (norm_add_le _ _).trans
    simp only [norm_one, norm_div, norm_mul, norm_pow, Q, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos q.2.1, norm_sub_rev w z, add_le_add_iff_left]
    rw [show b * q.1 ^ k = (‖z - w‖ * q.1 ^ k) / d by dsimp only [b]; ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg q.2.1.le _)) hd
      (hgap k)
  have hm (v : ℂ) := PathLaws.Macdonald.multipliable_qPochhammer q v
  have hp : HasProd f (qPochhammerInf q z / qPochhammerInf q w) :=
    (hm z).hasProd.div₀ (hm w).hasProd hw
  have hlim := (hp.tendsto_prod_nat.comp
    (show Filter.Tendsto (fun m : ℕ => n + m) Filter.atTop Filter.atTop by
      simpa only [Nat.add_comm n] using Filter.tendsto_add_atTop_nat n)).norm
  apply le_of_tendsto' hlim
  intro m
  rw [Function.comp_apply, norm_prod, Finset.prod_range_add]
  -- Bound the prefix by a power and exponentiate the sum of the tail deviations.
  have hpre : (∏ k ∈ Finset.range n, ‖f k‖) ≤ (1 + b) ^ n := by
    calc
      _ ≤ ∏ _k ∈ Finset.range n, (1 + b) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ =>
          (hfactor k).trans (add_le_add_right
            (mul_le_of_le_one_right hb (pow_le_one₀ q.2.1.le q.2.2.le)) 1)
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have htail : (∏ k ∈ Finset.range m, ‖f (n + k)‖) ≤
      Real.exp (b * q.1 ^ n / (1 - q.1)) := by
    let a := fun k : ℕ => (b * q.1 ^ n) * q.1 ^ k
    have ha (k : ℕ) : 0 ≤ a k :=
      mul_nonneg (mul_nonneg hb (pow_nonneg q.2.1.le _)) (pow_nonneg q.2.1.le _)
    have hs : Summable a := (summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left _
    calc
      _ ≤ ∏ k ∈ Finset.range m, (1 + a k) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => by
          simpa only [a, pow_add, mul_assoc] using hfactor (n + k)
      _ ≤ Real.exp (∑ k ∈ Finset.range m, a k) := Real.prod_one_add_le_exp_sum _ ha
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ ∑' k, a k := hs.sum_le_tsum _ (fun k _ => ha k)
          _ = _ := by
            simp only [a, tsum_mul_left, tsum_geometric_of_lt_one q.2.1.le q.2.2,
              div_eq_mul_inv]
  exact mul_le_mul hpre htail (by positivity) (by positivity)

private theorem qPochhammerInf_ratio_eq_inv (q : QParameter) (w : ℂ) (n : ℕ)
    (hw : ∀ k : ℕ, 1 - w * (q.1 : ℂ) ^ k ≠ 0) :
    qPochhammerInf q (w * (q.1 : ℂ) ^ n) / qPochhammerInf q w =
      (qPochhammer q w n)⁻¹ := by
  have hp : qPochhammer q w n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hw k
  apply (div_eq_iff (qPochhammerInf_ne_zero_of_factors q w hw)).mpr
  rw [← PathLaws.Macdonald.qPochhammer_mul_tail_arg q w n, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

private theorem qLaplace_exp_sum (Q γ w : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n, γ * (Q - 1) * (w * Q ^ k) = γ * (Q ^ n * w - w) := by
  simp only [← mul_assoc, ← Finset.mul_sum]
  calc
    _ = γ * w * ((∑ k ∈ Finset.range n, Q ^ k) * (Q - 1)) := by ring
    _ = _ := by rw [geom_sum_mul]; ring

/-- The product of the `f` factors in BCF `abgKernel` at zero drift
equals the numerator in `gwwprimeeqn` evaluated at `q^n`. -/
theorem qLaplace_abgKernel_product (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (w : ℂ) (n : ℕ) (hw : ∀ k : ℕ, 1 - w * (q.1 : ℂ) ^ k ≠ 0) :
    (∏ k ∈ Finset.range n,
      Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * (w * (q.1 : ℂ) ^ k)) /
        (1 - w * (q.1 : ℂ) ^ k) ^ (N + 1)) =
      Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) ^ n * w - w)) *
        (qPochhammerInf q (w * (q.1 : ℂ) ^ n) / qPochhammerInf q w) ^ (N + 1) := by
  -- Telescope the exponent and split the infinite product at its nth factor.
  rw [Finset.prod_div_distrib, ← Complex.exp_sum, qLaplace_exp_sum,
    qPochhammerInf_ratio_eq_inv q w n hw, inv_pow, ← div_eq_mul_inv]
  simp only [qPochhammer, Finset.prod_pow]

/-- The q-Laplace test in BCF `deteqn` takes values in `(0, 1]` for
negative parameter, since every factor of its denominator is at least one. -/
theorem qLaplaceTest_pos_le_one (N : ℕ) (q : QParameter) (ζ : Iio (0 : ℝ))
    (lam : QPartition N) :
    0 < qLaplaceTest N q ζ lam ∧ qLaplaceTest N q ζ lam ≤ 1 := by
  let x := ζ.1 * q.1 ^ lam.1 (Fin.last N)
  have hx : x < 0 := mul_neg_of_neg_of_pos ζ.2 (pow_pos q.2.1 _)
  let P : ℝ := ∏' k : ℕ, (1 - x * q.1 ^ k)
  have hm : Multipliable (fun k : ℕ => 1 - x * q.1 ^ k) := by
    apply multipliable_one_sub_of_summable
    simpa only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos q.2.1] using
      (summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left |x|
  have hP : 1 ≤ P := by
    simpa only [Finset.prod_empty] using hm.prod_le_tprod_of_nonneg (s := ∅) (by simp)
      (fun k _ => (le_sub_self_iff 1).mpr (mul_nonpos_of_nonpos_of_nonneg hx.le (pow_nonneg q.2.1.le _)))
  have hcast : qPochhammerInf q (x : ℂ) = (P : ℂ) := by
    have h := hm.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    simpa only [qPochhammerInf, Function.comp_apply, Complex.ofRealHom, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow] using h.tprod_eq
  change 0 < (qPochhammerInf q ((ζ.1 : ℂ) * (q.1 : ℂ) ^ lam.1 (Fin.last N)))⁻¹.re ∧
    (qPochhammerInf q ((ζ.1 : ℂ) * (q.1 : ℂ) ^ lam.1 (Fin.last N)))⁻¹.re ≤ 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hcast, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hP), inv_le_one_of_one_le₀ hP⟩

/-- The expectation in BCF `thmlaplaceeqn` is integrable for negative
parameter by the Plancherel probability law of Borodin–Corwin `ascmeasure`. -/
theorem integrable_qLaplaceTest
    (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ)) :
    Integrable (qLaplaceTest N q ζ) (qWhittakerLaw N q γ) := by
  let := (q_whittaker_plancherel_probability N q γ).2
  -- The countable partition carrier makes the bounded test measurable.
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun lam => by
    obtain ⟨hpos, hle⟩ := qLaplaceTest_pos_le_one N q ζ lam
    rwa [Real.norm_of_nonneg hpos.le]

private theorem mellinBarnesLine_bounds {R δ : ℝ} (hR : 1 / 2 < R) (hδ : 0 < δ)
    (t : ℝ) :
    let s := mellinBarnesLine R δ t
    1 / 2 ≤ s.1.re ∧ (s.1.re = R ∨ |s.1.im| ≤ δ) ∧
      s.1.re ≤ R ∧ (δ ≤ |s.1.im| ∨ (s.1.re = 1 / 2 ∧ |s.1.im| ≤ δ)) ∧
      |t| ≤ |s.1.im| + 3 ∧ ‖s.2‖ ≤ R + 2 * δ + 1 := by
  by_cases ht₀ : t < 0
  · simp only [mellinBarnesLine, ite_eq_left ht₀, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.add_im, Complex.mul_I_im,
      zero_add, Complex.norm_I, abs_of_neg (sub_neg.mpr (ht₀.trans hδ)), abs_of_neg ht₀]
    exact ⟨hR.le, Or.inl trivial, le_rfl, Or.inl (by linarith), by linarith, by linarith⟩
  by_cases ht₃ : t < 3
  · -- The finite detour is shared with the classical OCY contour.
    obtain ⟨⟨hre, hR', him⟩, hsegment, htangent⟩ :=
      bcf_ocy_detour_bounds hR.le hδ (show t ∈ Ico 0 3 from ⟨le_of_not_gt ht₀, ht₃⟩)
    exact ⟨hre, Or.inr him, hR', hsegment.imp id (fun h => ⟨h, him⟩),
      by rw [abs_of_nonneg (le_of_not_gt ht₀)]; linarith [abs_nonneg (mellinBarnesLine R δ t).1.im],
      htangent.trans (le_add_of_nonneg_right zero_le_one)⟩
  · have h₁ : ¬ t < 1 := by linarith
    have h₂ : ¬ t < 2 := by linarith
    have hn : 0 ≤ t - 3 + δ := by linarith
    simp only [mellinBarnesLine, ite_eq_right ht₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right ht₃, Complex.add_re,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.add_im,
      Complex.mul_I_im, zero_add, Complex.norm_I, abs_of_nonneg hn, abs_of_nonneg (le_of_not_gt ht₀)]
    exact ⟨hR.le, Or.inl trivial, le_rfl, Or.inl (by linarith), by linarith, by linarith⟩

/-- On the five segments of BCF `CaCsdef`, the real part is at least one
half. Each segment lies either on the line with real part `R` or in
the horizontal strip of half-width `δ`. -/
theorem mellinBarnesLine_position {R δ : ℝ} (hR : 1 / 2 < R) (hδ : 0 < δ)
    (t : ℝ) :
    let s := (mellinBarnesLine R δ t).1
    1 / 2 ≤ s.re ∧ (s.re = R ∨ |s.im| ≤ δ) :=
  ⟨(mellinBarnesLine_bounds hR hδ t).1, (mellinBarnesLine_bounds hR hδ t).2.1⟩

private theorem mellinBarnes_gamma_bound {R δ : ℝ} (hR : 1 / 2 < R) (hδ : 0 < δ)
    (t : ℝ) :
    let s := (mellinBarnesLine R δ t).1
    ‖Complex.Gamma (-s) * Complex.Gamma (1 + s)‖ ≤
      ((2 * Real.pi + δ⁻¹) * Real.exp (Real.pi * 3)) * Real.exp (-Real.pi * |t|) := by
  let s := (mellinBarnesLine R δ t).1
  let y := Real.pi * |s.im|
  let d := 2 * Real.pi * δ
  have hd : 0 < d := by positivity
  have hd₁ : 0 < 1 + d := by positivity
  have hscale : 0 < d / (2 * (1 + d)) := by positivity
  obtain ⟨_, _, _, hsegment, ht, _⟩ := mellinBarnesLine_bounds hR hδ t
  have him : |((Real.pi : ℂ) * s).im| = y := by
    simp only [Complex.im_ofReal_mul,
      abs_mul, abs_of_pos Real.pi_pos, y]
  -- On the tails and horizontal segments, the imaginary part bounds the sine.
  have hsin : d / (2 * (1 + d)) * Real.exp y ≤ ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
    rcases hsegment with hδs | ⟨hre, _⟩
    · have he : Real.exp (- (2 * y)) ≤ (1 + d)⁻¹ := by
        rw [Real.exp_neg]
        apply inv_anti₀ hd₁
        rw [add_comm 1 d, show 2 * y = 2 * Real.pi * |s.im| by dsimp [y]; ring]
        exact (Real.add_one_le_exp d).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hδs (by positivity : 0 ≤ 2 * Real.pi)))
      have hsinh := norm_sinh_im_le_norm_sin ((Real.pi : ℂ) * s)
      rw [him] at hsinh
      apply le_trans _ hsinh
      calc
        d / (2 * (1 + d)) * Real.exp y = ((1 - (1 + d)⁻¹) / 2) * Real.exp y := by
          field_simp [hd₁.ne']
          ring
        _ ≤ ((1 - Real.exp (-(2 * y))) / 2) * Real.exp y := by gcongr
        _ = Real.sinh y := by
          rw [Real.sinh_eq, sub_div, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
            one_mul, ← Real.exp_add, show -(2 * y) + y = -y by ring, sub_div]
    · -- The sine on the middle segment is a hyperbolic cosine.
      have hre' : ((Real.pi : ℂ) * s).re = Real.pi / 2 := by
        change s.re = 1 / 2 at hre
        simp only [Complex.re_ofReal_mul, hre]
        ring
      rw [Complex.sin_eq, hre', ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh]
      simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.cosh_pos _).le]
      rw [← Real.cosh_abs ((Real.pi : ℂ) * s).im, him, Real.cosh_eq]
      have hhalf : d / (2 * (1 + d)) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
      exact (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le).trans (by linarith [Real.exp_pos (-y)])
  dsimp only
  rw [← sub_neg_eq_add (1 : ℂ) s, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_neg]
  calc
    _ ≤ Real.pi / (d / (2 * (1 + d)) * Real.exp y) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hscale (Real.exp_pos _)) hsin
    _ = (2 * Real.pi + δ⁻¹) * Real.exp (-y) := by
      rw [Real.exp_neg]
      dsimp only [d]
      field_simp [Real.pi_ne_zero, hδ.ne', (Real.exp_pos y).ne']
      ring
    _ ≤ (2 * Real.pi + δ⁻¹) * Real.exp (Real.pi * 3 + (-Real.pi * |t|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
        dsimp only [y]
        linarith only [hm])
    _ = _ := by rw [Real.exp_add, mul_assoc]

private theorem measurable_mellinBarnesLine {X : Type*} [MeasurableSpace X]
    {R δ t : X → ℝ} (hR : Measurable R) (hδ : Measurable δ) (ht : Measurable t) :
    Measurable fun x => mellinBarnesLine (R x) (δ x) (t x) := by
  simp only [mellinBarnesLine]
  refine Measurable.ite (measurableSet_lt ht measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_lt ht measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_lt ht measurable_const) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_lt ht measurable_const) (by fun_prop) (by fun_prop)

/-- The parametrization and tangent of the contour in BCF `CwPredef`
are measurable. -/
theorem measurable_qLaplaceContour (a : ℝ) : Measurable (qLaplaceContour a) := by
  unfold qLaplaceContour
  have hc : Measurable fun r : ℝ =>
      if r < 0 then -(Real.cos (Real.pi / 8) : ℂ) else Real.cos (Real.pi / 8) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  fun_prop

private theorem measurable_qFredholmIntegrand {X : Type*} [MeasurableSpace X]
    (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a : ℝ) (R δ : ℝ → ℝ) {r r' t : X → ℝ}
    (hR : Measurable (R ∘ r)) (hδ : Measurable (δ ∘ r))
    (hr : Measurable r) (hr' : Measurable r') (ht : Measurable t) :
    Measurable fun x => qFredholmIntegrand N q γ ζ a R δ (r x) (r' x) (t x) := by
  have hw := (measurable_qLaplaceContour a).comp hr
  have hw' := (measurable_qLaplaceContour a).comp hr'
  have hs := measurable_mellinBarnesLine hR hδ ht
  have hP := (continuous_qPochhammerInf q).measurable
  simp only [qFredholmIntegrand, ← sub_neg_eq_add (1 : ℂ), Complex.Gamma_mul_Gamma_one_sub]
  fun_prop

/-- The kernel in BCF `fredexpbound` is jointly measurable in its two
parameters when the contour parameters are measurable. -/
theorem measurable_qFredholmKernel (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (ζ : Iio (0 : ℝ)) (a : ℝ) (R δ : ℝ → ℝ) (hR : Measurable R) (hδ : Measurable δ)
    (h : ∀ r r', Integrable (qFredholmIntegrand N q γ ζ a R δ r r')) :
    Measurable fun p : ℝ × ℝ => qFredholmKernel N q γ ζ a R δ h p.1 p.2 := by
  have hr : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1) := measurable_fst.comp measurable_fst
  have hi := measurable_qFredholmIntegrand N q γ ζ a R δ (hR.comp hr) (hδ.comp hr)
    hr (measurable_snd.comp measurable_fst) measurable_snd
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

/-- The bound in BCF `gammabound` after including the Cauchy denominator
and both contour tangents. The resulting inner integral is absolutely integrable. -/
theorem qFredholmIntegrand_bound (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (ζ : Iio (0 : ℝ)) (a : ℝ) (R δ : ℝ → ℝ) (r r' : ℝ)
    (hR : 1 / 2 < R r) (hδ : 0 < δ r) (A d : ℝ) (hA : 0 ≤ A) (hd : 0 < d)
    (b : ℝ)
    (hbound : ∀ t : ℝ, let s := (mellinBarnesLine (R r) (δ r) t).1
      let w := (qLaplaceContour a r).1
      let z := Complex.exp ((Real.log q.1 : ℂ) * s) * w
      (z - w).re ≤ -b ∧ d ≤ ‖z - (qLaplaceContour a r').1‖ ∧
      ‖qPochhammerInf q z / qPochhammerInf q w‖ ≤ A) :
    let C := ((2 * Real.pi + (δ r)⁻¹) * Real.exp (|Real.log (-ζ.1)| * R r) *
      A ^ (N + 1) * (R r + 2 * δ r + 1)) *
      (Real.exp (-γ.1 * b) * ‖(qLaplaceContour a r).2‖ *
        (Real.exp (Real.pi * 3) / (d * (2 * Real.pi) ^ 2)))
    Integrable (qFredholmIntegrand N q γ ζ a R δ r r') ∧
      ‖∫ t, qFredholmIntegrand N q γ ζ a R δ r r' t‖ ≤
        C * (2 / Real.pi) ∧
      ∀ t : ℝ, ‖qFredholmIntegrand N q γ ζ a R δ r r' t‖ ≤ C * Real.exp (-Real.pi * |t|) := by
  intro C
  have hΓ := integrable_exp_neg_mul_abs Real.pi Real.pi_pos
  have hi : Integrable (fun t : ℝ => C * Real.exp (-Real.pi * |t|)) := hΓ.const_mul _
  have hf (t : ℝ) : ‖qFredholmIntegrand N q γ ζ a R δ r r' t‖ ≤ C * Real.exp (-Real.pi * |t|) := by
    let s := mellinBarnesLine (R r) (δ r) t
    let w := qLaplaceContour a r
    let z := Complex.exp ((Real.log q.1 : ℂ) * s.1) * w.1
    obtain ⟨hdecay, hsep, hpoch⟩ := hbound t
    obtain ⟨hs, _, hsR, _, _, hsJ⟩ := mellinBarnesLine_bounds hR hδ t
    have hζ : ‖Complex.exp ((Real.log (-ζ.1) : ℂ) * s.1)‖ ≤
        Real.exp (|Real.log (-ζ.1)| * R r) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs)).trans
        (mul_le_mul_of_nonneg_left hsR (abs_nonneg _)))
    have hexp : ‖Complex.exp ((γ.1 : ℂ) * (z - w.1))‖ ≤ Real.exp (-γ.1 * b) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_le_exp, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hdecay γ.2.le
    have hD : 0 < (2 * Real.pi) ^ 2 := by positivity
    have hΓt := mellinBarnes_gamma_bound hR hδ t
    dsimp only at hΓt
    rw [norm_mul] at hΓt
    change ‖Complex.Gamma (-s.1) * Complex.Gamma (1 + s.1) *
      Complex.exp ((Real.log (-ζ.1) : ℂ) * s.1) * Complex.exp ((γ.1 : ℂ) * (z - w.1)) /
      (z - (qLaplaceContour a r').1) *
      (qPochhammerInf q z / qPochhammerInf q w.1) ^ (N + 1) * s.2 * w.2 /
      (2 * (Real.pi : ℂ) * Complex.I) ^ 2‖ ≤ _
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hpoch ⊢
    calc
      _ ≤ ((2 * Real.pi + (δ r)⁻¹) * Real.exp (Real.pi * 3) * Real.exp (-Real.pi * |t|) *
          Real.exp (|Real.log (-ζ.1)| * R r) * Real.exp (-γ.1 * b) / d *
          A ^ (N + 1) * (R r + 2 * δ r + 1) * ‖w.2‖) / (2 * Real.pi) ^ 2 := by gcongr
      _ = _ := by dsimp only [C]; ring
  have hfmeas := measurable_qFredholmIntegrand N q γ ζ a R δ
    measurable_const measurable_const (measurable_const (a := r))
    (measurable_const (a := r')) measurable_id
  refine ⟨hi.mono' hfmeas.aestronglyMeasurable (.of_forall hf), ?_, hf⟩
  have hmass : (∫ t : ℝ, Real.exp (-Real.pi * |t|)) = 2 / Real.pi := by
    rw [integral_comp_abs (f := fun t => Real.exp (-Real.pi * t)),
      integral_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos)]
    simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, inv_neg, neg_mul_neg, one_mul]
  rw [← hmass, ← integral_const_mul]
  exact norm_integral_le_of_norm_le hi (.of_forall hf)

/-- BCF `gammabound` and `almostthere`: the logarithmic contour width,
reciprocal strip width and polynomial factors fit any positive exponential rate. -/
theorem mellinBarnes_row_growth (L E B v c : ℝ) (hL : 0 < L) (hE : 0 < E)
    (hB : 0 ≤ B) (hc : 0 < c) (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x →
      let R := 1 + Real.log (1 + 2 * x / E) / L
      let δ := E / ((1 + L) * (1 + x))
      (2 * Real.pi + δ⁻¹) * Real.exp (v * R) * (1 + B * x) ^ m * (R + 2 * δ + 1) ≤
        M * Real.exp (c * x) := by
  let P := max 1 (max B (2 / E))
  let n := ⌈v / L⌉₊
  let k := m + n + 2
  let u := c / k
  have hP : 0 ≤ P := zero_le_one.trans (le_max_left ..)
  have hk : (0 : ℝ) < k := by dsimp only [k]; positivity
  have hu : 0 < u := div_pos hc hk
  let D := 2 * Real.pi + (1 + L) / E
  let J := 2 + L⁻¹ + 2 * E
  refine ⟨D * Real.exp v * J * (1 + P / u) ^ k, by positivity, fun x hx => ?_⟩
  let y := 1 + P * x
  have hy : 1 ≤ y := le_add_of_nonneg_right (mul_nonneg hP hx)
  have hRarg : 1 ≤ 1 + 2 * x / E := le_add_of_nonneg_right (by positivity)
  have hle {a : ℝ} (ha : a ≤ P) : 1 + a * x ≤ y :=
    add_le_add_right (mul_le_mul_of_nonneg_right ha hx) _
  have hRx : 1 + 2 * x / E ≤ y := by
    rw [mul_div_right_comm]
    exact hle ((le_max_right B (2 / E)).trans (le_max_right 1 _))
  have hlog := Real.log_le_log (zero_lt_one.trans_le hRarg) hRx
  let R := 1 + Real.log (1 + 2 * x / E) / L
  let δ := E / ((1 + L) * (1 + x))
  have hδpos : 0 < δ := by dsimp only [δ]; positivity
  have hδ : δ ≤ E := div_le_self hE.le (by nlinarith)
  have hD : 2 * Real.pi + δ⁻¹ ≤ D * y := by
    dsimp only [δ, D]
    rw [inv_div, mul_div_right_comm, add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) hy)
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hle (le_max_left 1 _)) (by positivity))
  have hJ : R + 2 * δ + 1 ≤ J * y := by
    have hR := div_le_div_of_nonneg_right (hlog.trans (Real.log_le_self (zero_le_one.trans hy))) hL.le
    have hE' := le_mul_of_one_le_right hE.le hy
    rw [show y / L = L⁻¹ * y by rw [div_eq_inv_mul]] at hR
    dsimp only [R, J]
    linarith only [hR, hδ, hE', hy, show (2 + L⁻¹ + 2 * E) * y = 2 * y + L⁻¹ * y + 2 * (E * y) by ring]
  have hpow : Real.exp (v * R) ≤ Real.exp v * y ^ n := by
    -- Expand the logarithm of the positive power before comparing exponents.
    rw [← Real.exp_log (zero_lt_one.trans_le hy), ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [R]
    calc
      _ = v + v / L * Real.log (1 + 2 * x / E) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul (Nat.le_ceil (v / L)) hlog
        (Real.log_nonneg hRarg) (by positivity)) _
  have hyexp : y ≤ (1 + P / u) * Real.exp (u * x) := by
    have he := Real.add_one_le_exp (u * x)
    have heu : (P / u) * u = P := div_mul_cancel₀ P hu.ne'
    calc
      y ≤ (1 + P / u) * (u * x + 1) := by
        dsimp only [y]
        rw [add_mul, one_mul, mul_add (P / u), ← mul_assoc (P / u) u, heu]
        linarith only [mul_nonneg hu.le hx, div_nonneg hP hu.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hyB := hle ((le_max_left B (2 / E)).trans (le_max_right 1 _))
  change (2 * Real.pi + δ⁻¹) * Real.exp (v * R) * (1 + B * x) ^ m *
    (R + 2 * δ + 1) ≤ _
  have hR₀ : 0 ≤ R := zero_le_one.trans
    (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hRarg) hL.le))
  calc
    _ ≤ D * y * (Real.exp v * y ^ n) * y ^ m * (J * y) := by gcongr
    _ = D * Real.exp v * J * y ^ k := by dsimp only [k]; rw [pow_add, pow_add, pow_two]; ring
    _ ≤ D * Real.exp v * J * ((1 + P / u) * Real.exp (u * x)) ^ k := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc (k : ℝ) u, show (k : ℝ) * u = c by
        dsimp only [u]; rw [mul_comm, div_mul_cancel₀ c hk.ne']]
      ring

open PathLaws.Macdonald MvPolynomial in
/-- The degree-by-degree form of the difference-operator calculation in BCF
`tag8` and `prop5`. At `t = 0`, each iteration on the Plancherel Cauchy
coefficients marks the last part by a power of `q`, as in BCF `mukdef`
and Borodin–Corwin `prop8tzero`. -/
theorem qWhittaker_plancherel_difference_degree (N d : ℕ) (q : QParameter) (γ : ℂ) :
    ∃ F : ℕ → MvPolynomial (Fin (N + 1)) ℂ,
      (∀ z, eval z (F 0) = (γ * (∑ j, z j)) ^ d / (d.factorial : ℂ)) ∧
      (∀ k, macdonaldDifferenceNumerator N q zeroT 1 (F k) =
        macdonaldDifferenceDenominator N * F (k + 1)) ∧
      ∀ k z, eval z (F k) = ∑ lam ∈ partitionsOfSize N d,
        qWhittakerP N q lam z * qWhittakerPlancherelCoeff N q γ lam *
          (q.1 : ℂ) ^ (k * lam.1 (Fin.last N)) := by
  classical
  let b := fun lam : QPartition N => (q.1 : ℂ) ^ lam.1 (Fin.last N)
  let c := qWhittakerPlancherelCoeff N q γ
  let P := macdonaldPPoly N q zeroT
  let F := fun k : ℕ => ∑ lam ∈ partitionsOfSize N d, C (c lam * b lam ^ k) * P lam
  -- At order one, the zero-parameter eigenvalue involves just the last coordinate.
  have hdiag (lam : QPartition N) : macdonaldDifferenceEigenvalue N q zeroT 1 lam = b lam := by
    simpa only [Finset.sum_range_one, Nat.sub_zero, Fin.last, b] using
      eigenvalue_zeroT N q 1 (by omega) lam
  have heval (k : ℕ) (z : Fin (N + 1) → ℂ) :
      eval z (F k) = ∑ lam ∈ partitionsOfSize N d,
        qWhittakerP N q lam z * c lam * (q.1 : ℂ) ^ (k * lam.1 (Fin.last N)) := by
    simp only [F, map_sum, map_mul, eval_C, P, eval_macdonaldPPoly_zero]
    exact Finset.sum_congr rfl fun lam _ => by
      dsimp only [b]
      rw [← pow_mul, Nat.mul_comm (lam.1 (Fin.last N)) k]
      ring
  refine ⟨F, fun z => ?_, fun k => ?_, heval⟩
  · -- The unweighted degree is the one given by the Plancherel Cauchy identity.
    simpa only [heval, zero_mul, pow_zero, mul_one, c] using
      qWhittaker_plancherel_cauchy_degree N d q γ z
  · -- Apply the cleared operator termwise and multiply each coefficient by its eigenvalue.
    have hlin : macdonaldDifferenceNumerator N q zeroT 1 (F k) =
        ∑ lam ∈ partitionsOfSize N d,
          C (c lam * b lam ^ k) * macdonaldDifferenceNumerator N q zeroT 1 (P lam) := by
      simp only [macdonaldDifferenceNumerator, F, map_sum, map_mul, bind₁_C_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun I _ => by ring
    rw [hlin]
    simp only [F, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro lam _
    have he := (macdonaldPPoly_monic_eigen N q zeroT lam).2 0
    change macdonaldDifferenceNumerator N q zeroT 1 (P lam) =
      macdonaldDifferenceDenominator N * (macdonaldDifferenceEigenvalue N q zeroT 1 lam • P lam) at he
    rw [he, hdiag, smul_eq_C_mul, pow_succ]
    simp only [map_mul]
    ring

open PathLaws.Macdonald MvPolynomial in
private theorem norm_qWhittakerP_le (N : ℕ) (q : QParameter) (lam : QPartition N)
    (z : Fin (N + 1) → ℂ) (R : ℝ) (hR : ∀ i, ‖z i‖ ≤ R) :
    ‖qWhittakerP N q lam z‖ ≤ (qWhittakerP N q lam (fun _ => (R : ℂ))).re := by
  classical
  rw [← eval_macdonaldPPoly_zero, ← eval_macdonaldPPoly_zero, eval_eq, eval_eq, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  obtain ⟨c, hc, heq⟩ := macdonaldPPoly_coeff_nonneg N q zeroT lam a
  rw [heq, norm_mul, norm_prod, Complex.norm_of_nonneg hc]
  simp only [norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hR i) _)) hc

open PathLaws.Macdonald in
/-- The Plancherel degree majorant in Borodin–Corwin `tag8`, using positivity
of tableau coefficients and the Cauchy identity at a constant alphabet. -/
theorem norm_plancherel_degree_le (N d k : ℕ) (q : QParameter) (γ : PositiveTime)
    (z : Fin (N + 1) → ℂ) (R : ℝ) (hR : ∀ i, ‖z i‖ ≤ R) :
    ‖∑ lam ∈ partitionsOfSize N d, qWhittakerP N q lam z *
        qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam * (q.1 : ℂ) ^ (k * lam.1 (Fin.last N))‖ ≤
      (γ.1 * (∑ _ : Fin (N + 1), R)) ^ d / (d.factorial : ℝ) := by
  classical
  have hc := congrArg Complex.re
    (qWhittaker_plancherel_cauchy_degree N d q (γ.1 : ℂ) (fun _ => (R : ℂ)))
  simp only [Complex.re_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re] at hc
  rw [← hc]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam _ => ?_)
  obtain ⟨c, hc₀, hc⟩ := qWhittaker_plancherel_coeff_nonneg N q ⟨γ.1, γ.2.le⟩ lam
  change qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam = (c : ℂ) at hc
  rw [hc, norm_mul, norm_mul, Complex.norm_of_nonneg hc₀, ← Complex.ofReal_pow,
    Complex.norm_of_nonneg (pow_nonneg q.2.1.le _), Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ q.2.1.le q.2.2.le)).trans
    (mul_le_mul_of_nonneg_right (norm_qWhittakerP_le N q lam z R hR) hc₀)

end
end KPZErgodicity.GridTail
end
