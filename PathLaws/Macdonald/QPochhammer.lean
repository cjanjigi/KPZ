module

public import PathLaws.Polymer.OCY.QWhittakerLimitDefs
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Filter Set KPZErgodicity.GridTail
open scoped BigOperators Topology

namespace PathLaws.Macdonald

noncomputable section
private theorem summable_qPochhammer_deviations (q : QParameter) (a : ℂ) :
    Summable (fun k : ℕ => ‖-(a * (q.1 : ℂ) ^ k)‖) := by
  simpa only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos q.2.1] using
    (summable_geometric_of_lt_one q.2.1.le q.2.2).mul_left ‖a‖

private theorem multipliable_qPochhammer (q : QParameter) (a : ℂ) :
    Multipliable (fun k : ℕ => 1 - a * (q.1 : ℂ) ^ k) := by
  -- The deviations of the factors from one form a summable geometric series.
  simpa only [sub_eq_add_neg] using
    multipliable_one_add_of_summable (summable_qPochhammer_deviations q a)

/-- The product in Borodin–Corwin `qSec` exists for `0 < q < 1`, including when a
factor is zero. The partial products are taken in their natural order. -/
theorem tendsto_qPochhammer (q : QParameter) (a : ℂ) :
    Tendsto (qPochhammer q a) atTop (𝓝 (qPochhammerInf q a)) :=
  (multipliable_qPochhammer q a).hasProd.tendsto_prod_nat

/-- Splitting off the first `d` factors of the q-Pochhammer symbol in `qSec`
leaves the same infinite product with the argument multiplied by `q ^ d`. -/
theorem qPochhammer_mul_tail_arg (q : QParameter) (a : ℂ) (d : ℕ) :
    qPochhammer q a d * qPochhammerInf q (a * (q.1 : ℂ) ^ d) = qPochhammerInf q a := by
  let f : ℕ → ℂ := fun k => 1 - a * (q.1 : ℂ) ^ k
  have hfactor (k : ℕ) : f (k + d) = 1 - (a * (q.1 : ℂ) ^ d) * (q.1 : ℂ) ^ k := by
    simp only [f, add_comm k d, pow_add, mul_assoc]
  have htail : Multipliable (fun k => f (k + d)) :=
    (multipliable_congr hfactor).mpr (multipliable_qPochhammer q (a * (q.1 : ℂ) ^ d))
  simpa only [hfactor, qPochhammer, qPochhammerInf] using htail.prod_mul_tprod_nat_mul'

/-- Split `(q;q)∞` after `d` factors; `(q;q)ₙ` is the numerator of the
q-factorial in Borodin–Corwin `qSec`. -/
theorem qPochhammer_mul_tail (q : QParameter) (d : ℕ) :
    qPochhammer q q.1 d * qPochhammerInf q ((q.1 : ℂ) ^ (d + 1)) =
      qPochhammerInf q q.1 := by
  simpa only [pow_succ'] using qPochhammer_mul_tail_arg q q.1 d

/-- The real product bounds support Borodin–Corwin `Qlemma`, Step 1: summing the
quadratic logarithmic remainder controls the error beyond the geometric first-order term. -/
theorem qPochhammerInf_ofReal_bounds (q : QParameter) {a : ℝ} (ha : a ∈ Ico 0 1) :
    let r := (qPochhammerInf q (a : ℂ)).re
    qPochhammerInf q (a : ℂ) = (r : ℂ) ∧
      Real.exp (-(a / (1 - q.1) / (1 - a))) ≤ r ∧ r ≤ Real.exp (-(a / (1 - q.1))) := by
  let b : ℕ → ℝ := fun k => a * q.1 ^ k
  have hb (k : ℕ) : 0 ≤ b k := mul_nonneg ha.1 (pow_nonneg q.2.1.le _)
  have hba (k : ℕ) : b k ≤ a :=
    mul_le_of_le_one_right ha.1 (pow_le_one₀ q.2.1.le q.2.2.le)
  have hpos (k : ℕ) : 0 < 1 - b k := sub_pos.mpr ((hba k).trans_lt ha.2)
  have hb_sum : HasSum b (a / (1 - q.1)) := by
    simpa only [b, div_eq_mul_inv] using (hasSum_geometric_of_lt_one q.2.1.le q.2.2).mul_left a
  -- Take the real logarithm of every positive factor.
  have hs := Real.summable_log_one_add_of_summable hb_sum.summable.neg
  have hlogs : Summable (fun k => Real.log (1 - b k)) := by simpa only [sub_eq_add_neg] using hs
  have hp := (Real.hasProd_of_hasSum_log hpos hlogs.hasSum).map
    (Complex.ofRealHom : ℝ →+* ℂ) Complex.continuous_ofReal
  change HasProd (fun k => ((1 - b k : ℝ) : ℂ))
    (Real.exp (∑' k, Real.log (1 - b k)) : ℂ) at hp
  have hprod : qPochhammerInf q (a : ℂ) = (Real.exp (∑' k, Real.log (1 - b k)) : ℂ) := by
    simpa only [qPochhammerInf, Complex.ofReal_sub, Complex.ofReal_one,
      b, Complex.ofReal_mul, Complex.ofReal_pow] using hp.tprod_eq
  simp only [hprod, Complex.ofReal_re, true_and]
  -- Compare the sum of logarithms with the geometric series on both sides.
  have hupper (k : ℕ) : Real.log (1 - b k) ≤ -b k := by
    simpa only [sub_sub_cancel_left] using Real.log_le_sub_one_of_pos (hpos k)
  -- Sum the quadratic remainder, with geometric ratio q², before weakening it.
  have hquad : HasSum (fun k : ℕ => (b k)^2 / (1 - a))
      (a^2 / (1 - q.1^2) / (1 - a)) := by
    have hq := (hasSum_geometric_of_lt_one (sq_nonneg q.1)
      (sq_lt_one_iff₀ q.2.1.le |>.2 q.2.2)).mul_left (a^2)
    simpa only [b, mul_pow, ← pow_mul, mul_comm 2, div_eq_mul_inv] using hq.div_const (1 - a)
  have hrem (k : ℕ) : 0 ≤ -b k - Real.log (1 - b k) ∧
      -b k - Real.log (1 - b k) ≤ (b k)^2 / (1 - a) := by
    constructor
    · linarith [hupper k]
    · have hr := Real.one_sub_inv_le_log_of_pos (hpos k)
      have hd : 0 < 1 - a := sub_pos.mpr ha.2
      have hcomp : (b k)^2 / (1 - b k) ≤ (b k)^2 / (1 - a) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hd (sub_le_sub_left (hba k) 1)
      have heq : -b k - (1 - (1 - b k)⁻¹) = (b k)^2 / (1 - b k) := by
        field_simp [(hpos k).ne']; ring
      linarith
  have hrem_sum := (hb_sum.neg.summable.sub hlogs).tsum_le_tsum
    (fun k => (hrem k).2) hquad.summable
  have hlinear := (hb_sum.mul_left a).div_const (1 - a)
  have hquad_le := hquad.summable.tsum_le_tsum (fun k =>
    div_le_div_of_nonneg_right (by nlinarith [hb k, hba k]) (sub_nonneg.mpr ha.2.le))
    hlinear.summable
  rw [hquad.tsum_eq, hlinear.tsum_eq] at hquad_le
  rw [Summable.tsum_sub hb_sum.neg.summable hlogs, hb_sum.neg.tsum_eq, hquad.tsum_eq] at hrem_sum
  have hlow : -(a / (1 - q.1) / (1 - a)) ≤ ∑' k, Real.log (1 - b k) := by
    have hd : 0 < 1 - a := sub_pos.mpr ha.2
    have heq : -(a / (1 - q.1) / (1 - a)) =
        -(a / (1 - q.1)) - (a * (a / (1 - q.1))) / (1 - a) := by
      field_simp [ne_of_gt hd]; ring
    rw [heq]
    linarith
  have hup : (∑' k, Real.log (1 - b k)) ≤ -(a / (1 - q.1)) := by
    simpa only [hb_sum.neg.tsum_eq] using (hlogs.tsum_le_tsum hupper hb_sum.neg.summable)
  exact ⟨Real.exp_le_exp.mpr hlow, Real.exp_le_exp.mpr hup⟩

/-- The product at zero in Borodin–Corwin `qSec`. -/
theorem qPochhammerInf_zero (q : QParameter) : qPochhammerInf q 0 = 1 := by
  simp [qPochhammerInf]

/-- The product in Borodin–Corwin `qSec` is nonzero in the open unit disk. -/
theorem qPochhammerInf_ne_zero (q : QParameter) {a : ℂ} (ha : ‖a‖ < 1) :
    qPochhammerInf q a ≠ 0 := by
  -- Every factor is nonzero and its deviations from one are summable.
  apply tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(a * (q.1 : ℂ) ^ k))
  · intro k
    have hk : ‖a * (q.1 : ℂ) ^ k‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ q.2.1.le q.2.2.le)).trans_lt ha
    have hne : a * (q.1 : ℂ) ^ k ≠ 1 := by
      intro h
      simp [h] at hk
    simpa only [← sub_eq_add_neg, sub_ne_zero] using hne.symm
  · exact summable_qPochhammer_deviations q a

end
end PathLaws.Macdonald
