module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour

@[expose] public section

section
open Complex Filter MeasureTheory Set
open scoped BigOperators Topology
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

private abbrev φ : ℝ := Real.pi / 8

private theorem φ_pos : 0 < φ := by unfold φ; positivity

private theorem φ_lt_half_pi : φ < Real.pi / 2 := by
  unfold φ
  linarith [Real.pi_pos]

private theorem cos_φ_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
  ⟨by linarith [Real.pi_pos, φ_pos], φ_lt_half_pi⟩

private theorem tan_φ_pos : 0 < Real.tan φ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two φ_pos φ_lt_half_pi

private def sectorPoint (a r θ : ℝ) : ℂ :=
  (a : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)

private def sectorMargin (z : ℂ) : ℝ := z.re * Real.tan φ - |z.im|

private theorem sectorMargin_sub_le (u v : ℂ) :
    sectorMargin u - sectorMargin v ≤ (1 + Real.tan φ) * ‖u - v‖ := by
  have hre : u.re - v.re ≤ ‖u - v‖ := by
    rw [← Complex.sub_re]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have him : |v.im| - |u.im| ≤ ‖u - v‖ := by
    simpa only [Complex.sub_im, norm_sub_rev u v] using
      (abs_sub_abs_le_abs_sub v.im u.im).trans (Complex.abs_im_le_norm (v - u))
  have ht := mul_le_mul_of_nonneg_right hre tan_φ_pos.le
  dsimp only [sectorMargin]
  linarith only [ht, him]

private theorem sectorMargin_scale (q : QParameter) (z : ℂ) :
    sectorMargin ((q.1 : ℂ) * z) = q.1 * sectorMargin z := by
  simp only [sectorMargin, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
    abs_of_pos q.2.1]
  ring

private theorem norm_sectorPoint_sub (a r θ : ℝ) :
    ‖sectorPoint a r θ - (a : ℂ)‖ = |r| := by
  simp [sectorPoint, Complex.norm_exp, Complex.mul_re, Complex.norm_real]

private theorem sectorPoint_components (a r θ : ℝ) :
    (sectorPoint a r θ).re = a + r * Real.cos θ ∧
      (sectorPoint a r θ).im = r * Real.sin θ := by
  rw [sectorPoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    add_zero, zero_add, and_self]

private theorem sectorPoint_re_lower (a r θ : ℝ) (hr : 0 ≤ r) (hθ : |θ| ≤ φ) :
    a + r * Real.cos φ ≤ (sectorPoint a r θ).re := by
  rw [(sectorPoint_components ..).1]
  apply add_le_add_right (mul_le_mul_of_nonneg_left _ hr)
  rw [← Real.cos_abs θ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [φ_lt_half_pi, Real.pi_pos]) hθ

private theorem sectorPoint_margin (a r θ : ℝ) (hr : 0 ≤ r) (hθ : |θ| ≤ φ) :
    a * Real.tan φ ≤ sectorMargin (sectorPoint a r θ) := by
  have hcos : 0 < Real.cos |θ| :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, abs_nonneg θ], hθ.trans_lt φ_lt_half_pi⟩
  have hsin : |Real.sin θ| ≤ Real.tan φ * Real.cos θ := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hθ.trans (by linarith [φ_lt_half_pi, Real.pi_pos])),
      ← Real.cos_abs θ, ← div_le_iff₀ hcos, ← Real.tan_eq_sin_div_cos]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, abs_nonneg θ], hθ.trans_lt φ_lt_half_pi⟩
      ⟨by linarith [Real.pi_pos, φ_pos], φ_lt_half_pi⟩ hθ
  rw [sectorMargin, (sectorPoint_components ..).1, (sectorPoint_components ..).2, abs_mul,
    abs_of_nonneg hr]
  nlinarith only [mul_le_mul_of_nonneg_left hsin hr]

private theorem ray_eq_sectorPoint (a t : ℝ) :
    (qLaplaceContour a t).1 = sectorPoint a |t| (if t < 0 then φ else -φ) := by
  apply Complex.ext
  · rw [(sectorPoint_components ..).1]
    by_cases ht : t < 0 <;> simp [qLaplaceContour, ht, φ, mul_comm]
  · rw [(sectorPoint_components ..).2]
    rcases lt_or_ge t 0 with ht | ht
    · simp [qLaplaceContour, ht, φ, abs_of_neg ht, mul_comm]
    · simp [qLaplaceContour, not_lt.mpr ht, φ, abs_of_nonneg ht, mul_comm]

private theorem ray_margin (a t : ℝ) : sectorMargin (qLaplaceContour a t).1 = a * Real.tan φ := by
  have hs : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi φ_pos (by linarith [φ_lt_half_pi, Real.pi_pos])
  simp only [qLaplaceContour, sectorMargin, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero, Complex.sub_im, Complex.mul_I_im, zero_sub]
  rw [abs_neg, abs_mul, abs_of_pos hs, Real.tan_eq_sin_div_cos]
  have hcos : Real.cos (Real.pi / 8) ≠ 0 := cos_φ_pos.ne'
  field_simp [hcos]
  ring

private theorem sectorPoint_norm_upper (a r θ : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) :
    ‖sectorPoint a r θ‖ ≤ 1 + r := by
  calc
    _ ≤ ‖sectorPoint a r θ - (a : ℂ)‖ + ‖(a : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by
      rw [norm_sectorPoint_sub, abs_of_nonneg hr, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
      linarith [ha.2]

private def sliceChart (a R : ℝ) (cap : Bool) (t : ℝ) : ℂ × ℂ :=
  if cap then
    (sectorPoint a R t, ((R : ℂ) * Complex.exp ((t : ℂ) * I)) * I)
  else qLaplaceContour a t

private def sliceDomain (R : ℝ) (cap : Bool) : Set ℝ :=
  if cap then Icc (-φ) φ else Icc (-R) R

private def sliceRadius (R : ℝ) (cap : Bool) (t : ℝ) : ℝ :=
  if cap then R else |t|

private theorem sliceChart_geometry (a R : ℝ) (cap : Bool) (t : ℝ)
    (hR : 0 ≤ R) (ht : t ∈ sliceDomain R cap) :
    let z := sliceChart a R cap t
    let r := sliceRadius R cap t
    0 ≤ r ∧ r ≤ R ∧ ‖z.1 - (a : ℂ)‖ = r ∧
      a + r * Real.cos φ ≤ z.1.re ∧ a * Real.tan φ ≤ sectorMargin z.1 ∧
      ‖z.2‖ ≤ 2 + r := by
  cases cap
  · have ht' : |t| ≤ R := abs_le.mpr (show t ∈ Icc (-R) R from ht)
    have hθ : |(if t < 0 then φ else -φ)| ≤ φ := by
      split <;> simp [abs_of_pos φ_pos]
    simpa only [sliceChart, sliceRadius, Bool.false_eq_true, ite_false] using
      And.intro (abs_nonneg t) ⟨ht', by rw [ray_eq_sectorPoint, norm_sectorPoint_sub, abs_abs],
        by rw [ray_eq_sectorPoint]; exact sectorPoint_re_lower _ _ _ (abs_nonneg _) hθ,
        (ray_margin a t).ge,
        (qLaplaceContour_tangent_bound a t).trans (le_add_of_nonneg_right (abs_nonneg t))⟩
  · have hθ : |t| ≤ φ := abs_le.mpr (show t ∈ Icc (-φ) φ from ht)
    simp only [sliceChart, sliceRadius, ite_true]
    refine ⟨hR, le_rfl, (norm_sectorPoint_sub ..).trans (abs_of_nonneg hR),
      sectorPoint_re_lower _ _ _ hR hθ, sectorPoint_margin _ _ _ hR hθ, ?_⟩
    simp [Complex.norm_real, Complex.norm_exp, Complex.mul_re, abs_of_nonneg hR]

/-- The shifted later chart stays separated from each earlier chart in BCF
`vertLines`, including the circular arc closing a truncated V. -/
private theorem vertLines_slice_pair_gap (q : QParameter) (a b : Ioo (0 : ℝ) 1)
    (hab : a.1 < q.1 * b.1) (R : ℝ) (hR : 2 / (1 - q.1) ≤ R)
    (cap cap' : Bool) (t t' : ℝ) (ht : t ∈ sliceDomain R cap) (ht' : t' ∈ sliceDomain R cap') :
    min 1 ((q.1 * b.1 - a.1) * Real.tan φ / (1 + Real.tan φ)) ≤
      ‖(sliceChart a.1 R cap t).1 - (q.1 : ℂ) * (sliceChart b.1 R cap' t').1‖ := by
  have hq := sub_pos.mpr q.2.2
  have hR0 := (div_pos (by norm_num : (0 : ℝ) < 2) hq).le.trans hR
  let z := (sliceChart b.1 R cap' t').1
  have hg := sliceChart_geometry b.1 R cap' t' hR0 ht'
  cases cap
  · simp only [sliceChart, Bool.false_eq_true, ite_false]
    have hm := sectorMargin_sub_le ((q.1 : ℂ) * z) (qLaplaceContour a.1 t).1
    rw [ray_margin, sectorMargin_scale, norm_sub_rev] at hm
    have hqg : q.1 * (b.1 * Real.tan φ) ≤ q.1 * sectorMargin z :=
      mul_le_mul_of_nonneg_left hg.2.2.2.2.1 q.2.1.le
    change min 1 _ ≤ ‖(qLaplaceContour a.1 t).1 - (q.1 : ℂ) * z‖
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity [tan_φ_pos] : 0 < 1 + Real.tan φ)).mpr
    nlinarith only [hm, hqg]
  · let w := sectorPoint a.1 R t
    change _ ≤ ‖w - (q.1 : ℂ) * z‖
    have hclose : ‖(q.1 : ℂ) * z - (a.1 : ℂ)‖ ≤ q.1 * R + 1 := by
      rw [show (q.1 : ℂ) * z - (a.1 : ℂ) =
        (q.1 : ℂ) * (z - (b.1 : ℂ)) + ((q.1 * b.1 - a.1 : ℝ) : ℂ) by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q.2.1.le, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab), hg.2.2.1]
      have hb := mul_lt_of_lt_one_left b.2.1 q.2.2
      exact add_le_add (mul_le_mul_of_nonneg_left hg.2.1 q.2.1.le) (by linarith [a.2.1, b.2.2])
    have hnorm := norm_sub_le_norm_sub_add_norm_sub w ((q.1 : ℂ) * z) (a.1 : ℂ)
    rw [show ‖w - (a.1 : ℂ)‖ = R from (norm_sectorPoint_sub ..).trans (abs_of_nonneg hR0)] at hnorm
    have hlarge := (div_le_iff₀ hq).mp hR
    exact (min_le_left _ _).trans (by linarith only [hclose, hnorm, hlarge])

private def oneGap (a : ℝ) : ℝ := min 1 ((1 - a) * Real.tan φ / (1 + Real.tan φ))

private theorem oneGap_pos (a : Ioo (0 : ℝ) 1) : 0 < oneGap a.1 :=
  lt_min zero_lt_one (div_pos (mul_pos (sub_pos.mpr a.2.2) tan_φ_pos) (by positivity [tan_φ_pos]))

private theorem slice_one_gap (a : Ioo (0 : ℝ) 1) (R : ℝ) (hR : 2 ≤ R)
    (cap : Bool) (t : ℝ) :
    oneGap a ≤ ‖1 - (sliceChart a R cap t).1‖ := by
  cases cap
  · simp only [sliceChart, Bool.false_eq_true, ite_false]
    have h := sectorMargin_sub_le 1 (qLaplaceContour a.1 t).1
    rw [ray_margin, sectorMargin, Complex.one_re, Complex.one_im, abs_zero, sub_zero, one_mul] at h
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity [tan_φ_pos] : 0 < 1 + Real.tan φ)).mpr
    linarith only [h]
  · change oneGap a ≤ ‖1 - sectorPoint a R t‖
    have h := norm_sub_le_norm_sub_add_norm_sub (sectorPoint a R t) 1 (a.1 : ℂ)
    have hs : ‖(1 : ℂ) - (a.1 : ℂ)‖ = 1 - a.1 := by
      calc
        _ = ‖((1 - a.1 : ℝ) : ℂ)‖ := by rw [Complex.ofReal_sub, Complex.ofReal_one]
        _ = _ := by rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr a.2.2.le)]
    rw [norm_sectorPoint_sub, abs_of_nonneg (by linarith : 0 ≤ R), norm_sub_rev (sectorPoint a R t), hs] at h
    exact (min_le_left _ _).trans (by linarith [a.2.1])

private def nestedVertexGap (q : QParameter) (a b : ℝ) : ℝ :=
  min 1 ((q.1 * b - a) * Real.tan φ / (1 + Real.tan φ))

private theorem nestedVertexGap_pos (q : QParameter) {a b : ℝ} (h : a < q.1 * b) :
    0 < nestedVertexGap q a b :=
  lt_min zero_lt_one (div_pos (mul_pos (sub_pos.mpr h) tan_φ_pos) (by positivity [tan_φ_pos]))

private theorem norm_nestedPair_le (q : QParameter) (u v : ℂ) {d r : ℝ} (hd : 0 < d)
    (hr : 0 ≤ r) (hv : ‖v‖ ≤ 1 + r) (hgap : d ≤ ‖u - (q.1 : ℂ) * v‖) :
    ‖(q.1 : ℂ) * (u - v) / (u - (q.1 : ℂ) * v)‖ ≤ (1 + d⁻¹) * (1 + r) := by
  let x := u - (q.1 : ℂ) * v
  have hx : 0 < ‖x‖ := hd.trans_le hgap
  have hnum : ‖u - v‖ ≤ ‖x‖ + ‖v‖ := by
    rw [show u - v = x + (((q.1 - 1 : ℝ) : ℂ) * v) by dsimp only [x]; push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr q.2.2)]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg v) (by linarith [q.2.1])) _
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.2.1.le]
  calc
    _ ≤ (‖x‖ + ‖v‖) / ‖x‖ :=
      div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) q.2.2.le).trans hnum) hx.le
    _ ≤ 1 + (1 + r) / d := by
      rw [add_div, div_self hx.ne']
      exact add_le_add_right (div_le_div₀ ((norm_nonneg v).trans hv) hv hd hgap) _
    _ ≤ _ := by
      rw [add_mul, one_mul, inv_mul_eq_div]
      linarith only [hr]

private def vertMomentIntegrand (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (z : Fin k → ℂ × ℂ) : ℂ :=
  ∏ b, (z b).2 * Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * (z b).1) /
      ((z b).1 * (1 - (z b).1) ^ (N + 1)) *
    ∏ a, if a < b then
      (q.1 : ℂ) * ((z a).1 - (z b).1) / ((z a).1 - (q.1 : ℂ) * (z b).1)
    else 1

private theorem polynomial_exp_le (k : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    (1 + r) ^ (k + 1) * Real.exp (-(2 * c) * r) ≤
      ((k + 1).factorial : ℝ) / c ^ (k + 1) * Real.exp c * Real.exp (-c * r) := by
  have h := (div_le_iff₀ (by positivity : 0 < ((k + 1).factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (c * (1 + r)) (mul_nonneg hc.le (by positivity : 0 ≤ 1 + r)) (k + 1))
  rw [mul_pow] at h
  have h' : (1 + r) ^ (k + 1) ≤
      ((k + 1).factorial : ℝ) / c ^ (k + 1) * Real.exp (c * (1 + r)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc _)]
    simpa only [mul_comm] using h
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem slice_row_bound (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Ioo (0 : ℝ) 1) (R : ℝ) (hR : 2 ≤ R) (cap : Bool) (t : ℝ)
    (ht : t ∈ sliceDomain R cap) :
    let z := sliceChart a.1 R cap t
    let r := sliceRadius R cap t
    let c := γ.1 * (1 - q.1) * Real.cos φ / 2
    ‖z.2 * Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z.1) /
      (z.1 * (1 - z.1) ^ (N + 1))‖ ≤
      (2 / (a.1 * (oneGap a.1) ^ (N + 1))) * (1 + r) * Real.exp (-(2 * c) * r) := by
  intro z r c
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨hr, _, _, hzr, _, htang⟩ := sliceChart_geometry a.1 R cap t hR0 ht
  have haz : a.1 ≤ ‖z.1‖ :=
    (le_add_of_nonneg_right (mul_nonneg hr cos_φ_pos.le)).trans
      (hzr.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have hgap := slice_one_gap a R hR cap t
  have hdenom := mul_le_mul haz
    (pow_le_pow_left₀ (oneGap_pos a).le hgap (N + 1)) (pow_nonneg (oneGap_pos a).le _) (norm_nonneg _)
  have hexp : ‖Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * z.1)‖ ≤
      Real.exp (-(2 * c) * r) := by
    rw [Complex.norm_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Real.exp_le_exp]
    have hz' : r * Real.cos φ ≤ z.1.re := by linarith only [hzr, a.2.1]
    have hmul := mul_le_mul_of_nonpos_left hz' (mul_nonpos_of_nonneg_of_nonpos γ.2.le (sub_nonpos.mpr q.2.2.le))
    dsimp only [c]
    nlinarith only [hmul]
  rw [norm_div, norm_mul, norm_mul, norm_pow]
  have h₁ : 0 < a.1 * (oneGap a.1) ^ (N + 1) := mul_pos a.2.1 (pow_pos (oneGap_pos a) _)
  have h₂ : ‖z.2‖ ≤ 2 * (1 + r) := htang.trans (by change 0 ≤ r at hr; linarith only [hr])
  have hnum := mul_le_mul h₂ hexp (norm_nonneg _) (by positivity)
  exact (div_le_div₀ (by positivity) hnum h₁ hdenom).trans_eq (by ring)

/-- The separable exponential envelope of BCF `vertLines`, uniform over
the choice of rays and circular closing arcs and over sufficiently large cutoffs. -/
private theorem vertLines_envelope (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ R : ℝ, 2 / (1 - q.1) ≤ R → ∀ (cap : Fin k → Bool) (t : Fin k → ℝ),
      (∀ i, t i ∈ sliceDomain R (cap i)) →
      ‖vertMomentIntegrand N k q γ (fun i => sliceChart (a i).1 R (cap i) (t i))‖ ≤
        C * ∏ i, Real.exp (-c * sliceRadius R (cap i) (t i)) := by
  let c := γ.1 * (1 - q.1) * Real.cos φ / 2
  have hc : 0 < c := div_pos (mul_pos (mul_pos γ.2 (sub_pos.mpr q.2.2)) cos_φ_pos) two_pos
  let D := fun i j : Fin k => if i < j then nestedVertexGap q (a i).1 (a j).1 else 1
  have hD (i j : Fin k) : 0 < D i j := by
    by_cases hij : i < j
    · simpa only [D, hij, ite_true] using nestedVertexGap_pos q (ha i j hij)
    · simp [D, hij]
  let A := fun j : Fin k => 2 / ((a j).1 * (oneGap (a j).1) ^ (N + 1)) *
    ∏ i, (1 + (D i j)⁻¹)
  have hA (j) : 0 < A j := by
    have hp : ∀ i, 0 < 1 + (D i j)⁻¹ := fun i => add_pos one_pos (inv_pos.mpr (hD i j))
    exact mul_pos (div_pos two_pos (mul_pos (a j).2.1 (pow_pos (oneGap_pos (a j)) _)))
      (Finset.prod_pos fun i _ => hp i)
  let B := ((k + 1).factorial : ℝ) / c ^ (k + 1) * Real.exp c
  have hB : 0 < B := by positivity
  refine ⟨∏ j, A j * B, c, Finset.prod_pos (fun j _ => mul_pos (hA j) hB), hc, ?_⟩
  intro R hR cap t ht
  have hR' : 2 ≤ R := by
    have h := (div_le_iff₀ (sub_pos.mpr q.2.2)).mp hR
    by_contra hn
    have hRpos : 0 ≤ R := le_trans (by positivity [q.2.2]) hR
    have hle := mul_le_of_le_one_right hRpos (show 1 - q.1 ≤ 1 by linarith [q.2.1])
    linarith
  let z := fun i => sliceChart (a i).1 R (cap i) (t i)
  let r := fun i => sliceRadius R (cap i) (t i)
  have hgeom (i) := sliceChart_geometry (a i).1 R (cap i) (t i) (by linarith) (ht i)
  have hr (i) : 0 ≤ r i := (hgeom i).1
  have hv (i) : ‖(z i).1‖ ≤ 1 + r i := by
    refine (norm_le_norm_sub_add _ ((a i).1 : ℂ)).trans ?_
    rw [(hgeom i).2.2.1, Complex.norm_real, Real.norm_of_nonneg (a i).2.1.le]
    linarith [(a i).2.2]
  -- Bound the pair quotient by one extra power of the later contour radius.
  have hp (i j : Fin k) : ‖if i < j then
      (q.1 : ℂ) * ((z i).1 - (z j).1) / ((z i).1 - (q.1 : ℂ) * (z j).1)
      else 1‖ ≤ (1 + (D i j)⁻¹) * (1 + r j) := by
    by_cases hij : i < j
    · simp only [hij, ite_true]
      apply norm_nestedPair_le q _ _ (hD i j) (hr j) (hv j)
      simpa only [D, hij, ite_true, nestedVertexGap, z] using
        vertLines_slice_pair_gap q (a i) (a j) (ha i j hij) R hR
          (cap i) (cap j) (t i) (t j) (ht i) (ht j)
    · simp only [hij, ite_false, norm_one, D, inv_one]
      nlinarith only [hr j]
  -- The exponential row bound absorbs all the polynomial factors.
  unfold vertMomentIntegrand
  rw [norm_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  rw [norm_mul, norm_prod]
  have hrow := slice_row_bound N q γ (a j) R hR' (cap j) (t j) (ht j)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => hp i j)
  refine (mul_le_mul hrow hprod (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity [oneGap_pos (a j), (a j).2.1, hr j])).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ = A j * ((1 + r j) ^ (k + 1) * Real.exp (-(2 * c) * r j)) := by dsimp only [A]; rw [pow_succ]; ring
    _ ≤ A j * (B * Real.exp (-c * r j)) :=
      mul_le_mul_of_nonneg_left (polynomial_exp_le k hc (hr j)) (hA j).le
    _ = _ := (mul_assoc _ _ _).symm

private def sliceIntegrand (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (R : ℝ) (cap : Fin k → Bool) : (Fin k → ℝ) → ℂ :=
  ((univ : Set (Fin k)).pi (fun i => sliceDomain R (cap i))).indicator fun t =>
    vertMomentIntegrand N k q γ (fun i => sliceChart (a i).1 R (cap i) (t i))

private theorem measurable_vertMomentIntegrand (N k : ℕ) (q : QParameter) (γ : PositiveTime) :
    Measurable (vertMomentIntegrand N k q γ) := by
  unfold vertMomentIntegrand
  apply Finset.measurable_prod _ fun j _ => ?_
  have h (i : Fin k) : Measurable (fun z : Fin k → ℂ × ℂ => (z i).1) :=
    (measurable_pi_apply i).fst
  have hf := (((h j).const_mul ((γ.1 : ℂ) * ((q.1 : ℂ) - 1))).cexp)
  refine (((measurable_pi_apply j).snd.mul hf).div
    ((h j).mul (((h j).const_sub 1).pow_const (N + 1)))).mul ?_
  apply Finset.measurable_prod _ fun i _ => ?_
  by_cases hij : i < j
  · simp only [hij, ite_true]
    exact (((h i).sub (h j)).const_mul _).div ((h i).sub ((h j).const_mul _))
  · simp only [hij, ite_false]
    exact measurable_const

private theorem measurable_sliceIntegrand (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (R : ℝ) (cap : Fin k → Bool) :
    Measurable (sliceIntegrand N k q γ a R cap) := by
  apply Measurable.indicator _ (MeasurableSet.pi Set.countable_univ fun i _ => ?_)
  · apply (measurable_vertMomentIntegrand N k q γ).comp
    apply Measurable.of_eval fun i => ?_
    have hm : Measurable (sliceChart (a i).1 R (cap i)) := by
      cases cap i
      · exact measurable_qLaplaceContour (a i).1
      · change Measurable (fun t : ℝ => (sectorPoint (a i).1 R t,
          ((R : ℂ) * Complex.exp ((t : ℂ) * I)) * I))
        unfold sectorPoint
        fun_prop
    exact hm.comp (measurable_pi_apply i)
  · cases cap i <;> exact measurableSet_Icc

private def rayIntegrand (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (t : Fin k → ℝ) : ℂ :=
  vertMomentIntegrand N k q γ (fun i => qLaplaceContour (a i).1 (t i))

/-- In BCF `vertLines`, terms with any closing arc tend to zero under
the product integral. The term with every variable on the rays tends to
the integral on the full V contours. -/
private theorem vertLines_slice_limit (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1)
    (cap : Fin k → Bool) :
    (∀ R : ℝ, 2 / (1 - q.1) ≤ R → Integrable (sliceIntegrand N k q γ a R cap)) ∧
      Integrable (rayIntegrand N k q γ a) ∧
      Tendsto (fun R : ℝ => ∫ t, sliceIntegrand N k q γ a R cap t)
        atTop (𝓝 (if ∀ i, cap i = false then ∫ t, rayIntegrand N k q γ a t else 0)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := vertLines_envelope N k q γ a ha
  let g := fun i (t : ℝ) => if cap i then (Icc (-φ) φ).indicator (fun _ => (1 : ℝ)) t
    else Real.exp (-c * |t|)
  have hg (i) : Integrable (g i) := by
    cases h : cap i
    · simpa only [g, h, Bool.false_eq_true, ite_false] using integrable_exp_neg_mul_abs c hc
    · simp only [g, h, ite_true]
      exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_ne_top)
  have hgn (t : Fin k → ℝ) (i : Fin k) : 0 ≤ g i (t i) := by
    dsimp only [g]
    split
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · positivity
  have hgi : Integrable (fun t : Fin k → ℝ => C * ∏ i, g i (t i)) :=
    (Integrable.fintype_prod hg).const_mul _
  let F := sliceIntegrand N k q γ a
  have hnorm (R : ℝ) (hR : 2 / (1 - q.1) ≤ R) (t : Fin k → ℝ) :
      ‖F R cap t‖ ≤ C * ∏ i, g i (t i) := by
    classical
    by_cases ht : t ∈ (univ : Set (Fin k)).pi (fun i => sliceDomain R (cap i))
    · have ht' (i) : t i ∈ sliceDomain R (cap i) := ht i (mem_univ i)
      rw [show F R cap t = _ from indicator_of_mem ht _]
      refine (hb R hR cap t ht').trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      intro i _
      cases h : cap i
      · simp [g, sliceRadius, h]
      · have hi : t i ∈ Icc (-φ) φ := by simpa only [sliceDomain, h, ite_true] using ht' i
        simp only [g, sliceRadius, h, ite_true, indicator_of_mem hi, Real.exp_le_one_iff]
        have hR0 : 0 ≤ R := (div_pos two_pos (sub_pos.mpr q.2.2)).le.trans hR
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hR0
    · rw [show F R cap t = 0 from indicator_of_notMem ht _, norm_zero]
      exact mul_nonneg hC.le (Finset.prod_nonneg fun i _ => hgn t i)
  have hF (R : ℝ) (hR : 2 / (1 - q.1) ≤ R) : Integrable (F R cap) :=
    hgi.mono' (measurable_sliceIntegrand N k q γ a R cap).aestronglyMeasurable
      (Eventually.of_forall (hnorm R hR))
  -- With every parameter on a ray, each fixed point is eventually below the cutoff.
  have hray (t : Fin k → ℝ) : (fun R : ℝ => F R (fun _ => false) t) =ᶠ[atTop]
      (fun _ => rayIntegrand N k q γ a t) := by
    have he : ∀ᶠ R : ℝ in atTop, ∀ i, |t i| ≤ R :=
      (eventually_all_finite (Set.finite_univ : (univ : Set (Fin k)).Finite)).2
        (fun i _ => eventually_ge_atTop |t i|) |>.mono (fun _ h i => h i (mem_univ i))
    filter_upwards [he] with R hR
    have hmem : t ∈ (univ : Set (Fin k)).pi (fun i => sliceDomain R false) :=
      fun i _ => abs_le.mp (hR i)
    simp only [F, sliceIntegrand, indicator_of_mem hmem, rayIntegrand, sliceChart,
      Bool.false_eq_true, ite_false]
  have hiray : Integrable (rayIntegrand N k q γ a) := by
    obtain ⟨C', c', hC', hc', hb'⟩ := vertLines_envelope N k q γ a ha
    have hi : Integrable (fun t : Fin k → ℝ => C' * ∏ i, Real.exp (-c' * |t i|)) :=
      (Integrable.fintype_prod fun _ => integrable_exp_neg_mul_abs c' hc').const_mul _
    apply hi.mono' ((measurable_vertMomentIntegrand N k q γ).comp
      (Measurable.of_eval fun i => (measurable_qLaplaceContour _).comp
        (measurable_pi_apply i))).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    have he : ∀ᶠ R : ℝ in atTop, ∀ i, |t i| ≤ R :=
      (eventually_all_finite (Set.finite_univ : (univ : Set (Fin k)).Finite)).2
        (fun i _ => eventually_ge_atTop |t i|) |>.mono (fun _ h i => h i (mem_univ i))
    obtain ⟨R, hR, ht⟩ := ((eventually_ge_atTop (2 / (1 - q.1))).and he).exists
    simpa only [Function.comp_apply, sliceChart, sliceRadius, Bool.false_eq_true, ite_false] using
      hb' R hR (fun _ => false) t (fun i => abs_le.mp (ht i))
  refine ⟨hF, hiray, ?_⟩
  let G : (Fin k → ℝ) → ℂ := if ∀ i, cap i = false then rayIntegrand N k q γ a else 0
  have hlimit : Tendsto (fun R : ℝ => ∫ t, F R cap t) atTop (𝓝 (∫ t, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := fun R => F R cap) (f := G)
      _ ?_ ?_ hgi ?_
    · exact Eventually.of_forall (fun R => (measurable_sliceIntegrand N k q γ a R cap).aestronglyMeasurable)
    · exact (eventually_ge_atTop (2 / (1 - q.1))).mono
        (fun R hR => Eventually.of_forall (hnorm R hR))
    · apply Eventually.of_forall
      intro t
      by_cases hcap : ∀ i, cap i = false
      · have he : cap = fun _ => false := funext hcap
        change Tendsto (fun R => F R cap t) atTop (𝓝 (G t))
        have hG : G = rayIntegrand N k q γ a := ite_eq_left hcap
        rw [hG, he]
        exact tendsto_const_nhds.congr' (hray t).symm
      · -- A single circular arc supplies an exponentially vanishing factor.
        simp only [G, hcap, ite_false, Pi.zero_apply]
        push Not at hcap
        obtain ⟨i, hi⟩ := hcap
        have hi' : cap i = true := Bool.eq_true_of_ne_false hi
        refine squeeze_zero_norm' (a := fun R : ℝ => C * Real.exp (-c * R)) ?_ ?_
        · filter_upwards [eventually_ge_atTop (2 / (1 - q.1))] with R hR
          classical
          by_cases ht : t ∈ (univ : Set (Fin k)).pi (fun j => sliceDomain R (cap j))
          · rw [show F R cap t = _ from indicator_of_mem ht _]
            refine (hb R hR cap t (fun j => ht j (mem_univ j))).trans
              (mul_le_mul_of_nonneg_left ?_ hC.le)
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            simp only [sliceRadius, hi', ite_true]
            apply mul_le_of_le_one_right (Real.exp_pos _).le
            apply Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
            have hR0 : 0 ≤ R := (div_pos two_pos (sub_pos.mpr q.2.2)).le.trans hR
            have hr := (sliceChart_geometry (a j).1 R (cap j) (t j) hR0 (ht j (mem_univ j))).1
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hr)
          · rw [show F R cap t = 0 from indicator_of_notMem ht _, norm_zero]
            positivity
        · simpa only [Function.comp_apply, id_eq, mul_zero] using
            (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C
  by_cases h : ∀ i, cap i = false
  · have hG : G = rayIntegrand N k q γ a := ite_eq_left h
    rw [ite_eq_left h]
    simpa only [hG] using hlimit
  · have hG : G = 0 := ite_eq_right h
    rw [ite_eq_right h]
    simpa only [hG, Pi.zero_apply, integral_zero] using hlimit

/-- Summing the ray and arc choices in the bounded sector products of
BCF `vertLines` leaves only the integral on the infinite rays in the limit. -/
private theorem vertLines_sum_limit (N k : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : Fin k → Ioo (0 : ℝ) 1) (ha : ∀ i j, i < j → (a i).1 < q.1 * (a j).1) :
    (∀ R : ℝ, 2 / (1 - q.1) ≤ R → ∀ cap, Integrable (sliceIntegrand N k q γ a R cap)) ∧
      Integrable (rayIntegrand N k q γ a) ∧
      Tendsto (fun R : ℝ => ∑ cap : Fin k → Bool, ∫ t, sliceIntegrand N k q γ a R cap t)
        atTop (𝓝 (∫ t, rayIntegrand N k q γ a t)) := by
  classical
  have h := vertLines_slice_limit N k q γ a ha
  refine ⟨fun R hR cap => (h cap).1 R hR, (h (fun _ => false)).2.1, ?_⟩
  let L := fun cap : Fin k → Bool =>
    if ∀ i, cap i = false then ∫ t, rayIntegrand N k q γ a t else 0
  have hs : (∑ cap, L cap) = ∫ t, rayIntegrand N k q γ a t := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · dsimp only [L]
      exact ite_eq_left (fun _ => rfl)
    · intro cap _ hne
      exact ite_eq_right (fun h => hne (funext h))
    · simp
  rw [← hs]
  exact tendsto_finsetSum _ fun cap _ => (h cap).2.2

end
end
