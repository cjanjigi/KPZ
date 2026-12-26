module

public import PathLaws.Polymer.OCY.OcyChainDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! The compensated logarithmic series underlying BCF `pwlimits3`.
The proof follows the logarithmic tail and series probes identified in Astra §5. -/

open Filter Set
open scoped Topology

namespace KPZErgodicity.GridTail

open PathLaws.Polymer.OCY

private theorem bcf_q_log_factor_geom (ε : PositiveTime) {z : ℂ} (hz : 0 < z.re) :
    let E := Complex.exp (-(ε.1 : ℂ) * z)
    ‖E‖ = Real.exp (-(ε.1 * z.re)) ∧ 0 < (1 - E).re := by
  intro E
  -- The exponential lies inside the unit disk, so the logarithm sees the right half-plane.
  have hE : ‖E‖ = Real.exp (-(ε.1 * z.re)) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
  refine ⟨hE, ?_⟩
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm E).trans_lt
    (hE ▸ Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ε.2 hz))))

private theorem bcf_q_log_factor_deriv (ε : PositiveTime) {z : ℂ} (hz : 0 < z.re) :
    let E := fun w : ℂ => Complex.exp (-(ε.1 : ℂ) * w)
    HasDerivAt (fun w => Complex.log (1 - E w)) ((ε.1 : ℂ) * E z / (1 - E z)) z ∧
      HasDerivAt (fun w => (ε.1 : ℂ) * E w / (1 - E w))
        (-((ε.1 : ℂ) ^ 2) * E z / (1 - E z) ^ 2) z := by
  intro E
  have hlin : HasDerivAt (fun w : ℂ => -(ε.1 : ℂ) * w) (-(ε.1 : ℂ)) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (-(ε.1 : ℂ))
  have h : HasDerivAt E (E z * -(ε.1 : ℂ)) z := (Complex.hasDerivAt_exp _).comp z hlin
  have hs : 1 - E z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (bcf_q_log_factor_geom ε hz).2)
  -- Differentiate the logarithm, then its quotient formula.
  have hlog := (h.const_sub 1).clog hs
  have hquot := (h.const_mul (ε.1 : ℂ)).div (h.const_sub 1) (Complex.slitPlane_ne_zero hs)
  refine ⟨?_, ?_⟩
  · convert hlog using 1
    ring
  · convert hquot using 1
    ring

/-- For the derivation of BCF `pwlimits3`, the logarithmic factor has a second derivative
on the right half-plane with a bound uniform in the positive deformation scale. -/
private theorem bcf_q_log_factor_second_deriv_bound (ε : PositiveTime) {z : ℂ} (hz : 0 < z.re) :
    let f := fun w : ℂ => Complex.log (1 - Complex.exp (-(ε.1 : ℂ) * w))
    DifferentiableAt ℂ (deriv f) z ∧ ‖deriv (deriv f) z‖ ≤ z.re⁻¹ ^ 2 := by
  let E := fun w : ℂ => Complex.exp (-(ε.1 : ℂ) * w)
  let f := fun w => Complex.log (1 - E w)
  let g := fun w => (ε.1 : ℂ) * E w / (1 - E w)
  -- Identify the first derivative on a neighborhood before differentiating again.
  have hEq : deriv f =ᶠ[𝓝 z] g := by
    have hRe : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re :=
      (Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz))
    exact hRe.mono fun _ h => (bcf_q_log_factor_deriv ε h).1.deriv
  have hsecond := (bcf_q_log_factor_deriv ε hz).2.congr_of_eventuallyEq hEq
  refine ⟨hsecond.differentiableAt, ?_⟩
  change ‖deriv (deriv f) z‖ ≤ _
  rw [hsecond.deriv]
  let x := ε.1 * z.re
  have hxp : 0 < x := mul_pos ε.2 hz
  -- The inequality sinh(x / 2) ≥ x / 2 bounds the radial gap.
  have hgap : x * Real.exp (-(x / 2)) ≤ 1 - Real.exp (-x) := by
    have hh := Real.self_le_sinh_iff.mpr (half_pos hxp).le
    rw [Real.sinh_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hh
    have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(x / 2))).le
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      show -(x / 2) + -(x / 2) = -x by ring] at hm
    linarith only [hm]
  have hE : ‖E z‖ = Real.exp (-x) := (bcf_q_log_factor_geom ε hz).1
  -- The reverse triangle inequality transfers the radial gap to the complex denominator.
  have hgap' : x * Real.exp (-(x / 2)) ≤ ‖1 - E z‖ := by
    apply hgap.trans
    rw [← hE, ← norm_one (α := ℂ)]
    exact norm_sub_norm_le _ _
  have hsq := pow_le_pow_left₀ (mul_nonneg hxp.le (Real.exp_pos _).le) hgap' 2
  rw [mul_pow, pow_two (Real.exp (-(x / 2))), ← Real.exp_add,
    show -(x / 2) + -(x / 2) = -x by ring, ← hE] at hsq
  change ‖-((ε.1 : ℂ) ^ 2) * E z / (1 - E z) ^ 2‖ ≤ _
  rw [norm_div, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_of_nonneg ε.2.le]
  have hpos : 0 < ‖1 - E z‖ :=
    (mul_pos hxp (Real.exp_pos _)).trans_le hgap'
  apply (div_le_iff₀ (pow_pos hpos _)).mpr
  have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg z.re⁻¹)
  calc
    _ = x ^ 2 * ‖E z‖ * z.re⁻¹ ^ 2 := by dsimp only [x]; field_simp
    _ ≤ _ := by rwa [mul_comm (z.re⁻¹ ^ 2)]

/-- For the derivation of BCF `pwlimits3`, the compensated logarithmic factor on a ball of
radius `M` has an inverse-square bound in the distance `a - M` from the imaginary axis. -/
private theorem bcf_q_log_factor_compensated_bound (ε : PositiveTime) {a M : ℝ} (hM : 1 ≤ M)
    (ha : M < a) {u : ℂ} (hu : ‖u‖ ≤ M) :
    let f := fun w : ℂ => Complex.log (1 - Complex.exp (-(ε.1 : ℂ) * w))
    ‖f ((a : ℂ) + u) - f a - u * (f ((a : ℂ) + 1) - f a)‖ ≤
      2 * M * ‖u‖ * ((a - M)⁻¹ ^ 2) := by
  intro f
  let B := Metric.closedBall (a : ℂ) M
  let C := (a - M)⁻¹ ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hB : Convex ℝ B := convex_closedBall _ _
  have hcent : (a : ℂ) ∈ B := Metric.mem_closedBall_self (zero_le_one.trans hM)
  -- The whole closed ball stays at real part at least a - M.
  have hRe (w : ℂ) (hw : w ∈ B) : a - M ≤ w.re := by
    have hd' : ‖w - (a : ℂ)‖ ≤ M := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, B] using hw
    have hd := (Complex.abs_re_le_norm (w - (a : ℂ))).trans hd'
    simp only [Complex.sub_re, Complex.ofReal_re] at hd
    linarith only [(abs_le.mp hd).1]
  have hpos (w : ℂ) (hw : w ∈ B) : 0 < w.re := (sub_pos.mpr ha).trans_le (hRe w hw)
  have hd (w : ℂ) (hw : w ∈ B) :
      DifferentiableAt ℂ (deriv f) w ∧ ‖deriv (deriv f) w‖ ≤ C := by
    have hp := hpos w hw
    have hsecond := bcf_q_log_factor_second_deriv_bound ε hp
    refine ⟨hsecond.1, hsecond.2.trans ?_⟩
    exact
      (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ (sub_pos.mpr ha) (hRe w hw)) 2)
  -- The mean value bound controls the change of the first derivative across the ball.
  have hLip (w : ℂ) (hw : w ∈ B) : ‖deriv f w - deriv f a‖ ≤ C * M := by
    apply (Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2) hB hcent hw).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_eq_norm, B] using hw) hC
  -- Subtract the linear term and apply the mean value bound a second time.
  let g := fun w : ℂ => f w - (w - (a : ℂ)) * deriv f a
  have hg (w : ℂ) (hw : w ∈ B) : HasDerivAt g (deriv f w - deriv f a) w := by
    exact ((bcf_q_log_factor_deriv ε (hpos w hw)).1.differentiableAt.hasDerivAt).sub
      (by simpa only [one_mul, id_eq] using (((hasDerivAt_id w).sub_const (a : ℂ)).mul_const (deriv f a)))
  have hshift {h : ℂ} (hh : ‖h‖ ≤ M) :
      ‖f ((a : ℂ) + h) - f a - h * deriv f a‖ ≤ (C * M) * ‖h‖ := by
    have hmem : (a : ℂ) + h ∈ B := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hh
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hg w hw).hasDerivWithinAt) hLip hB hcent hmem
    convert hb using 1 <;> simp only [g, sub_self, zero_mul, sub_zero, add_sub_cancel_left]
    ring_nf
  -- The two linear terms cancel in the compensated difference.
  let e := fun h : ℂ => f ((a : ℂ) + h) - f a - h * deriv f a
  have he : f ((a : ℂ) + u) - f a - u * (f ((a : ℂ) + 1) - f a) = e u - u * e 1 := by
    dsimp only [e]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h₁ := hshift hu
  have h₂ := hshift (show ‖(1 : ℂ)‖ ≤ M by simpa)
  change ‖e u‖ ≤ _ at h₁
  change ‖e 1‖ ≤ _ at h₂
  rw [norm_one, mul_one] at h₂
  calc
    _ ≤ (C * M) * ‖u‖ + ‖u‖ * (C * M) := add_le_add h₁
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    _ = _ := by dsimp only [C]; ring

/-- The rescaled exponential factor used in the derivation of BCF `pwlimits3` converges
jointly as the positive scale vanishes and the complex argument approaches its limit. -/
private theorem bcf_q_factor_rescaled_tendsto {α : Type*} {l : Filter α}
    {e : α → ℝ} {z : α → ℂ} {v : ℂ}
    (he : Tendsto e l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun t => (1 - Complex.exp (-(e t : ℂ) * z t)) / (e t : ℂ)) l (𝓝 v) := by
  let B := ‖v‖ + 1
  let F := fun t => (1 - Complex.exp (-(e t : ℂ) * z t)) / (e t : ℂ)
  have he₀ : Tendsto e l (𝓝 0) := he.mono_right nhdsWithin_le_nhds
  have hep : ∀ᶠ t in l, 0 < e t := he.eventually self_mem_nhdsWithin
  have hB : ∀ᶠ t in l, ‖z t‖ ≤ B :=
    (hz.norm.eventually (eventually_le_nhds (show ‖v‖ < B by dsimp only [B]; linarith)))
  have hSmall : ∀ᶠ t in l, e t * B ≤ 1 := by
    have h := he₀.mul_const B
    rw [zero_mul] at h
    exact h.eventually (eventually_le_nhds zero_lt_one)
  -- Control the rescaled exponential remainder by the quadratic Taylor bound.
  have hpoly : Tendsto (fun t => ‖F t - z t‖) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t => e t * B ^ 2) l (𝓝 0) by simpa only [zero_mul] using he₀.mul_const (B ^ 2))
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hep, hB, hSmall] with t ht hb hs
    let u := -(e t : ℂ) * z t
    have hnorm : ‖u‖ = e t * ‖z t‖ := by
      simp only [u, norm_mul, norm_neg, Complex.norm_of_nonneg ht.le]
    have hu : ‖u‖ ≤ 1 := hnorm ▸ (mul_le_mul_of_nonneg_left hb ht.le).trans hs
    have hEq : F t - z t = -(Complex.exp u - 1 - u) / (e t : ℂ) := by
      dsimp only [F, u]
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
      ring
    rw [hEq, norm_div, norm_neg, Complex.norm_of_nonneg ht.le]
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ ‖u‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hu
      _ ≤ (e t * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm ▸ mul_le_mul_of_nonneg_left hb ht.le) 2
      _ = _ := by ring
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mpr (show
    Tendsto (fun t => ‖(F t - z t) - 0‖) l (𝓝 0) by simpa only [sub_zero] using hpoly)
  simpa only [F, zero_add, sub_add_cancel] using hzero.add hz

/-- The normalized exponential factor in BCF `pwlimits3` also
converges after taking the logarithm on the right half-plane. -/
private theorem bcf_q_log_factor_rescaled_tendsto {α : Type*} {l : Filter α}
    {e : α → ℝ} {z : α → ℂ} {v : ℂ}
    (he : Tendsto e l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) (hv : 0 < v.re) :
    Tendsto (fun t => Complex.log ((1 - Complex.exp (-(e t : ℂ) * z t)) / (e t : ℂ)))
      l (𝓝 (Complex.log v)) :=
  (continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hv))).tendsto.comp
    (bcf_q_factor_rescaled_tendsto he hz)

/-- Each compensated logarithmic factor in BCF `pwlimits3` converges
to the corresponding factor of the classical Gamma product. The
compensation cancels the common logarithm of the small real scale. -/
private theorem bcf_q_log_factor_compensated_tendsto {α : Type*} {l : Filter α}
    {e a : α → ℝ} {u : α → ℂ} {A : ℝ} {U : ℂ}
    (he : Tendsto e l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 A)) (hu : Tendsto u l (𝓝 U))
    (hA : 0 < A) (hU : 0 < A + U.re) :
    let f := fun t (z : ℂ) => Complex.log (1 - Complex.exp (-(e t : ℂ) * z))
    Tendsto (fun t => f t ((a t : ℂ) + u t) - f t (a t) -
        u t * (f t ((a t : ℂ) + 1) - f t (a t))) l
      (𝓝 (Complex.log ((A : ℂ) + U) - Complex.log A -
        U * (Complex.log ((A : ℂ) + 1) - Complex.log A))) := by
  intro f
  let g := fun t (z : ℂ) => Complex.log ((1 - Complex.exp (-(e t : ℂ) * z)) / (e t : ℂ))
  have hAc : Tendsto (fun t => (a t : ℂ)) l (𝓝 (A : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ha
  -- Take logarithms of the three rescaled factors on the right half-plane.
  have h₀ := bcf_q_log_factor_rescaled_tendsto he hAc (by simpa only [Complex.ofReal_re] using hA)
  have hU' : 0 < ((A : ℂ) + U).re := by simpa only [Complex.add_re, Complex.ofReal_re] using hU
  have h₁ := bcf_q_log_factor_rescaled_tendsto he (hAc.add hu) hU'
  have hA' : 0 < ((A : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    positivity
  have h₂ := bcf_q_log_factor_rescaled_tendsto he (hAc.add_const (1 : ℂ)) hA'
  refine ((h₁.sub h₀).sub (hu.mul (h₂.sub h₀))).congr' ?_
  have hA₀ := ha.eventually (eventually_gt_nhds hA)
  have hU₀ := (Complex.continuous_re.continuousAt.tendsto.comp (hAc.add hu)).eventually
    (eventually_gt_nhds hU')
  filter_upwards [he.eventually self_mem_nhdsWithin, hA₀, hU₀] with t ht hat hut
  -- Multiplication by a positive real scale adds the same logarithm to all three terms.
  have hlog {w : ℂ} (hw : 0 < w.re) : g t w = (Real.log (e t)⁻¹ : ℂ) + f t w := by
    have hs : 1 - Complex.exp (-(e t : ℂ) * w) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (bcf_q_log_factor_geom ⟨e t, ht⟩ hw).2)
    simp only [g, f, div_eq_mul_inv, ← Complex.ofReal_inv]
    exact Complex.log_mul_ofReal _ (inv_pos.mpr ht) _ (Complex.slitPlane_ne_zero hs)
  change g t ((a t : ℂ) + u t) - g t (a t) - u t * (g t ((a t : ℂ) + 1) - g t (a t)) = _
  have h₃ : 0 < ((a t : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    positivity
  rw [hlog hut, hlog (show 0 < (a t : ℂ).re from hat), hlog h₃]
  ring

/-- The compensated logarithmic series underlying BCF `pwlimits3` converges jointly
on the right half-plane. The series of norms are summable eventually at positive scales
and at the classical limit. -/
theorem bcf_q_gamma_log_series_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {e : α → ℝ} {z : α → ℂ} {v : ℂ}
    (he : Tendsto e l (𝓝[>] 0)) (hz : Tendsto z l (𝓝 v)) (hv : 0 < v.re) :
    (∀ᶠ t in l, Summable (fun n => ‖bcfQGammaLogSummand (e t) (z t) n‖)) ∧
      Summable (fun n => ‖bcfGammaLogSummand v n‖) ∧
      Tendsto (fun t => ∑' n, bcfQGammaLogSummand (e t) (z t) n) l
        (𝓝 (∑' n, bcfGammaLogSummand v n)) := by
  let M := ‖v - 1‖ + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (norm_nonneg _)
  have hBound : ∀ᶠ t in l, ‖z t - 1‖ ≤ M :=
    ((hz.sub_const 1).norm).eventually
      (eventually_le_nhds (by dsimp only [M]; linarith))
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * M)
  let F := fun t n => bcfQGammaLogSummand (e t) (z t) n
  let G := bcfGammaLogSummand v
  let C := fun n => if n < J then ‖G n‖ + 1 else 8 * M * M * (((n : ℝ) + 1)⁻¹ ^ 2)
  -- For each index, the compensating combination removes the logarithm of the scale.
  have htend (n : ℕ) : Tendsto (fun t => F t n) l (𝓝 (G n)) := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hRe : 0 < (n : ℝ) + 1 + (v - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith only [hv, hn]
    simpa only [F, G, bcfQGammaLogSummand, bcfGammaLogSummand, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one] using
      (bcf_q_log_factor_compensated_tendsto he (tendsto_const_nhds (x := (n : ℝ) + 1))
        (hz.sub_const 1) (by positivity) hRe)
  -- The tail of the majorant is a shifted inverse-square series.
  have hC : Summable C := by
    apply (summable_nat_add_iff J).mp
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    apply (((summable_nat_add_iff (J + 1)).mpr hs).mul_left (8 * M * M)).congr
    intro n
    have hn : ¬n + J < J := by omega
    simp only [C, hn, ite_false, Nat.cast_add, Nat.cast_one, inv_pow, add_assoc]
  -- Control the finitely many initial indices by their individual limits.
  have hFinite : ∀ᶠ t in l, ∀ n ∈ Finset.range J, ‖F t n‖ ≤ ‖G n‖ + 1 := by
    apply (eventually_all_finset _).mpr
    intro n _
    exact (htend n).norm.eventually (eventually_le_nhds (by linarith))
  have hAll : ∀ᶠ t in l, ∀ n, ‖F t n‖ ≤ C n := by
    filter_upwards [he.eventually self_mem_nhdsWithin, hBound, hFinite] with t hε hMt hfin
    intro n
    by_cases hn : n < J
    · simpa only [C, hn, ite_true] using hfin n (Finset.mem_range.mpr hn)
    -- On the tail, the radius removes at most half the real center.
    have hn' : (J : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
    have hL : M < (n : ℝ) + 1 := by linarith only [hn', hJ, hM]
    have hhalf : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + 1 - M := by linarith only [hn', hJ]
    have hhalf' : 0 < ((n : ℝ) + 1) / 2 := by positivity
    have hmono : (((n : ℝ) + 1 - M)⁻¹ ^ 2) ≤ (2 * ((n : ℝ) + 1)⁻¹) ^ 2 := by
      rw [show (2 * ((n : ℝ) + 1)⁻¹) = (((n : ℝ) + 1) / 2)⁻¹ by rw [inv_div, div_eq_mul_inv]]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr hL.le)) (inv_anti₀ hhalf' hhalf) 2
    have hb : ‖F t n‖ ≤ 2 * M * ‖z t - 1‖ * (((n : ℝ) + 1 - M)⁻¹ ^ 2) := by
      simpa only [F, bcfQGammaLogSummand, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one] using
        bcf_q_log_factor_compensated_bound (⟨e t, hε⟩ : PositiveTime) hM hL hMt
    simp only [C, hn, ite_false]
    calc
      _ ≤ 2 * M * ‖z t - 1‖ * (2 * ((n : ℝ) + 1)⁻¹) ^ 2 :=
        hb.trans (mul_le_mul_of_nonneg_left hmono (mul_nonneg
          (mul_nonneg (by norm_num) (zero_le_one.trans hM)) (norm_nonneg _)))
      _ ≤ 2 * M * M * (2 * ((n : ℝ) + 1)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMt (mul_nonneg (by norm_num) (zero_le_one.trans hM))) (sq_nonneg _)
      _ = _ := by ring
  -- Pass the bound to the classical summands and apply Tannery’s theorem.
  have hlim (n : ℕ) : ‖G n‖ ≤ C n := le_of_tendsto (htend n).norm (hAll.mono fun _ h => h n)
  have hSummableQ : ∀ᶠ t in l, Summable (fun n => ‖F t n‖) :=
    hAll.mono fun _ h => hC.of_nonneg_of_le (fun _ => norm_nonneg _) h
  have hSummableGamma : Summable (fun n => ‖G n‖) :=
    hC.of_nonneg_of_le (fun _ => norm_nonneg _) hlim
  exact ⟨hSummableQ, hSummableGamma, tendsto_tsum_of_dominated_convergence hC htend hAll⟩

end KPZErgodicity.GridTail
