module

public import PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Contour
public import Mathlib.Analysis.Calculus.Deriv.Slope
import PathLaws.Polymer.OCY.OcyLaplaceTransformAux
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.SectorBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.OpenMoment
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringShift
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringRecurrence
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringBounds
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.StringInduction
import all PathLaws.Polymer.OCY.QWhittakerLaplaceParts.Counting
import all PathLaws.Measure.ComplexFredholmSeries

@[expose] public section

section
open Filter Set PathLaws.Polymer.OCY
open scoped BigOperators Topology

namespace KPZErgodicity.GridTail

/-- The residue of the gamma and power factors of BCF `gammasumlemma`
at a nonnegative integer is the negative of the corresponding power of ζ. -/
theorem mellinBarnes_gamma_residue (ζ : Iio (0 : ℝ)) (m : ℕ) :
    Tendsto (fun s : ℂ => (s - m) * (Complex.Gamma (-s) * Complex.Gamma (1 + s) *
      Complex.exp ((Real.log (-ζ.1) : ℂ) * s))) (𝓝[≠] (m : ℂ)) (𝓝 (-((ζ.1 : ℂ) ^ m))) := by
  let P : ℂ := Real.pi
  have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsin : Complex.sin (P * m) = 0 := by
    rw [mul_comm]
    exact Complex.sin_nat_mul_pi m
  have hcos : Complex.cos (P * m) = (-1) ^ m := by
    rw [mul_comm, show P = (Real.pi : ℂ) by rfl, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
  have hslope : Tendsto (fun s => Complex.sin (P * s) / (s - m)) (𝓝[≠] (m : ℂ))
      (𝓝 (P * (-1) ^ m)) := by
    have hlin : HasDerivAt (fun s => P * s) P (m : ℂ) := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (m : ℂ)).const_mul P
    have h := ((Complex.hasDerivAt_sin (P * m)).comp (m : ℂ) hlin).tendsto_slope
    simpa only [Function.comp_apply, slope_fun_def_field, hsin, sub_zero, hcos,
      mul_comm ((-1 : ℂ) ^ m)] using h
  have he : Continuous (fun s : ℂ => Complex.exp ((Real.log (-ζ.1) : ℂ) * s)) := by fun_prop
  have hcoef : Tendsto (fun s => -P / (Complex.sin (P * s) / (s - m))) (𝓝[≠] (m : ℂ))
      (𝓝 (-P / (P * (-1) ^ m))) :=
    tendsto_const_nhds.div hslope (mul_ne_zero hP (pow_ne_zero _ (by norm_num)))
  have h := hcoef.mul (he.continuousAt (x := (m : ℂ))).continuousWithinAt
  have hval : -P / (P * (-1 : ℂ) ^ m) * Complex.exp ((Real.log (-ζ.1) : ℂ) * (m : ℂ)) =
      -((ζ.1 : ℂ) ^ m) := by
    rw [mul_comm (↑(Real.log (-ζ.1)) : ℂ), Complex.exp_nat_mul, ← Complex.ofReal_exp,
      Real.exp_log (neg_pos.mpr ζ.2), Complex.ofReal_neg, neg_div, div_mul_cancel_left₀ hP,
      ← inv_pow, inv_neg, inv_one, neg_mul, ← mul_pow, neg_one_mul, neg_neg]
  rw [← hval]
  apply h.congr'
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [← sub_neg_eq_add (1 : ℂ) s, Complex.Gamma_mul_Gamma_one_sub, mul_neg, Complex.sin_neg,
    div_neg, div_div_eq_mul_div]
  ring

/-- At an integer, the local residue in BCF `gammasumlemma`
for `gwwprimeeqn` is the negative of the discrete summand in `abgKernel`. -/
theorem qLaplace_mellinBarnes_residue (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (ζ : Iio (0 : ℝ)) (w w' : ℂ) (m : ℕ) (hP : ∀ k : ℕ, 1 - w * (q.1 : ℂ) ^ k ≠ 0)
    (hsep : (q.1 : ℂ) ^ m * w - w' ≠ 0) :
    let z := fun s : ℂ => Complex.exp ((Real.log q.1 : ℂ) * s) * w
    let g := fun s =>
      Complex.exp ((γ.1 : ℂ) * (z s - w)) / (z s - w') *
        (qPochhammerInf q (z s) / qPochhammerInf q w) ^ (N + 1)
    Tendsto (fun s : ℂ => (s - m) * (Complex.Gamma (-s) * Complex.Gamma (1 + s) *
      Complex.exp ((Real.log (-ζ.1) : ℂ) * s) * g s)) (𝓝[≠] (m : ℂ))
      (𝓝 (-((ζ.1 : ℂ) ^ m) * (∏ k ∈ Finset.range m,
        Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * (w * (q.1 : ℂ) ^ k)) /
          (1 - w * (q.1 : ℂ) ^ k) ^ (N + 1)) / ((q.1 : ℂ) ^ m * w - w'))) := by
  intro z g
  have hz : z m = (q.1 : ℂ) ^ m * w := by
    dsimp only [z]
    rw [mul_comm (↑(Real.log q.1) : ℂ), Complex.exp_nat_mul, ← Complex.ofReal_exp,
      Real.exp_log q.2.1]
  -- Only the gamma factor is singular here, since the Cauchy denominator has a gap.
  have hzc : Continuous z := by dsimp only [z]; fun_prop
  have hg : ContinuousAt g (m : ℂ) := by
    have hnum : Continuous fun s => Complex.exp ((γ.1 : ℂ) * (z s - w)) :=
      ((hzc.sub continuous_const).const_mul _).cexp
    have hden : ContinuousAt (fun s => z s - w') (m : ℂ) :=
      (hzc.sub continuous_const).continuousAt
    have hratio := ((continuous_qPochhammerInf q).comp hzc).div_const (qPochhammerInf q w)
    exact (hnum.continuousAt.div hden (by simpa only [hz] using hsep)).mul
      (hratio.pow (N + 1)).continuousAt
  have hval : g m = (∏ k ∈ Finset.range m,
      Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * (w * (q.1 : ℂ) ^ k)) /
        (1 - w * (q.1 : ℂ) ^ k) ^ (N + 1)) / ((q.1 : ℂ) ^ m * w - w') := by
    dsimp only [g]
    rw [hz, qLaplace_abgKernel_product N q γ w m hP, mul_div_right_comm,
      mul_comm w ((q.1 : ℂ) ^ m)]
  simpa only [hval, mul_assoc, mul_div_assoc] using
    (mellinBarnes_gamma_residue ζ m).mul hg.continuousWithinAt

/-- The contour witnesses from BCF `contoursrem` supply both denominator
guards for the residue of `gwwprimeeqn` at each positive integer. -/
theorem qLaplaceContour_mellinBarnes_residue (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (ζ : Iio (0 : ℝ)) (a : Ioo (0 : ℝ) 1) (r r' : ℝ) (n : ℕ) :
    let w := (qLaplaceContour a.1 r).1
    let w' := (qLaplaceContour a.1 r').1
    let m := n + 1
    let z := fun s : ℂ => Complex.exp ((Real.log q.1 : ℂ) * s) * w
    let g := fun s =>
      Complex.exp ((γ.1 : ℂ) * (z s - w)) / (z s - w') *
        (qPochhammerInf q (z s) / qPochhammerInf q w) ^ (N + 1)
    Tendsto (fun s : ℂ => (s - m) * (Complex.Gamma (-s) * Complex.Gamma (1 + s) *
      Complex.exp ((Real.log (-ζ.1) : ℂ) * s) * g s)) (𝓝[≠] (m : ℂ))
      (𝓝 (-((ζ.1 : ℂ) ^ m) * (∏ k ∈ Finset.range m,
        Complex.exp ((γ.1 : ℂ) * ((q.1 : ℂ) - 1) * (w * (q.1 : ℂ) ^ k)) /
          (1 - w * (q.1 : ℂ) ^ k) ^ (N + 1)) / ((q.1 : ℂ) ^ m * w - w'))) := by
  intro w w' m z g
  obtain ⟨_, d, _, _, δ, _, hd, _, _, _, _, hgeometry⟩ := exists_qLaplaceContour_parameters q a
  have hT : 0 < Real.tan (Real.pi / 8) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hinteger (k : ℕ) (hk : 0 < k) :=
    (hgeometry r).2.2 (k : ℂ)
      (by simpa only [Complex.natCast_re] using
        ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans (by exact_mod_cast hk : 1 ≤ (k : ℝ))))
      (Or.inr (by simpa only [Complex.natCast_im, abs_zero] using (hgeometry r).2.1.le))
  have hpow (k : ℕ) :
      Complex.exp ((Real.log q.1 : ℂ) * (k : ℂ)) = (q.1 : ℂ) ^ k := by
    rw [mul_comm, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log q.2.1]
  apply qLaplace_mellinBarnes_residue N q γ ζ w w' m
  · intro k hzero
    have heq : w * (q.1 : ℂ) ^ k = 1 := (sub_eq_zero.mp hzero).symm
    by_cases hk : k = 0
    · -- The uncontracted V meets the real axis at its vertex a, below 1.
      have hw : w = 1 := by simpa only [hk, pow_zero, mul_one] using heq
      have him := congrArg Complex.im hw
      have hre := congrArg Complex.re hw
      have hs : 0 < Real.sin (Real.pi / 8) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      simp only [w, qLaplaceContour, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_sub, Complex.one_im] at him
      have hr : r = 0 := (mul_eq_zero.mp (neg_eq_zero.mp him)).resolve_left hs.ne'
      simp only [w, qLaplaceContour, hr, abs_zero, mul_zero, add_zero, Complex.sub_re,
        Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, sub_zero,
        Complex.one_re] at hre
      exact a.2.2.ne hre
    · -- The contracted positive powers lie to the left of the V.
      have h := (hinteger k (Nat.pos_of_ne_zero hk)).1
      rw [hpow, mul_comm ((q.1 : ℂ) ^ k), ← show w = (qLaplaceContour a.1 r).1 by rfl,
        heq, Complex.one_re, Complex.one_im, abs_zero] at h
      exact (add_pos (mul_pos (sub_pos.mpr a.2.2) hT) hd).not_ge h
  · have h := (hinteger m (by dsimp only [m]; omega)).2.2.2 r'
    rw [hpow] at h
    exact norm_pos_iff.mp ((div_pos hd (by positivity : 0 < 1 + Real.tan (Real.pi / 8))).trans_le h)

end KPZErgodicity.GridTail
end

section
open Complex MeasureTheory Finset Function
open scoped Topology BigOperators
open KPZErgodicity.GridTail PathLaws.Polymer.OCY

noncomputable section

open Filter Set

private abbrev mbV (f : ℂ → ℂ) (x t : ℝ) := f (x + t * I) * I
private abbrev mbH (f : ℂ → ℂ) (t x : ℝ) := f (x + t * I)

/-- In BCF `gammasumlemma`, shift the vertical edge of a finite rectangle
across a single integer. The downward return edge gives a clockwise circuit. -/
private theorem mbRectangle {b a δ y : ℝ} (hby : b < y) (hya : y < a) (hδ : 0 < δ)
    {U : Set ℂ} (hU : IsOpen U)
    (hrect : ∀ x ∈ Icc b a, ∀ t ∈ Icc (-δ) δ, (x : ℂ) + t * I ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U \ {(y : ℂ)})) {c : ℂ}
    (hc : Tendsto (fun s => (s - y) * f s) (𝓝[≠] (y : ℂ)) (𝓝 c)) :
    IntervalIntegrable (mbV f b) volume (-δ) δ ∧ IntervalIntegrable (mbV f a) volume (-δ) δ ∧
    IntervalIntegrable (mbH f δ) volume b a ∧ IntervalIntegrable (mbH f (-δ)) volume b a ∧
    (∫ t in -δ..δ, mbV f b t) - (∫ t in -δ..δ, mbV f a t) +
      (∫ x in b..a, mbH f δ x) - (∫ x in b..a, mbH f (-δ) x) = -vC * c := by
  classical
  have hba := (hby.trans hya).le
  have hy : (y : ℂ) ∈ U := by
    simpa using hrect y ⟨hby.le,hya.le⟩ 0 ⟨neg_nonpos.mpr hδ.le,hδ.le⟩
  -- Remove the pole by updating its numerator at the center.
  let g := Function.update (fun s : ℂ => (s - y) * f s) (y : ℂ) c
  have hg : DifferentiableOn ℂ g U := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hy)).mp
    refine ⟨?_, continuousAt_update_same.mpr hc⟩
    exact ((differentiableOn_id.sub_const (y : ℂ)).mul hf).congr fun z hz =>
      Function.update_of_ne hz.2 _ _
  have he (z : ℂ) (hz : z ≠ y) : g z / (z - y) = f z := by
    rw [show g z = (z - y) * f z from Function.update_of_ne hz _ _, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]
  have hv (x : ℝ) (hx : x ∈ Icc b a) (hne : x ≠ y) :
      IntervalIntegrable (mbV f x) volume (-δ) δ := by
    have hw : Continuous (fun t : ℝ => (x : ℂ) + t * I) := by fun_prop
    exact ((hf.continuousOn.comp hw.continuousOn (s := Icc (-δ) δ)
      fun t ht => ⟨hrect x hx t ht, fun e => hne (by simpa using congrArg Complex.re e)⟩).mul
        continuousOn_const).intervalIntegrable_of_Icc (neg_le_self hδ.le)
  have hb := hv b (left_mem_Icc.mpr hba) hby.ne
  have ha := hv a (right_mem_Icc.mpr hba) hya.ne'
  let H := fun z : ℂ => ∫ x : ℝ in b..a, dslope g y (x + z)
  let L := fun z : ℂ => log (a + z - y) - log (y - (b + z))
  let D := fun t : ℝ => H (t * I) + g y * L (t * I)
  have hs (t : ℝ) (ht : t ∈ Icc (-δ) δ) := horizontal_derivative hba hU
    ((Complex.differentiableOn_dslope (hU.mem_nhds hy)).mpr hg)
    (z := t * I) (fun x hx => hrect x hx t ht)
  -- Opposite logarithm branches give a continuous primitive for the difference of the sides.
  have hd (t : ℝ) (ht : t ∈ Icc (-δ) δ) : HasDerivAt D (mbV f a t - mbV f b t) t := by
    let z := (t : ℂ) * I
    have h₁ : (a : ℂ) + z - y ∈ slitPlane := Or.inl (by simpa [z] using sub_pos.mpr hya)
    have h₂ : (y : ℂ) - (b + z) ∈ slitPlane := Or.inl (by simpa [z] using sub_pos.mpr hby)
    have hl : HasDerivAt L (((a : ℂ) + z - y)⁻¹ - ((b : ℂ) + z - y)⁻¹) z := by
      have hl := (((hasDerivAt_id z).const_add (a : ℂ)).sub_const (y : ℂ)).clog h₁
      have hr := (((hasDerivAt_id z).const_add (b : ℂ)).const_sub (y : ℂ)).clog h₂
      simpa only [id_eq, ← neg_sub ((b : ℂ) + z) (y : ℂ), neg_div_neg_eq, one_div] using! hl.sub hr
    have hna := sub_ne_zero.mp (slitPlane_ne_zero h₁)
    have hnb := (sub_ne_zero.mp (slitPlane_ne_zero h₂)).symm
    have hh := (hs t ht).2.add (hl.const_mul (g y))
    have hz : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).comp_ofReal
    have hh' := hh.comp t hz
    unfold mbV
    rw [← he _ hna, ← he _ hnb, ← log_slope_sub hna, ← log_slope_sub hnb]
    convert hh' using 1
    · rfl
    unfold z
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := D) (f' := fun t => mbV f a t - mbV f b t) (fun t ht =>
      hd t (by rwa [uIcc_of_le (neg_le_self hδ.le)] at ht)) (ha.sub hb)
  rw [intervalIntegral.integral_sub ha hb] at hFTC
  have hj (t : ℝ) (ht : t ∈ Icc (-δ) δ) (hn : t ≠ 0) :
      IntervalIntegrable (mbH f t) volume b a ∧
      D t = (∫ x in b..a, mbH f t x) + c * (if 0 < t then (Real.pi : ℂ) * I else -(Real.pi : ℂ) * I) := by
    have hi := horizontal_jump (y := (y : ℂ)) (z := (t : ℂ) * I) (by simpa) (hs t ht).1
    have hfun : (fun x : ℝ => g (x + t * I) / (x + t * I - y)) = mbH f t := by
      funext x
      exact he _ fun e => hn (by simpa using congrArg Complex.im e)
    rw [hfun] at hi
    simpa only [D, H, L, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      show g y = c from Function.update_self _ _ _] using hi
  obtain ⟨hu,hu'⟩ := hj δ (right_mem_Icc.mpr (neg_le_self hδ.le)) hδ.ne'
  obtain ⟨hl,hl'⟩ := hj (-δ) (left_mem_Icc.mpr (neg_le_self hδ.le)) (neg_ne_zero.mpr hδ.ne')
  refine ⟨hb,ha,hu,hl,?_⟩
  rw [hu',hl', ite_eq_left hδ, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hδ.le))] at hFTC
  unfold vC
  linear_combination -hFTC

private def mbZ (q : QParameter) (w s : ℂ) := exp ((Real.log q.1 : ℂ) * s) * w

private def mbBody (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a r r' : ℝ) (s : ℂ) :=
  let w := vPoint a r
  let z := mbZ q w s
  Gamma (-s) * Gamma (1 + s) * exp ((Real.log (-ζ.1) : ℂ) * s) *
    (exp ((γ.1 : ℂ) * (z - w)) / (z - vPoint a r') *
      (qPochhammerInf q z / qPochhammerInf q w) ^ (N + 1)) * (vTangent r / vC ^ 2)

private theorem mbBody_pullback (N : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a r r' : ℝ) (R δ : ℝ → ℝ) (t : ℝ) :
    let s := mellinBarnesLine (R r) (δ r) t
    qFredholmIntegrand N q γ ζ a R δ r r' t = mbBody N q γ ζ a r r' s.1 * s.2 := by
  intro s
  simp only [qFredholmIntegrand, mbBody, mbZ, vPoint, vC, s,
    show vTangent r = (qLaplaceContour a r).2 from rfl, div_eq_mul_inv]
  ring

private def mbCell (q : QParameter) (w w' : ℂ) (m : ℕ) :=
  {s : ℂ | |s.re - m| < 1 ∧ mbZ q w s - w' ≠ 0}

private theorem mbCell_diff (N m : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a r r' : ℝ) :
    DifferentiableOn ℂ (mbBody N q γ ζ a r r')
      (mbCell q (vPoint a r) (vPoint a r') m \ {(m : ℂ)}) := by
  intro s hs
  have hsin : sin ((Real.pi : ℂ) * -s) ≠ 0 := by
    intro he
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp he
    rw [mul_comm] at hk
    have h := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hk
    have heq : s = ((-k : ℤ) : ℂ) := by rw [Int.cast_neg, ← h, neg_neg]
    have hlt := hs.1.1
    rw [heq, Complex.intCast_re, ← Int.cast_natCast (R := ℝ) m, ← Int.cast_sub, ← Int.cast_abs] at hlt
    have hi : |(-k) - (m : ℤ)| < 1 := by exact_mod_cast hlt
    have hk' : -k = (m : ℤ) := by rw [abs_lt] at hi; omega
    exact hs.2 (by simpa only [Set.mem_singleton_iff, hk', Int.cast_natCast] using heq)
  have hG : DifferentiableAt ℂ (fun s => Gamma (-s) * Gamma (1+s)) s := by
    simp_rw [← sub_neg_eq_add (1 : ℂ), Complex.Gamma_mul_Gamma_one_sub]
    exact (differentiableAt_const _).div
      ((differentiableAt_id.neg.const_mul (Real.pi : ℂ)).csin) hsin
  let w := vPoint a r
  have hz : DifferentiableAt ℂ (mbZ q w) s := by unfold mbZ; fun_prop
  have hP := (differentiable_qPochhammerInf q _).comp s hz
  exact (((hG.mul ((differentiableAt_id.const_mul (Real.log (-ζ.1) : ℂ)).cexp)).mul
    ((((hz.sub_const w).const_mul (γ.1 : ℂ)).cexp.div (hz.sub_const (vPoint a r')) hs.1.2).mul
      ((hP.div_const (qPochhammerInf q w)).pow (N+1)))).mul_const
        (vTangent r / vC ^ 2)).differentiableWithinAt

private abbrev mbEdge (n : ℕ) := (n : ℝ) + 1/2

private theorem mbStep (N n : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a : VVertex) (r r' δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → mbZ q (vPoint a.1 r) s - vPoint a.1 r' ≠ 0) :
    let f := mbBody N q γ ζ a.1 r r'
    let b := mbEdge n
    let d := mbEdge (n+1)
    IntervalIntegrable (mbV f b) volume (-δ) δ ∧ IntervalIntegrable (mbV f d) volume (-δ) δ ∧
    IntervalIntegrable (mbH f δ) volume b d ∧ IntervalIntegrable (mbH f (-δ)) volume b d ∧
    (∫ t in -δ..δ, mbV f b t) - (∫ t in -δ..δ, mbV f d t) +
      (∫ x in b..d, mbH f δ x) - (∫ x in b..d, mbH f (-δ) x) =
      vAbg q (vBody N q γ) a.1 ζ.1 (n,r) (0,r') := by
  intro f b d
  let w := vPoint a.1 r
  let w' := vPoint a.1 r'
  let y : ℝ := (n+1 : ℕ)
  let U := mbCell q w w' (n+1)
  have hU : IsOpen U := by
    exact (isOpen_lt (by fun_prop : Continuous fun s : ℂ => |s.re - ((n+1 : ℕ) : ℝ)|)
      continuous_const).inter (isOpen_ne_fun (by unfold mbZ; fun_prop :
        Continuous fun s => mbZ q w s - w') continuous_const)
  have hby : b < y := by simp [b, y, mbEdge]; norm_num
  have hyd : y < d := by simp [d, y, mbEdge]
  have hrect (x) (hx : x ∈ Icc b d) (t) (ht : t ∈ Icc (-δ) δ) : (x : ℂ) + t * I ∈ U := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    simp only [b,d,mbEdge,Nat.cast_add,Nat.cast_one,Set.mem_Icc] at hx
    constructor
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, Nat.cast_add, Nat.cast_one, abs_lt]
      constructor <;> linarith
    · apply hsep
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
        linarith
      · simpa using abs_le.mpr ht
  have hd : DifferentiableOn ℂ f (U \ {(y : ℂ)}) := by
    rw [show (y : ℂ) = ((n+1 : ℕ) : ℂ) from Complex.ofReal_natCast _]
    exact mbCell_diff N (n+1) q γ ζ a.1 r r'
  have hr := (qLaplaceContour_mellinBarnes_residue N q γ ζ a r r' n).mul_const (vTangent r / vC ^ 2)
  rw [← Complex.ofReal_natCast (n+1)] at hr
  simp only [mul_assoc] at hr
  have h := mbRectangle hby hyd hδ hU hrect hd (by
    simpa only [f, mbBody, mbZ, vPoint, y, mul_assoc] using hr :
      Tendsto (fun s => (s - (y : ℂ)) * f s) (𝓝[≠] (y : ℂ)) (𝓝 _))
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans ?_⟩
  have hC : vC ≠ 0 := by unfold vC; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  simp only [vAbg, vRow, vBody, mul_comm ((q.1 : ℂ) ^ _) (vPoint a.1 r), vPoint, div_eq_mul_inv]
  rw [← mul_assoc, ← mul_assoc]
  field_simp

/-- The finite residue sum of BCF `gammasumlemma` for `gwwprimeeqn`.
The artificial vertical edges at the half-integers cancel in pairs. -/
private theorem mbFinite (N n : ℕ) (q : QParameter) (γ : PositiveTime) (ζ : Iio (0 : ℝ))
    (a : VVertex) (r r' δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → mbZ q (vPoint a.1 r) s - vPoint a.1 r' ≠ 0) :
    let f := mbBody N q γ ζ a.1 r r'
    let b := mbEdge 0
    let d := mbEdge n
    IntervalIntegrable (mbV f b) volume (-δ) δ ∧ IntervalIntegrable (mbV f d) volume (-δ) δ ∧
    IntervalIntegrable (mbH f δ) volume b d ∧ IntervalIntegrable (mbH f (-δ)) volume b d ∧
    (∫ t in -δ..δ, mbV f b t) - (∫ t in -δ..δ, mbV f d t) +
      (∫ x in b..d, mbH f δ x) - (∫ x in b..d, mbH f (-δ) x) =
      ∑ j ∈ Finset.range n, vAbg q (vBody N q γ) a.1 ζ.1 (j,r) (0,r') := by
  induction n with
  | zero =>
    have hi := (mbStep N 0 q γ ζ a r r' δ hδ hsep).1
    exact ⟨hi, hi, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨hb, _, hu, hl, he⟩ := ih
    obtain ⟨_, hd, hu', hl', he'⟩ := mbStep N n q γ ζ a r r' δ hδ hsep
    refine ⟨hb, hd, hu.trans hu', hl.trans hl', ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hu hu',
      ← intervalIntegral.integral_add_adjacent_intervals hl hl', Finset.sum_range_succ]
    linear_combination he + he'

-- Partial sums give a limit of the rectangular contours, with the same two integrable
-- horizontal segments and two vertical edges at every truncation.
private theorem mbRectangles_tendsto (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (a : VVertex) (ζ : Iio (0 : ℝ)) (hζ : |ζ.1| < oneGap a.1 ^ (N+1))
    (r r' δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ s : ℂ, 1 / 2 ≤ s.re → |s.im| ≤ δ → mbZ q (vPoint a.1 r) s - vPoint a.1 r' ≠ 0) :
    let f := mbBody N q γ ζ a.1 r r'
    let b := mbEdge 0
    let K := vAbg q (vBody N q γ) a.1 ζ.1
    (∀ n, IntervalIntegrable (mbV f (mbEdge n)) volume (-δ) δ ∧
      IntervalIntegrable (mbH f δ) volume b (mbEdge n) ∧
      IntervalIntegrable (mbH f (-δ)) volume b (mbEdge n)) ∧
    Summable (fun n : ℕ => K (n,r) (0,r')) ∧
    Tendsto (fun n => (∫ t in -δ..δ, mbV f b t) - (∫ t in -δ..δ, mbV f (mbEdge n) t) +
      (∫ x in b..mbEdge n, mbH f δ x) - (∫ x in b..mbEdge n, mbH f (-δ) x)) atTop
      (𝓝 (∑' n : ℕ, K (n,r) (0,r'))) := by
  intro f b K
  have hi (n) := (mbFinite N n q γ ζ a r r' δ hδ hsep).2
  have hs := (qWhittaker_abg_fredholm N q γ a ζ hζ).2.1 r r'
  refine ⟨fun n => ⟨(hi n).1, (hi n).2.1, (hi n).2.2.1⟩, hs, ?_⟩
  exact hs.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun n => (hi n).2.2.2.symm)

end
end
