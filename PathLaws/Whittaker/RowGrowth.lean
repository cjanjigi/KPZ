module

public import PathLaws.Whittaker.Defs
public import PathLaws.Polymer.OCY.TodaWhittaker
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.OCY
open KPZErgodicity.GridTail

namespace PathLaws.Whittaker

noncomputable section

private def rowDistance (m M u : ℝ) : ℝ := max 0 (max (m - u) (u - M))

private theorem rowDistance_nonneg (m M u : ℝ) : 0 ≤ rowDistance m M u :=
  le_max_left _ _

private def rowTail (d : ℕ) : ℝ → ℝ :=
  (Set.Ioi 0).indicator (fun r => (1 + r) ^ d * Real.exp (-r))

private theorem rowTail_nonneg (d : ℕ) (r : ℝ) : 0 ≤ rowTail d r := by
  by_cases hr : r ∈ Set.Ioi (0 : ℝ)
  · rw [rowTail, Set.indicator_of_mem hr]
    have hr' : 0 < r := hr
    positivity
  · rw [rowTail, Set.indicator_of_notMem hr]

private theorem integrable_rowTail (d : ℕ) : Integrable (rowTail d) := by
  -- On the positive half-line the tail is a translated and scaled Euler integrand.
  let g : ℝ → ℝ := (Set.Ioi 0).indicator (fun v => Real.exp (-v) * v ^ d)
  have hg : Integrable g := by
    have h := Real.GammaIntegral_convergent (s := (d : ℝ) + 1) (by positivity)
    rw [add_sub_cancel_right] at h
    simp only [Real.rpow_natCast] at h
    exact h.integrable_indicator measurableSet_Ioi
  have hshift : Integrable (fun r => Real.exp 1 * g (r + 1)) :=
    ((measurePreserving_add_right (volume : Measure ℝ) 1).integrable_comp_of_integrable
      hg).const_mul _
  refine (hshift.indicator (measurableSet_Ioi (a := (0 : ℝ)))).congr (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ Set.Ioi (0 : ℝ)
  · have hr' : 0 < r := hr
    have hr1 : r + 1 ∈ Set.Ioi (0 : ℝ) := by
      change 0 < r + 1
      positivity
    simp only [rowTail, Set.indicator_of_mem hr, g, Set.indicator_of_mem hr1]
    rw [← mul_assoc, ← Real.exp_add, show 1 + -(r + 1) = -r by ring]
    ring
  · simp only [rowTail, Set.indicator_of_notMem hr]

private def rowWeight (m M : ℝ) (d : ℕ) (u : ℝ) : ℝ :=
  (1 + rowDistance m M u) ^ d * Real.exp (-rowDistance m M u)

private theorem rowWeight_nonneg (m M : ℝ) (d : ℕ) (u : ℝ) : 0 ≤ rowWeight m M d u :=
  mul_nonneg (pow_nonneg (by linarith [rowDistance_nonneg m M u]) _) (Real.exp_pos _).le

private theorem rowWeight_split (m M : ℝ) (hmM : m ≤ M) (d : ℕ) (u : ℝ) :
    rowWeight m M d u = (Set.Icc m M).indicator (fun _ => (1 : ℝ)) u +
      rowTail d (u - M) + rowTail d (m - u) := by
  by_cases hlo : m ≤ u
  · by_cases hhi : u ≤ M
    · have hr : rowDistance m M u = 0 :=
        max_eq_left (max_le (sub_nonpos.mpr hlo) (sub_nonpos.mpr hhi))
      simp [rowWeight, hr, rowTail, Set.indicator, hlo, hhi, not_lt.mpr hlo, not_lt.mpr hhi]
    · have hMu : M < u := lt_of_not_ge hhi
      have hr : rowDistance m M u = u - M := by
        unfold rowDistance
        rw [max_eq_right (show m - u ≤ u - M by linarith),
          max_eq_right (sub_nonneg.mpr hMu.le)]
      simp [rowWeight, hr, rowTail, Set.indicator, hhi, hMu, not_lt.mpr hlo]
  · have hum : u < m := lt_of_not_ge hlo
    have huM : u ≤ M := hum.le.trans hmM
    have hr : rowDistance m M u = m - u := by
      unfold rowDistance
      rw [max_eq_left (show u - M ≤ m - u by linarith),
        max_eq_right (sub_nonneg.mpr hum.le)]
    simp [rowWeight, hr, rowTail, Set.indicator, hlo, hum, not_lt.mpr huM]

private theorem rowWeight_integral (m M : ℝ) (hmM : m ≤ M) (d : ℕ) :
    Integrable (rowWeight m M d) ∧
      (∫ u, rowWeight m M d u) = M - m + 2 * (∫ r, rowTail d r) ∧
      Integrable (rowTail d) := by
  -- The plateau contributes its length. Translations and reflection preserve the tail integrals.
  let p : ℝ → ℝ := (Set.Icc m M).indicator (fun _ => 1)
  have hp : Integrable p :=
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc m M))
      |>.integrable_indicator measurableSet_Icc
  have hpi : (∫ u, p u) = M - m := by
    simp [p, integral_indicator measurableSet_Icc, measureReal_def, Real.volume_Icc,
      sub_nonneg.mpr hmM]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-M)
  let e' : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight m)
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume (-M)
  have he' : MeasurePreserving e' volume volume :=
    (measurePreserving_add_right volume m).comp (Measure.measurePreserving_neg volume)
  have hright (u : ℝ) : e u = u - M := by
    change u + -M = u - M
    rw [sub_eq_add_neg]
  have hleft (u : ℝ) : e' u = m - u := by
    change -u + m = m - u
    ring
  have ht := integrable_rowTail d
  have htr : Integrable (fun u => rowTail d (e u)) := he.integrable_comp_of_integrable ht
  have htl : Integrable (fun u => rowTail d (e' u)) := he'.integrable_comp_of_integrable ht
  have hsplit : rowWeight m M d = fun u => p u + rowTail d (e u) + rowTail d (e' u) := by
    funext u
    rw [hright, hleft]
    exact rowWeight_split m M hmM d u
  refine ⟨hsplit ▸ (hp.add htr).add htl, ?_, ht⟩
  have hsum : Integrable (fun u => p u + rowTail d (e u)) := hp.add htr
  rw [hsplit, integral_add hsum htl, integral_add hp htr, hpi,
    he.integral_comp' (rowTail d), he'.integral_comp' (rowTail d)]
  ring

private theorem gap_add_distance_le_energy (m M a b u : ℝ) (ha : a ≤ M) (hb : m ≤ b) :
    Real.exp ((b - a) / 2) + rowDistance m M u ≤
      Real.exp (u - a) + Real.exp (b - u) := by
  -- The first half of the edge energy controls the half-gap by AM–GM.
  let p := Real.exp ((u - a) / 2)
  let q := Real.exp ((b - u) / 2)
  have hp : p ^ 2 = Real.exp (u - a) := by
    dsimp [p]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq : q ^ 2 = Real.exp (b - u) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpq : p * q = Real.exp ((b - a) / 2) := by
    dsimp [p, q]
    rw [← Real.exp_add]
    congr 1
    ring
  have hgap : 2 * Real.exp ((b - a) / 2) ≤ Real.exp (u - a) + Real.exp (b - u) := by
    rw [← hpq, ← hp, ← hq]
    simpa only [mul_assoc] using two_mul_le_add_sq p q
  -- The second half controls the distance to the top-row interval on either tail.
  have hd : rowDistance m M u ≤ (Real.exp (u - a) + Real.exp (b - u)) / 2 := by
    unfold rowDistance
    have hlo : 2 * (m - u) ≤ Real.exp (b - u) :=
      Real.two_mul_le_exp.trans (Real.exp_le_exp.mpr (sub_le_sub_right hb u))
    have hhi : 2 * (u - M) ≤ Real.exp (u - a) :=
      Real.two_mul_le_exp.trans (Real.exp_le_exp.mpr (sub_le_sub_left ha u))
    exact max_le (by positivity)
      (max_le (by linarith only [hlo, Real.exp_pos (u - a)])
        (by linarith only [hhi, Real.exp_pos (b - u)]))
  linarith only [hgap, hd]

private theorem lowerRow_span_le_prod {N : ℕ} (z : TodaState N) (m M : ℝ) (hmM : m ≤ M) :
    1 + rowSpan z ≤ 2 * (1 + (M - m)) *
      ∏ j, (1 + rowDistance m M (z j)) := by
  -- Every distance is bounded by the product minus one.
  let P : ℝ := ∏ j, (1 + rowDistance m M (z j))
  have hfactor (j : Fin (N + 1)) : 1 ≤ 1 + rowDistance m M (z j) :=
    le_add_of_nonneg_right (rowDistance_nonneg _ _ _)
  have hP : 1 ≤ P := Finset.one_le_prod₀ (fun j _ => hfactor j)
  have hd (j : Fin (N + 1)) : 1 + rowDistance m M (z j) ≤ P := by
    simpa only [max_eq_left (hfactor _)] using
      Finset.le_prod_max_one (Finset.mem_univ j) (fun k => 1 + rowDistance m M (z k))
  have htop : Finset.univ.sup' Finset.univ_nonempty z ≤ M + (P - 1) := by
    apply Finset.sup'_le
    intro j _
    have hj : z j - M ≤ rowDistance m M (z j) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith only [hj, hd j]
  have hbottom : m - (P - 1) ≤ Finset.univ.inf' Finset.univ_nonempty z := by
    apply Finset.le_inf'
    intro j _
    have hj : m - z j ≤ rowDistance m M (z j) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hj, hd j]
  change 1 + (Finset.univ.sup' Finset.univ_nonempty z -
    Finset.univ.inf' Finset.univ_nonempty z) ≤ 2 * (1 + (M - m)) * P
  have hmul := mul_nonneg (sub_nonneg.mpr hmM) (sub_nonneg.mpr hP)
  nlinarith only [htop, hbottom, hmM, hmul]

private theorem rowSpan_nonneg {N : ℕ} (z : TodaState N) : 0 ≤ rowSpan z :=
  sub_nonneg.mpr ((Finset.inf'_le z (Finset.mem_univ 0)).trans
    (Finset.le_sup' z (Finset.mem_univ 0)))

private theorem continuous_lambdaKernel {N : ℕ} (y : ℝ) (x : TodaState (N + 1)) :
    Continuous (lambdaKernel N y x) := by
  unfold lambdaKernel trace
  fun_prop

private theorem lambdaKernel_norm (N : ℕ) (y : ℝ) (x : TodaState (N + 1)) (z : TodaState N) :
    ‖lambdaKernel N y x z‖ = Real.exp (-(∑ j : Fin (N + 1),
      (Real.exp (z j - x j.castSucc) + Real.exp (x j.succ - z j)))) := by
  simp only [lambdaKernel, Complex.norm_exp, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero, zero_sub]

/-- The right row action on polynomially growing data, Astra (L), correcting Kozlowski's
`definition domaine pour bonnes bornes operateur Lambda N`. -/
theorem lambda_right_polynomial (N d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (x : TodaState (N + 1)) (f : TodaState N → ℂ) (A : ℝ),
      0 ≤ A → AEStronglyMeasurable f volume →
      (∀ᵐ z ∂(volume : Measure (TodaState N)), ‖f z‖ ≤ A * (1 + rowSpan z)^d) →
      Integrable (fun z => lambdaKernel N y x z * f z) ∧
      ‖∫ z, lambdaKernel N y x z * f z‖ ≤
        A * C * (1 + rowSpan x)^(d + N + 1) * Real.exp (-rowGaps N x) := by
  let B : ℝ := ∫ r, rowTail d r
  have hB : 0 ≤ B := integral_nonneg (rowTail_nonneg d)
  let C : ℝ := 2 ^ d * (1 + 2 * B) ^ (N + 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro y x f A hA hf hbound
  let m := Finset.univ.inf' Finset.univ_nonempty x
  let M := Finset.univ.sup' Finset.univ_nonempty x
  have hlo (i : Fin (N + 2)) : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
  have hhi (i : Fin (N + 2)) : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
  have hspan : 0 ≤ rowSpan x := rowSpan_nonneg x
  have hmM : m ≤ M := (hlo 0).trans (hhi 0)
  let K := A * (2 * (1 + rowSpan x)) ^ d * Real.exp (-rowGaps N x)
  let G : TodaState N → ℝ := fun z => K * ∏ j, rowWeight m M d (z j)
  -- The product majorant is integrable by the one-dimensional plateau and tail estimate.
  obtain ⟨hw, hwint, _⟩ := rowWeight_integral m M hmM d
  have hprod : Integrable (fun z : TodaState N => ∏ j, rowWeight m M d (z j)) :=
    Integrable.fintype_prod (fun _ => hw)
  have hG : Integrable G := hprod.const_mul K
  -- Split the edge energies, then absorb the input polynomial into the product.
  have hdom : ∀ᵐ z ∂(volume : Measure (TodaState N)), ‖lambdaKernel N y x z * f z‖ ≤ G z := by
    filter_upwards [hbound] with z hz
    let r := fun j : Fin (N + 1) => rowDistance m M (z j)
    let P := ∏ j, (1 + r j)
    have hrows : 1 + rowSpan z ≤ (2 * (1 + rowSpan x)) * P :=
      lowerRow_span_le_prod z m M hmM
    have hdata : ‖f z‖ ≤ A * ((2 * (1 + rowSpan x)) ^ d * P ^ d) := by
      rw [← mul_pow]
      apply hz.trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [rowSpan_nonneg z]) hrows d) hA
    have henergy : rowGaps N x + ∑ j, r j ≤ ∑ j : Fin (N + 1),
        (Real.exp (z j - x j.castSucc) + Real.exp (x j.succ - z j)) := by
      unfold rowGaps
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ =>
        gap_add_distance_le_energy m M (x j.castSucc) (x j.succ) (z j)
          (hhi j.castSucc) (hlo j.succ)
    have hkernel : ‖lambdaKernel N y x z‖ ≤
        Real.exp (-rowGaps N x) * ∏ j, Real.exp (-r j) := by
      rw [lambdaKernel_norm, ← Real.exp_sum, Finset.sum_neg_distrib, ← Real.exp_add,
        ← neg_add, Real.exp_le_exp]
      exact neg_le_neg henergy
    have hprod_nonneg : 0 ≤ ∏ j, Real.exp (-r j) :=
      Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
    rw [norm_mul]
    calc
      _ ≤ (Real.exp (-rowGaps N x) * ∏ j, Real.exp (-r j)) *
            (A * ((2 * (1 + rowSpan x)) ^ d * P ^ d)) :=
        mul_le_mul hkernel hdata (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hprod_nonneg)
      _ = G z := by
        have hwprod : (∏ j, rowWeight m M d (z j)) = P ^ d * ∏ j, Real.exp (-r j) := by
          simp only [rowWeight, Finset.prod_mul_distrib, Finset.prod_pow, P, r]
        dsimp only [G, K]
        rw [hwprod]
        ring
  have hi : Integrable (fun z => lambdaKernel N y x z * f z) :=
    hG.mono' ((continuous_lambdaKernel y x).aestronglyMeasurable.mul hf) hdom
  -- Integrate the majorant coordinate by coordinate, absorbing the plateau into the row span.
  have hmoment : 0 ≤ ∫ u, rowWeight m M d u := integral_nonneg (rowWeight_nonneg m M d)
  have hscale : (∫ u, rowWeight m M d u) ≤ (1 + 2 * B) * (1 + rowSpan x) := by
    rw [hwint]
    change rowSpan x + 2 * B ≤ (1 + 2 * B) * (1 + rowSpan x)
    nlinarith only [mul_nonneg hB hspan]
  refine ⟨hi, ?_⟩
  calc
    ‖∫ z, lambdaKernel N y x z * f z‖ ≤ ∫ z, ‖lambdaKernel N y x z * f z‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, G z := integral_mono_ae hi.norm hG hdom
    _ = K * (∫ u, rowWeight m M d u) ^ (N + 1) := by
      simp only [G, integral_const_mul, integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
    _ ≤ K * ((1 + 2 * B) * (1 + rowSpan x)) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmoment hscale _) (by dsimp [K]; positivity)
    _ = _ := by
      simp only [K, C, mul_pow, pow_add]
      ring

private theorem rowIncrement_castSucc (N : ℕ) (x : TodaState (N + 1))
    (u : TriangleCoordinates N) (z : TodaState N) (k : Fin (N + 1)) :
    whittakerRowIncrement (N + 1) x (triangleCoordinatesEquiv N (u, z)) k.castSucc =
      whittakerRowIncrement N z u k := by
  unfold whittakerRowIncrement
  simp only [Fin.val_castSucc, triangleEntry_coordinate_split]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact triangleEntry_coordinate_split N x u z ⟨k.val - 1, by omega⟩ _

private theorem rowIncrement_last (N : ℕ) (x : TodaState (N + 1))
    (u : TriangleCoordinates N) (z : TodaState N) :
    whittakerRowIncrement (N + 1) x (triangleCoordinatesEquiv N (u, z)) (Fin.last (N + 1)) =
      trace x - trace z := by
  unfold whittakerRowIncrement trace
  simp only [Fin.val_last]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [triangleEntry]
  · apply Finset.sum_congr rfl
    intro i _
    change triangleEntry (N + 1) x (triangleCoordinatesEquiv N (u, z))
      (Fin.last N).castSucc i = z i
    rw [triangleEntry_coordinate_split]
    simp [triangleEntry]

private theorem whittakerFourierIntegrand_succ_split (N : ℕ) (x : TodaState (N + 1))
    (a : TodaState N) (y : ℝ) (u : TriangleCoordinates N) (z : TodaState N) :
    whittakerFourierIntegrand (N + 1) x (Fin.snoc a y) (triangleCoordinatesEquiv N (u, z)) =
      lambdaKernel N y x z * whittakerFourierIntegrand N z a u := by
  -- Split the spectral phase into the lower increments and the last row difference.
  have hphase :
      (∑ k, (Fin.snoc a y : TodaState (N + 1)) k *
          whittakerRowIncrement (N + 1) x (triangleCoordinatesEquiv N (u, z)) k) =
        (∑ k, a k * whittakerRowIncrement N z u k) + y * (trace x - trace z) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, rowIncrement_castSucc, rowIncrement_last]
  -- The accepted energy split separates precisely the same two factors.
  unfold whittakerFourierIntegrand lambdaKernel
  rw [hphase, whittaker_energy_succ_split, ← Complex.exp_add]
  push_cast
  exact congrArg Complex.exp (by ring)

/-- Splitting off the last free row in Kozlowski's Givental pyramid
(`ecriture forme pyramidale fct vp`) yields an absolutely convergent row recursion. -/
theorem givental_succ_lambda (N : ℕ) (x : TodaState (N + 1)) (a : TodaState N) (y : ℝ) :
    Integrable (fun z => lambdaKernel N y x z * giventalIntegral N z a) ∧
    giventalIntegral (N + 1) x (Fin.snoc a y) =
      ∫ z, lambdaKernel N y x z * giventalIntegral N z a := by
  let F : TriangleCoordinates N × TodaState N → ℂ := fun p =>
    whittakerFourierIntegrand (N + 1) x (Fin.snoc a y) (triangleCoordinatesEquiv N p)
  -- The coordinate split transports absolute integrability to product volume.
  have hvolume := triangleCoordinatesEquiv_measurePreserving N
  have hF : Integrable F :=
    hvolume.integrable_comp_of_integrable (integrable_whittaker_fourier _ _ _)
  -- At a fixed lower row the outer kernel is a constant in the inner integral.
  have hinner (z : TodaState N) :
      (∫ u : TriangleCoordinates N, F (u, z)) =
        lambdaKernel N y x z * giventalIntegral N z a := by
    calc
      _ = ∫ u : TriangleCoordinates N, lambdaKernel N y x z *
            whittakerFourierIntegrand N z a u :=
        integral_congr_ae (ae_of_all _ (fun u => whittakerFourierIntegrand_succ_split N x a y u z))
      _ = _ := integral_const_mul _ _
  -- Fubini supplies the outer integrability and identifies the iterated integral.
  refine ⟨hF.integral_prod_right.congr (ae_of_all _ hinner), ?_⟩
  calc
    giventalIntegral (N + 1) x (Fin.snoc a y) = ∫ p, F p :=
      (hvolume.integral_comp' _).symm
    _ = ∫ z : TodaState N, ∫ u : TriangleCoordinates N, F (u, z) := integral_prod_symm F hF
    _ = _ := integral_congr_ae (ae_of_all _ hinner)

end
end PathLaws.Whittaker
