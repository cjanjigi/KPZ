module

public import PathLaws.Whittaker.Defs
import PathLaws.Whittaker.Gustafson
import PathLaws.Whittaker.GustafsonShiftAux
import PathLaws.Whittaker.GammaRatio

@[expose] public section

open Complex Filter MeasureTheory
open PathLaws.Polymer.OCY KPZErgodicity.GridTail
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker

noncomputable section

open GustafsonShiftAux

private lemma distance_le_sum_abs {N : ℕ} (w : TodaState N) :
    spectralDistance w ≤ (N : ℝ) * ∑ i, |w i| := by
  -- Each coordinate appears in exactly N unordered pairs.
  classical
  calc
    spectralDistance w ≤
        ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (|w i| + |w j|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_sub _ _
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, |w i| := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      have hswap : (∑ i, ∑ j, if i < j then |w j| else 0) =
          ∑ i, ∑ j, if j < i then |w i| else 0 := Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ j : Fin (N + 1), if j ≠ i then |w i| else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          rcases lt_trichotomy i j with hij | hij | hij
          · simp [hij, hij.asymm, hij.ne.symm]
          · subst j
            simp
          · simp [hij, hij.asymm, hij.ne]
        _ = _ := by simp only [← Finset.sum_filter, Finset.filter_ne']
    _ = _ := by simp [Finset.mul_sum, nsmul_eq_mul]

private lemma density_exp_bound (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ w : TodaState N,
      |rho w| ≤ C * Real.exp (((Real.pi + δ) * N) * ∑ i, |w i|) := by
  obtain ⟨C, hC, hpair⟩ := pair_bounds hδ
  have hgap (d : ℝ) :
      |d * Real.sinh (Real.pi * d) / Real.pi| ≤ C * Real.exp ((Real.pi + δ) * |d|) := by
    have he : pairFactor ((d : ℂ) * I) = ↑(d * Real.sinh (Real.pi * d) / Real.pi) := by
      unfold pairFactor sineFactor
      rw [← mul_assoc (Real.pi : ℂ), ← ofReal_mul, Complex.sin_mul_I,
        ← ofReal_sinh, ofReal_div, ofReal_mul]
      calc
        _ = -((d : ℂ) * (Real.sinh (Real.pi * d) : ℂ)) * (I * I) / (Real.pi : ℂ) := by ring
        _ = _ := by rw [I_mul_I]; ring
    have hb := (hpair ((d : ℂ) * I) (by simp [mul_re])).1
    simpa only [he, Complex.norm_real, Real.norm_eq_abs, mul_im, ofReal_re, ofReal_im,
      I_im, I_re, mul_one, mul_zero, add_zero] using hb
  let D := max 1 C
  refine ⟨(D ^ (N + 1)) ^ (N + 1), by dsimp [D]; positivity, fun w => ?_⟩
  -- Multiply the reflected pair estimates and spend the strict distance margin.
  unfold rho
  simp only [Finset.abs_prod]
  calc
    _ ≤ ∏ i, ∏ j ∈ Finset.univ.filter (i < ·),
        D * Real.exp ((Real.pi + δ) * |w i - w j|) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      exact fun i _ => Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ =>
        (hgap (w j - w i)).trans (by
          rw [abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
    _ ≤ _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]
      apply mul_le_mul
      · rw [← show (∏ _ : Fin (N + 1), D ^ (N + 1)) = (D ^ (N + 1)) ^ (N + 1) by simp]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
          pow_le_pow_right₀ (le_max_left _ _) (by
            simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin (N + 1)))) (i < ·)))
      · apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (distance_le_sum_abs w) (add_nonneg Real.pi_pos.le hδ.le)
      · positivity
      · positivity

private lemma numerator_continuous (N : ℕ) {r s : ℕ} (A : Fin r → ℂ) (B : Fin s → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    Continuous (gustafsonNumerator A B : TodaState N → ℂ) := by
  have hΓ (z : ℂ) (hz : 0 < z.re) : ContinuousAt Gamma z := by
    apply continuousAt_Gamma
    intro m hm
    rw [hm, neg_re, natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  unfold gustafsonNumerator
  apply continuous_finsetProd
  intro j _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro a _
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (hΓ _ (by simpa [mul_re] using hA a)).comp
      ((continuous_ofReal.comp (continuous_apply j)).const_mul I |>.const_add (A a)).continuousAt
  · apply continuous_finsetProd
    intro b _
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (hΓ _ (by simpa [mul_re] using hB b)).comp
      (continuous_const.sub ((continuous_ofReal.comp (continuous_apply j)).const_mul I)).continuousAt

private lemma numerator_integrable (N : ℕ) (A B : Fin (N + 1) → ℂ)
    (hA : ∀ j, 0 < (A j).re) (hB : ∀ j, 0 < (B j).re) :
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) := by
  let δ := Real.pi / (8 * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hn : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hbudget : δ * ((N : ℝ) + 1) = Real.pi / 8 := by
    dsimp [δ]
    field_simp
  have hδπ : δ ≤ Real.pi / 2 := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hn), hbudget, Real.pi_pos]
  obtain ⟨C, hC, hrow⟩ := gammaRow_bound A B 0 0 δ
    (by simpa only [add_zero] using hA) (by simpa only [sub_zero] using hB) hδ hδπ
  obtain ⟨D, hD, hdensity⟩ := density_exp_bound N hδ
  let K : ℝ := (N + 1).factorial * (2 * Real.pi) ^ (N + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  -- Transfer the weighted integrability to Lebesgue measure by the paired density formula.
  let m : TodaState N → ℝ≥0∞ := fun w => ENNReal.ofReal (rho w / K)
  have hm : Measurable m := by unfold m rho; fun_prop
  have hmfin : ∀ᵐ w ∂(volume : Measure (TodaState N)), m w < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmeasure : sklyaninMeasure N = volume.withDensity m := by
    unfold sklyaninMeasure
    simp only [sklyanin_density_pair, ofReal_re, m, K]
  rw [hmeasure, integrable_withDensity_iff_integrable_smul' hm hmfin]
  refine (integrable_exp_sum (C ^ (N + 1) * D / K) (half_pos Real.pi_pos)).mono'
    (hm.ennreal_toReal.aestronglyMeasurable.smul (numerator_continuous N A B hA hB).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  have hnum := gamma_rows_product_bound w (fun i => gammaRow A B (I * (w i : ℂ)))
    (fun _ => C) (2 * ((N : ℝ) + 1) * (-Real.pi / 2 + δ)) (fun i => by
      simpa [mul_re, mul_im, Nat.cast_succ] using hrow (I * (w i : ℂ))
        (by simp [mul_re]) (by simp [mul_re]))
  simp only [gammaRow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hnum
  have hrate : 2 * ((N : ℝ) + 1) * (-Real.pi / 2 + δ) + (Real.pi + δ) * N ≤ -Real.pi / 2 := by
    nlinarith only [hbudget, hδ, Real.pi_pos]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ (|rho w| / K) * ‖gustafsonNumerator A B w‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change (ENNReal.ofReal (rho w / K)).toReal ≤ _
      rw [ENNReal.toReal_ofReal']
      exact max_le (div_le_div_of_nonneg_right (le_abs_self _) hK.le) (by positivity)
    _ ≤ (D * Real.exp (((Real.pi + δ) * N) * ∑ i, |w i|) / K) *
          (C ^ (N + 1) * Real.exp ((2 * ((N : ℝ) + 1) * (-Real.pi / 2 + δ)) * ∑ i, |w i|)) :=
      mul_le_mul (div_le_div_of_nonneg_right (hdensity w) hK.le) hnum (norm_nonneg _) (by positivity)
    _ = (C ^ (N + 1) * D / K) * Real.exp
          ((2 * ((N : ℝ) + 1) * (-Real.pi / 2 + δ) + (Real.pi + δ) * N) * ∑ i, |w i|) := by
      simp only [add_mul, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hrate])
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (by positivity)

private def gammaRatio (L : ℝ) (z : ℂ) : ℂ :=
  Gamma ((L : ℂ) + z) / (Gamma L * (L : ℂ) ^ z)

private lemma ratio_limit (z : ℂ) : Tendsto (fun L => gammaRatio L z) atTop (𝓝 1) := by
  have h := (gamma_ratio_locally_uniform 0).tendstoLocallyUniformlyOn (s := Set.univ)
  simpa only [iteratedDeriv_zero, gammaRatio] using h.tendsto_at (Set.mem_univ z)

private lemma gamma_div_eq_ratio {L : ℝ} (hL : 0 < L) (z : ℂ) :
    Gamma ((L : ℂ) + z) / Gamma L = gammaRatio L z * (L : ℂ) ^ z := by
  unfold gammaRatio
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr hL.ne')))]

private def remoteFactors (P Q v : ℝ) : ℂ :=
  (Gamma ((P : ℂ) + I * v) / Gamma P) * (Gamma ((Q : ℂ) - I * v) / Gamma Q)

private lemma remoteFactors_norm {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (v : ℝ) :
    ‖remoteFactors P Q v‖ ≤ 1 := by
  have h₁ : ‖Gamma ((P : ℂ) + I * v) / Gamma P‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by exact hP)))]
    exact gamma_norm_real_shift P v hP
  have h₂ : ‖Gamma ((Q : ℂ) - I * v) / Gamma Q‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by exact hQ)))]
    simpa only [ofReal_neg, mul_neg, ← sub_eq_add_neg] using gamma_norm_real_shift Q (-v) hQ
  rw [remoteFactors, norm_mul, ← mul_one (1 : ℝ)]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one

private lemma ofReal_exp_cpow (u : ℝ) (z : ℂ) :
    (Real.exp u : ℂ) ^ z = Complex.exp ((u : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp]

private lemma remoteFactors_limit (u v : ℝ) :
    Tendsto (fun L => remoteFactors (L * Real.exp u) L v) atTop
      (𝓝 (Complex.exp (I * ↑(u * v)))) := by
  have hP := (tendsto_id (x := (atTop : Filter ℝ))).atTop_mul_const (Real.exp_pos u)
  have h := ((ratio_limit (I * v)).comp hP).mul (ratio_limit (-(I * v)))
  simp only [one_mul] at h
  have ht := h.mul_const (Complex.exp (I * ↑(u * v)))
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  -- Cancel the phases at the common scale L, leaving the phase at e^u.
  have hbase := ofReal_ne_zero.mpr hL.ne'
  rw [remoteFactors, sub_eq_add_neg, gamma_div_eq_ratio (mul_pos hL (Real.exp_pos u)),
    gamma_div_eq_ratio hL, mul_mul_mul_comm]
  congr 1
  simp only [ofReal_mul]
  rw [mul_cpow_ofReal_nonneg hL.le (Real.exp_pos _).le,
    mul_comm ((L : ℂ) ^ (I * v)), mul_assoc, ← cpow_add _ _ hbase, add_neg_cancel,
    cpow_zero, mul_one, ofReal_exp_cpow]
  congr 1
  ring

private lemma numerator_append (N : ℕ) (A B : Fin (N + 1) → ℂ) (P Q : ℝ) (w : TodaState N) :
    gustafsonNumerator (Fin.snoc A (P : ℂ)) (Fin.snoc B (Q : ℂ)) w /
        (Gamma P * Gamma Q) ^ (N + 1) =
      (∏ j, remoteFactors P Q (w j)) * gustafsonNumerator A B w := by
  unfold gustafsonNumerator
  rw [← Fin.prod_const (n := N + 1), ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, remoteFactors, div_mul_div_comm]
  ring

private lemma cpow_sum {n : ℕ} {x : ℂ} (hx : x ≠ 0) (a : Fin n → ℂ) :
    (∏ i, x ^ a i) = x ^ (∑ i, a i) := by
  simp only [cpow_def_of_ne_zero hx, Finset.mul_sum, Complex.exp_sum]

private lemma value_append (N : ℕ) (A B : Fin (N + 1) → ℂ) {L : ℝ} (hL : 0 < L) (u : ℝ) :
    let P := L * Real.exp u
    let S := ∑ j, (A j + B j)
    gustafsonValue (Fin.snoc A (P : ℂ)) (Fin.snoc B (L : ℂ)) /
        (Gamma P * Gamma L) ^ (N + 1) =
      ((∏ j, gammaRatio L (A j)) * (∏ j, gammaRatio P (B j)) /
        gammaRatio (P + L) S) *
        (Complex.exp ((u : ℂ) * ∑ j, B j) / ((1 + Real.exp u : ℝ) : ℂ) ^ S *
          ∏ j, ∏ k, Gamma (A j + B k)) := by
  dsimp only
  let P := L * Real.exp u
  let S := ∑ j, (A j + B j)
  have hP : 0 < P := mul_pos hL (Real.exp_pos u)
  have hsum : 0 < P + L := add_pos hP hL
  have hL0 := ofReal_ne_zero.mpr hL.ne'
  have hP0 := ofReal_ne_zero.mpr hP.ne'
  -- Separate the original product, the two cross products, and the remote pair.
  have hsplit :
      gustafsonValue (Fin.snoc A (P : ℂ)) (Fin.snoc B (L : ℂ)) /
          (Gamma P * Gamma L) ^ (N + 1) =
        ((∏ j, Gamma ((L : ℂ) + A j) / Gamma L) *
          (∏ j, Gamma ((P : ℂ) + B j) / Gamma P) /
          (Gamma (((P + L : ℝ) : ℂ) + S) / Gamma ((P + L : ℝ) : ℂ))) *
          ∏ j, ∏ k, Gamma (A j + B k) := by
    unfold gustafsonValue
    have hrow (a : ℂ) : (∏ j, Gamma (a + Fin.snoc (α := fun _ => ℂ) B (L : ℂ) j)) =
        (∏ j, Gamma (a + B j)) * Gamma (a + L) := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hrow, Finset.prod_mul_distrib,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
      ← ofReal_add]
    have harg : S + ((P + L : ℝ) : ℂ) = ((P + L : ℝ) : ℂ) + S := add_comm _ _
    rw [harg]
    have hcross (j : Fin (N + 1)) : A j + (L : ℂ) = (L : ℂ) + A j := add_comm _ _
    simp_rw [hcross]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  change gustafsonValue (Fin.snoc A (P : ℂ)) (Fin.snoc B (L : ℂ)) /
    (Gamma P * Gamma L) ^ (N + 1) =
      ((∏ j, gammaRatio L (A j)) * (∏ j, gammaRatio P (B j)) / gammaRatio (P + L) S) *
        (Complex.exp ((u : ℂ) * ∑ j, B j) / ((1 + Real.exp u : ℝ) : ℂ) ^ S *
          ∏ j, ∏ k, Gamma (A j + B k))
  rw [hsplit]
  -- Use the normalized ratios at L, P, and P + L.
  simp only [gamma_div_eq_ratio hL, gamma_div_eq_ratio hP, gamma_div_eq_ratio hsum,
    Finset.prod_mul_distrib, cpow_sum hL0, cpow_sum hP0]
  have hbase : (P + L : ℝ) = L * (1 + Real.exp u) := by dsimp [P]; ring
  have hratio :
      (L : ℂ) ^ (∑ j, A j) * (P : ℂ) ^ (∑ j, B j) / ((P + L : ℝ) : ℂ) ^ S =
        Complex.exp ((u : ℂ) * ∑ j, B j) / ((1 + Real.exp u : ℝ) : ℂ) ^ S := by
    rw [hbase, show (P : ℂ) = (L : ℂ) * (Real.exp u : ℂ) from ofReal_mul _ _,
      ofReal_mul, mul_cpow_ofReal_nonneg hL.le (by positivity : 0 ≤ 1 + Real.exp u)]
    rw [mul_cpow_ofReal_nonneg hL.le (Real.exp_pos _).le, ofReal_exp_cpow,
      ← mul_assoc, ← cpow_add _ _ hL0, ← Finset.sum_add_distrib]
    exact mul_div_mul_left _ _ (cpow_ne_zero_iff.mpr (Or.inl hL0))
  rw [← hratio]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The normalized Gustafson degeneration of Kozlowski's Appendix B integral lemma,
with Astra (B1)'s fixed horizontal contour, positive real offsets and corrected phase. -/
theorem barnes_first (N : ℕ) (A B : Fin (N + 1) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) (u : ℝ) :
    let f := fun w : TodaState N => Complex.exp (Complex.I * ↑(u * trace w)) *
      gustafsonNumerator A B w
    Integrable f (sklyaninMeasure N) ∧
      (∫ w, f w ∂sklyaninMeasure N) =
        Complex.exp ((u : ℂ) * ∑ r, B r) /
          ((1 + Real.exp u : ℝ) : ℂ)^(∑ r, (A r + B r)) *
          ∏ j, ∏ k, Complex.Gamma (A j + B k) := by
  let μ := sklyaninMeasure N
  let f := fun w : TodaState N => Complex.exp (Complex.I * ↑(u * trace w)) *
    gustafsonNumerator A B w
  let P := fun L : ℝ => L * Real.exp u
  let F := fun (L : ℝ) (w : TodaState N) =>
    (∏ j, remoteFactors (P L) L (w j)) * gustafsonNumerator A B w
  let S := ∑ j, (A j + B j)
  let V := Complex.exp ((u : ℂ) * ∑ j, B j) / ((1 + Real.exp u : ℝ) : ℂ) ^ S *
    ∏ j, ∏ k, Gamma (A j + B k)
  change Integrable f μ ∧ (∫ w, f w ∂μ) = V
  -- The residual numerator is integrable by the strict exponential decay margin.
  have hi := numerator_integrable N A B hA hB
  refine ⟨hi.bdd_mul (c := 1) (by unfold trace; fun_prop) (ae_of_all _ fun w => ?_), ?_⟩
  · rw [Complex.norm_exp]
    simp [mul_re]
  have hpos {L : ℝ} (hL : 0 < L) : 0 < P L := mul_pos hL (Real.exp_pos u)
  have hA' {L : ℝ} (hL : 0 < L) : ∀ j, 0 < (Fin.snoc (α := fun _ => ℂ) A (P L : ℂ) j).re :=
    Fin.lastCases (by simpa only [Fin.snoc_last, ofReal_re] using hpos hL)
      (fun j => by simpa only [Fin.snoc_castSucc] using hA j)
  have hB' {L : ℝ} (hL : 0 < L) : ∀ j, 0 < (Fin.snoc (α := fun _ => ℂ) B (L : ℂ) j).re :=
    Fin.lastCases (by simpa only [Fin.snoc_last, ofReal_re] using hL)
      (fun j => by simpa only [Fin.snoc_castSucc] using hB j)
  -- The remote factors have modulus at most one and converge to the trace phase.
  have hbound : ∀ᶠ L : ℝ in atTop, ∀ᵐ w ∂μ, ‖F L w‖ ≤ ‖gustafsonNumerator A B w‖ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ae_of_all _ fun w => by
      dsimp only [F]
      rw [norm_mul, norm_prod]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ =>
          remoteFactors_norm (hpos hL) hL (w j))) (norm_nonneg _)
  have hpoint (w : TodaState N) : Tendsto (fun L => F L w) atTop (𝓝 (f w)) := by
    have hp := (tendsto_finsetProd Finset.univ fun j _ => remoteFactors_limit u (w j)).mul_const
      (gustafsonNumerator A B w)
    simpa only [F, f, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum, ← ofReal_mul,
      trace] using hp
  have hmeas : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable (F L) μ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun L hL => by
      simp_rw [F, ← numerator_append]
      exact ((gustafson_identity N _ _ (hA' hL) (hB' hL)).1.div_const _).aestronglyMeasurable
  have hI := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hi.norm
    (ae_of_all _ hpoint)
  -- Evaluate each normalized integral using Gustafson before taking the limit.
  have hP : Tendsto P atTop atTop :=
    (tendsto_id (x := (atTop : Filter ℝ))).atTop_mul_const (Real.exp_pos u)
  have hsum : Tendsto (fun L : ℝ => P L + L) atTop atTop := by
    simpa only [P, id_eq, mul_add, mul_one] using
      (tendsto_id (x := (atTop : Filter ℝ))).atTop_mul_const
        (show 0 < Real.exp u + 1 by positivity)
  have hcrossA := tendsto_finsetProd Finset.univ fun j _ => ratio_limit (A j)
  have hcrossB := tendsto_finsetProd Finset.univ fun j _ => (ratio_limit (B j)).comp hP
  have hV := (((hcrossA.mul hcrossB).div ((ratio_limit S).comp hsum) one_ne_zero).mul_const V)
  simp only [Finset.prod_const_one, mul_one, div_one, one_mul] at hV
  have hV' : Tendsto (fun L : ℝ => ∫ w, F L w ∂μ) atTop (𝓝 V) := by
    refine hV.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [Pi.div_apply, Function.comp_apply]
    simp_rw [F, ← numerator_append]
    rw [integral_div, (gustafson_identity N _ _ (hA' hL) (hB' hL)).2, value_append N A B hL u]
  exact tendsto_nhds_unique hI hV'

end

end PathLaws.Whittaker
