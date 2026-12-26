module

public import PathLaws.Whittaker.GustafsonShiftAux
public import PathLaws.Whittaker.GustafsonAlgebra

@[expose] public section

open Complex Filter MeasureTheory Set
open PathLaws.Polymer.OCY
open scoped BigOperators ENNReal Topology

namespace PathLaws.Whittaker

noncomputable section

open GustafsonShiftAux

private def vertical {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ :=
  fun i => (x i : ℂ) * I

private def paired {n : ℕ} (cancel : Option (Fin n)) (z : Fin n → ℂ)
    (i k : Fin n) : ℂ :=
  if cancel = some i then sineFactor (z i - z k)
  else if cancel = some k then sineFactor (z k - z i)
  else pairFactor (z i - z k)

private def density {n : ℕ} (cancel : Option (Fin n)) (z : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ k ∈ Finset.univ.filter (i < ·), paired cancel z i k

private def kernel {n r : ℕ} (A : Fin (r + 2) → ℂ) (B : Fin n → Fin (r + 2) → ℂ)
    (linear : Fin n → Bool) (cancel : Option (Fin n)) (z : Fin n → ℂ) : ℂ :=
  density cancel z * ∏ i, (gammaRow A (B i) (z i) *
    (if linear i then A 0 + z i else 1))

private lemma kernel_decay {N : ℕ} (A : Fin (N + 2) → ℂ)
    (B : Fin (N + 1) → Fin (N + 2) → ℂ)
    (linear : Fin (N + 1) → Bool) (cancel : Option (Fin (N + 1)))
    (u : Fin (N + 1) → ℝ) (hu : ∀ i, u i ≤ 1)
    (hA : ∀ k, 0 < (A k).re) (hB : ∀ i k, 0 < (B i k).re - u i) :
    ∃ C > 0, ∀ z : Fin (N + 1) → ℂ, (∀ i, (z i).re ∈ Icc 0 (u i)) →
      ‖kernel A B linear cancel z‖ ≤
        C * Real.exp ((-5 * Real.pi / 8) * ∑ i, |(z i).im|) := by
  let δ := Real.pi / (8 * ((N : ℝ) + 2))
  let g := 2 * ((N : ℝ) + 2) * (-Real.pi / 2 + δ)
  let D := (‖A 0‖ + 1) * (1 / δ * Real.exp δ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδπ : δ ≤ Real.pi / 2 := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by nlinarith only [Nat.cast_nonneg (α := ℝ) N])
  have hΓ (i : Fin (N + 1)) := gammaRow_bound A (B i) 0 (u i) δ
    (by simpa using hA) (hB i) hδ hδπ
  choose C₁ hC₁ hb₁ using hΓ
  obtain ⟨C₂, _, hb₂⟩ := pair_bounds hδ
  let E := (max 1 C₂ ^ (N + 1)) ^ (N + 1)
  let F := ∏ i, C₁ i * max 1 D
  have hE : 0 < E := pow_pos (pow_pos (zero_lt_one.trans_le (le_max_left (1 : ℝ) C₂)) _) _
  refine ⟨E * F, mul_pos hE
    (Finset.prod_pos fun i _ => mul_pos (hC₁ i) (zero_lt_one.trans_le (le_max_left _ _))), ?_⟩
  intro z hz
  let x := fun i => (z i).im
  have hx (i : Fin (N + 1)) : |(z i).re| ≤ 1 := by
    rw [abs_of_nonneg (hz i).1]
    exact (hz i).2.trans (hu i)
  -- The paired density grows more slowly than the product of Gamma rows decays.
  have hpair (i k : Fin (N + 1)) (_ : i < k) :
      ‖paired cancel z i k‖ ≤ max 1 C₂ * Real.exp ((Real.pi + δ) * |x i - x k|) := by
    have hdiff (i k : Fin (N + 1)) : |(z i - z k).re| ≤ 1 := by
      rw [sub_re, abs_le]
      exact ⟨by linarith only [(hz i).1, (hz k).2.trans (hu k)],
        by linarith only [(hz i).2.trans (hu i), (hz k).1]⟩
    unfold paired
    split_ifs
    · exact (hb₂ _ (hdiff i k)).2.trans (by simp only [x, sub_im]; gcongr; exact le_max_right _ _)
    · exact (hb₂ _ (hdiff k i)).2.trans (by
        simp only [x, sub_im, abs_sub_comm (z k).im (z i).im]
        gcongr
        exact le_max_right _ _)
    · exact (hb₂ _ (hdiff i k)).1.trans (by simp only [x, sub_im]; gcongr; exact le_max_right _ _)
  have hD := triangular_product_bound x (paired cancel z) (le_max_left _ _) (by positivity) hpair
  have hrow (i : Fin (N + 1)) :
      ‖gammaRow A (B i) (z i) * (if linear i then A 0 + z i else 1)‖ ≤
        (C₁ i * max 1 D) * Real.exp ((g + δ) * |x i|) := by
    have hγ : ‖gammaRow A (B i) (z i)‖ ≤ C₁ i * Real.exp (g * |x i|) := by
      simpa only [g, x, Nat.cast_add, Nat.cast_ofNat] using hb₁ i _ (hz i).1 (hz i).2
    have hlin : ‖(if linear i then A 0 + z i else 1)‖ ≤
        max 1 D * Real.exp (δ * |x i|) := by
      split_ifs
      · exact (linear_factor_bound (A 0) (z i) hδ (hx i)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
      · rw [norm_one]
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (by positivity))
    rw [norm_mul, add_mul, Real.exp_add]
    calc
      _ ≤ (C₁ i * Real.exp (g * |x i|)) * (max 1 D * Real.exp (δ * |x i|)) :=
        mul_le_mul hγ hlin (norm_nonneg _) (mul_nonneg (hC₁ i).le (Real.exp_nonneg _))
      _ = _ := by ring
  have hR := gamma_rows_product_bound x _ (fun i => C₁ i * max 1 D) (g + δ) hrow
  have hrate : (Real.pi + δ) * ((N : ℝ) + 1) + (g + δ) = -5 * Real.pi / 8 := by
    dsimp [g, δ]
    field_simp; ring
  rw [kernel, norm_mul]
  calc
    _ ≤ (E * Real.exp ((Real.pi + δ) * (N + 1 : ℕ) * ∑ i, |x i|)) *
        (F * Real.exp ((g + δ) * ∑ i, |x i|)) :=
      mul_le_mul hD hR (norm_nonneg _) (mul_nonneg hE.le (Real.exp_nonneg _))
    _ = _ := by
      change _ = E * F * Real.exp ((-5 * Real.pi / 8) * ∑ i, |x i|)
      rw [Nat.cast_add, Nat.cast_one, ← hrate,
        add_mul ((Real.pi + δ) * ((N : ℝ) + 1)) (g + δ), Real.exp_add]
      ring

private lemma continuous_pair_slice {n : ℕ} (j : Option (Fin n)) (s : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ => density j (fun i => (s i : ℂ) + (x i : ℂ) * I)) := by
  unfold density
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro k _
  unfold paired
  split_ifs
  · exact differentiable_pair_factors.1.continuous.comp (by fun_prop)
  · exact differentiable_pair_factors.1.continuous.comp (by fun_prop)
  · exact differentiable_pair_factors.2.continuous.comp (by fun_prop)

private lemma integrable_kernel {N : ℕ} (A : Fin (N + 2) → ℂ)
    (B : Fin (N + 1) → Fin (N + 2) → ℂ)
    (linear : Fin (N + 1) → Bool) (cancel : Option (Fin (N + 1)))
    (s : Fin (N + 1) → ℝ) (hs : ∀ i, s i ∈ Icc 0 1)
    (hA : ∀ k, 0 < (A k).re) (hB : ∀ i k, 0 < (B i k).re - s i) :
    Integrable (fun x : Fin (N + 1) → ℝ =>
      kernel A B linear cancel (fun i => (s i : ℂ) + (x i : ℂ) * I)) := by
  obtain ⟨C, _, hC⟩ := kernel_decay A B linear cancel s (fun i => (hs i).2) hA hB
  have hd : 0 < 5 * Real.pi / 8 := by positivity
  apply (integrable_exp_sum C hd).mono'
  · apply Continuous.aestronglyMeasurable
    unfold kernel
    apply (continuous_pair_slice cancel s).mul
    apply continuous_finsetProd
    intro i _
    apply Continuous.mul
    · apply continuous_iff_continuousAt.mpr
      intro x
      have hc : Continuous (fun y : Fin (N + 1) → ℝ => (s i : ℂ) + (y i : ℂ) * I) := by
        fun_prop
      refine (gammaRow_differentiableAt A (B i) _ ?_ ?_).continuousAt.comp hc.continuousAt
      · intro k
        simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
          sub_self, add_zero]
        exact add_pos_of_pos_of_nonneg (hA k) (hs i).1
      · intro k
        simpa using hB i k
    · split_ifs <;> fun_prop
  · refine ae_of_all _ (fun x => ?_)
    have H := hC (fun i => (s i : ℂ) + (x i : ℂ) * I) (fun i => by simpa using (show s i ∈ Icc (0 : ℝ) (s i) from ⟨(hs i).1, le_rfl⟩))
    simpa only [add_im, ofReal_im, mul_im, I_im, I_re, mul_one, zero_mul, add_zero, zero_add,
      ofReal_re, neg_div, neg_mul] using H

private lemma triangular_incident {n : ℕ} (j : Fin n) (f : Fin n → ℂ) :
    (∏ i, ∏ k ∈ Finset.univ.filter (i < ·),
      (if i = j then f k else if k = j then f i else 1)) =
    ∏ k ∈ Finset.univ.erase j, f k := by
  classical
  let H : Fin n → ℂ := fun i => ∏ k ∈ Finset.univ.filter (i < ·),
    (if i = j then f k else if k = j then f i else 1)
  have hrow (i : Fin n) (hi : i ≠ j) : H i = if i < j then f i else 1 := by
    simp only [H, ite_eq_right hi, Finset.prod_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  change (∏ i, H i) = _
  rw [← Finset.prod_erase_mul _ H (Finset.mem_univ j)]
  have hpart :
      (Finset.univ.erase j : Finset (Fin n)) =
        (Finset.univ.filter (· < j)) ∪ (Finset.univ.filter (j < ·)) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdis : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hk
    exact (Finset.mem_filter.mp hi).2.asymm (Finset.mem_filter.mp hk).2
  have he : (∏ i ∈ Finset.univ.erase j, H i) = ∏ i ∈ Finset.univ.filter (· < j), f i := by
    calc
      _ = ∏ i ∈ Finset.univ.erase j, (if i < j then f i else 1) :=
        Finset.prod_congr rfl (fun i hi => hrow i (Finset.mem_erase.mp hi).1)
      _ = _ := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨And.right, fun hi => ⟨hi.ne, hi⟩⟩
  rw [he, hpart, Finset.prod_union hdis]
  simp [H]

private def restDensity {n : ℕ} (j : Fin n) (z : Fin n → ℂ) : ℂ :=
  ∏ i, ∏ k ∈ Finset.univ.filter (i < ·),
    (if i = j ∨ k = j then 1 else pairFactor (z i - z k))

private lemma pairFactor_neg (z : ℂ) : pairFactor (-z) = pairFactor z := by
  simp [pairFactor, sineFactor, mul_neg, neg_div]

private lemma density_split {n : ℕ} (j : Fin n) (z : Fin n → ℂ) (c : Bool) :
    density (if c then some j else none) z =
      restDensity j z *
        ∏ k ∈ Finset.univ.erase j, (if c then sineFactor (z j - z k)
          else pairFactor (z j - z k)) := by
  rw [← triangular_incident]
  simp only [density, restDensity, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro k hk
  have hlt := (Finset.mem_filter.mp hk).2
  by_cases hi : i = j
  · subst i
    cases c <;> simp [paired, hlt.ne']
  · by_cases hkj : k = j
    · subst k
      have he : pairFactor (z i - z j) = pairFactor (z j - z i) := by
        rw [← neg_sub, pairFactor_neg]
      cases c <;> simp [paired, hi, Ne.symm hi, he]
    · cases c <;> simp [paired, hi, Ne.symm hi, hkj, Ne.symm hkj]

private lemma density_mul_vandermonde {n : ℕ} (j : Fin n) (z : Fin n → ℂ) :
    density (some j) z * (∏ k ∈ Finset.univ.erase j, (z j - z k)) = density none z := by
  rw [show density (some j) z = _ from density_split j z true,
    show density none z = _ from density_split j z false, mul_assoc]
  simp only [ite_true, Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib]
  apply congrArg (restDensity j z * ·)
  exact Finset.prod_congr rfl (fun k _ => mul_comm _ _)

private lemma sineFactor_add_one (z : ℂ) : sineFactor (z + 1) = -sineFactor z := by
  simp [sineFactor, mul_add, Complex.sin_add_pi, neg_div]

private lemma density_update {N : ℕ} (j : Fin (N + 1)) (z : Fin (N + 1) → ℂ) :
    density (some j) (Function.update z j (z j + 1)) =
      (-1 : ℂ)^N * density (some j) z := by
  rw [show density (some j) (Function.update z j (z j + 1)) = _ from density_split j _ true,
    show density (some j) z = _ from density_split j z true]
  simp only [ite_true]
  have hrest : restDensity j (Function.update z j (z j + 1)) = restDensity j z := by
    unfold restDensity
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro k _
    split_ifs with h
    · rfl
    · simp only [not_or] at h
      simp [Function.update_of_ne h.1, Function.update_of_ne h.2]
  rw [hrest]
  have hprod :
      (∏ k ∈ Finset.univ.erase j,
        sineFactor (Function.update z j (z j + 1) j - Function.update z j (z j + 1) k)) =
      ∏ k ∈ Finset.univ.erase j, (-1 : ℂ) * sineFactor (z j - z k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_self, Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [show z j + 1 - z k = (z j - z k) + 1 by ring, sineFactor_add_one, neg_one_mul]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]
  ring

private lemma density_vertical {N : ℕ} (x : TodaState N) :
    density none (vertical x) = (rho x : ℂ) := by
  unfold density rho
  simp only [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro k _
  let d := x k - x i
  have h : vertical x i - vertical x k = -((d : ℂ) * I) := by
    dsimp [vertical, d]
    push_cast
    ring
  rw [show paired none (vertical x) i k = pairFactor (vertical x i - vertical x k) by rfl,
    h, pairFactor_neg]
  unfold pairFactor sineFactor
  change _ = ((d * Real.sinh (Real.pi * d) / Real.pi : ℝ) : ℂ)
  rw [ofReal_div, ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.sin_mul_I, ← Complex.ofReal_sinh]
  rw [show (d : ℂ) * I * (-((Real.sinh (Real.pi * d) : ℂ) * I) / (Real.pi : ℂ)) =
    -((d : ℂ) * (Real.sinh (Real.pi * d) : ℂ)) * (I * I) / (Real.pi : ℂ) by ring, I_mul_I]
  ring

private lemma rho_nonneg {N : ℕ} (x : TodaState N) : 0 ≤ rho x := by
  unfold rho
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro k _
  apply div_nonneg _ Real.pi_pos.le
  rcases le_total 0 (x k - x i) with h | h
  · exact mul_nonneg h (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le h))
  · exact mul_nonneg_of_nonpos_of_nonpos h
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h))

private lemma measure_transfer {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (h : Integrable (fun x : TodaState N =>
      kernel A (fun _ => B) (fun _ => false) none (vertical x))) :
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    (∫ x, gustafsonNumerator A B x ∂sklyaninMeasure N) =
      (((N + 1).factorial * (2 * Real.pi)^(N + 1) : ℝ) : ℂ)⁻¹ *
        ∫ x : TodaState N, kernel A (fun _ => B) (fun _ => false) none (vertical x) := by
  let K : ℝ := (N + 1).factorial * (2 * Real.pi)^(N + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  let m : TodaState N → ℝ≥0∞ := fun x => ENNReal.ofReal (rho x / K)
  have hm : Measurable m := by unfold m rho; fun_prop
  have hmfin : ∀ᵐ x ∂(volume : Measure (TodaState N)), m x < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  -- The paired density is nonnegative, so its real weight recovers the complex kernel.
  have hmeasure : sklyaninMeasure N = volume.withDensity m := by
    unfold sklyaninMeasure
    simp only [sklyanin_density_pair, ofReal_re, m, K]
  have he (x : TodaState N) :
      (m x).toReal • gustafsonNumerator A B x =
        (K : ℂ)⁻¹ * kernel A (fun _ => B) (fun _ => false) none (vertical x) := by
    rw [show (m x).toReal = rho x / K from ENNReal.toReal_ofReal
      (div_nonneg (rho_nonneg x) hK.le), Complex.real_smul, ofReal_div, kernel, density_vertical]
    simp only [Bool.false_eq_true, ite_false, mul_one, gammaRow, vertical, gustafsonNumerator,
      mul_comm I]
    ring
  rw [hmeasure, integrable_withDensity_iff_integrable_smul' hm hmfin,
    integral_withDensity_eq_integral_toReal_smul hm hmfin]
  simp_rw [he]
  exact ⟨h.const_mul _, integral_const_mul _ _⟩

private def shiftB {N : ℕ} (B : Fin (N + 2) → ℂ) (j : Fin (N + 1)) :
    Fin (N + 1) → Fin (N + 2) → ℂ :=
  fun i k => if i = j then B k + 1 else B k

private def shiftKernel {N : ℕ} (A B : Fin (N + 2) → ℂ) (j : Fin (N + 1)) :
    (Fin (N + 1) → ℂ) → ℂ :=
  kernel A (shiftB B j) (fun i => decide (i ≠ j)) (some j)

private lemma slice_eq {N : ℕ} (j : Fin (N + 1)) (u : Fin N → ℝ) (t : ℝ) (w : ℂ) :
    Function.update (vertical (j.insertNth 0 u)) j (vertical (j.insertNth t u) j + w) =
      Function.update (vertical (j.insertNth t u)) j (vertical (j.insertNth t u) j + w) := by
  funext i
  revert i
  rw [j.forall_iff_succAbove]
  simp [vertical, Fin.insertNth_apply_succAbove, Function.update_of_ne, Fin.succAbove_ne]

private lemma contour_transfer {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (hA : ∀ k, 0 < (A k).re) (hB : ∀ k, 0 < (B k).re) (j : Fin (N + 1)) :
    Integrable (fun x : TodaState N => shiftKernel A B j (vertical x)) ∧
    Integrable (fun x : TodaState N =>
      shiftKernel A B j (Function.update (vertical x) j (vertical x j + 1))) ∧
    (∫ x : TodaState N, shiftKernel A B j (vertical x)) =
      ∫ x : TodaState N, shiftKernel A B j (Function.update (vertical x) j (vertical x j + 1)) := by
  let s : Fin (N + 1) → ℝ := fun i => if i = j then 1 else 0
  have hs (i : Fin (N + 1)) : s i ∈ Icc 0 1 := by dsimp [s]; split_ifs <;> simp
  have hBs (i : Fin (N + 1)) (k : Fin (N + 2)) :
      0 < (shiftB B j i k).re - s i := by
    by_cases hi : i = j <;> simpa [s, shiftB, hi] using hB k
  have h0 : Integrable (fun x : TodaState N => shiftKernel A B j (vertical x)) := by
    have hB₀ (i : Fin (N + 1)) (k : Fin (N + 2)) : 0 < (shiftB B j i k).re - 0 := by
      linarith only [hBs i k, (hs i).1]
    unfold shiftKernel vertical
    simpa only [ofReal_zero, zero_add] using
      integrable_kernel A (shiftB B j) (fun i => decide (i ≠ j)) (some j)
        (fun _ => 0) (fun _ => by simp) hA hB₀
  have hcoord (x : TodaState N) :
      (fun i => (s i : ℂ) + vertical x i) =
        Function.update (vertical x) j (vertical x j + 1) := by
    funext i
    by_cases hi : i = j <;> simp [s, hi, Function.update_of_ne, add_comm]
  have h1 : Integrable (fun x : TodaState N =>
      shiftKernel A B j (Function.update (vertical x) j (vertical x j + 1))) := by
    exact (integrable_kernel A (shiftB B j) _ _ s hs hA hBs).congr
      (ae_of_all _ (fun x => congrArg (shiftKernel A B j) (hcoord x)))
  refine ⟨h0, h1, integral_eq_of_coordinate j _ _ h0 h1 (fun u => ?_)⟩
  let z := vertical (j.insertNth 0 u)
  let v : ℂ → Fin (N + 1) → ℂ := fun w => Function.update z j w
  let f := fun w => shiftKernel A B j (v w)
  have hv (w : ℂ) (hw : w.re ∈ Icc 0 1) (i : Fin (N + 1)) :
      (v w i).re ∈ Icc 0 (s i) := by
    by_cases hi : i = j
    · subst i
      simpa [v, s] using hw
    · simp [v, z, s, vertical, hi, Function.update_of_ne]
  -- Writing the canceled factors as sine and shifted Gamma makes the strip pole-free.
  have hf : DifferentiableOn ℂ f {w | w.re ∈ Icc 0 1} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have hp (i : Fin (N + 1)) : DifferentiableAt ℂ (fun w => v w i) w := by
      by_cases hi : i = j <;> simp [v, hi, Function.update_of_ne]
    apply DifferentiableAt.mul
    · unfold density
      apply DifferentiableAt.fun_finsetProd
      intro i _
      apply DifferentiableAt.fun_finsetProd
      intro k _
      unfold paired
      split_ifs
      · exact (differentiable_pair_factors.1 _).comp w ((hp i).sub (hp k))
      · exact (differentiable_pair_factors.1 _).comp w ((hp k).sub (hp i))
      · exact (differentiable_pair_factors.2 _).comp w ((hp i).sub (hp k))
    · apply DifferentiableAt.fun_finsetProd
      intro i _
      apply DifferentiableAt.mul
      · refine (gammaRow_differentiableAt A (shiftB B j i) (v w i) ?_ ?_).comp w (hp i)
        · intro k
          rw [add_re]
          exact add_pos_of_pos_of_nonneg (hA k) (hv _ hw i).1
        · intro k
          rw [sub_re]
          linarith only [hBs i k, (hv _ hw i).2]
      · split_ifs <;> fun_prop
  obtain ⟨C, hC, hb⟩ := kernel_decay A (shiftB B j) _ _ s (fun i => (hs i).2) hA hBs
  have hd : 0 < 5 * Real.pi / 8 := by positivity
  have bound (w : ℂ) (hw : w.re ∈ Icc 0 1) :
      ‖f w‖ ≤ C * Real.exp (-(5 * Real.pi / 8) * |w.im|) := by
    apply (hb (v w) (hv w hw)).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have H := Finset.single_le_sum (f := fun i => |(v w i).im|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have Hj : |(v w j).im| = |w.im| := by simp [v]
    rw [Hj] at H
    rw [neg_mul, neg_div]
    exact mul_le_mul_of_nonpos_left H (neg_nonpos.mpr hd.le)
  -- The two vertical slice integrals agree, and the global bounds justify Fubini.
  have h := integral_vertical_shift f hf hd bound
  have hl (t : ℝ) : f ((t : ℂ) * I) = shiftKernel A B j (vertical (j.insertNth t u)) := by
    have hz := slice_eq j u t 0
    rw [add_zero, Function.update_eq_self] at hz
    simpa only [f, v, z, vertical, Fin.insertNth_apply_same] using congrArg (shiftKernel A B j) hz
  have hr (t : ℝ) : f (1 + (t : ℂ) * I) =
      shiftKernel A B j
        (Function.update (vertical (j.insertNth t u)) j (vertical (j.insertNth t u) j + 1)) := by
    simpa only [f, v, z, vertical, Fin.insertNth_apply_same, add_comm (1 : ℂ)] using
      congrArg (shiftKernel A B j) (slice_eq j u t 1)
  simpa only [hl, hr] using h

private lemma shift_endpoints {N : ℕ} (A B : Fin (N + 2) → ℂ)
    (x : TodaState N) (hA : ∀ k, 0 < (A k).re) (hB : ∀ k, 0 < (B k).re)
    (hx : Function.Injective (vertical x)) (j : Fin (N + 1)) :
    let z := vertical x
    let W := kernel A (fun _ => B) (fun _ => false) none z
    let V := ∏ k ∈ Finset.univ.erase j, (z j - z k)
    let L := ∏ k ∈ Finset.univ.erase j, (A 0 + z k)
    shiftKernel A B j (Function.update z j (z j + 1)) - shiftKernel A B j z =
      (-1 : ℂ)^N * (W * (((∏ r, (A r + z j)) - (-1 : ℂ)^N * ∏ r, (B r - z j)) / V * L)) := by
  dsimp only
  let z := vertical x
  let V := ∏ k ∈ Finset.univ.erase j, (z j - z k)
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hx h).symm)
  -- Off the collision walls the canceled density equals the original divided by V.
  have hden : density (some j) z = density none z / V :=
    (eq_div_iff hV).mpr (density_mul_vandermonde j z)
  -- Separate the shifted Gamma row and the unchanged interpolation factors.
  have hshift (s : ℂ) :
      shiftKernel A B j (Function.update z j (z j + s)) =
        density (some j) (Function.update z j (z j + s)) *
          (∏ k ∈ Finset.univ.erase j, (gammaRow A B (z k) * (A 0 + z k))) *
          gammaRow A (fun r => B r + 1) (z j + s) := by
    unfold shiftKernel kernel
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc]
    simp only [Function.update_self, ne_self_iff_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, mul_one]
    have he : shiftB B j j = fun r => B r + 1 := by funext r; simp [shiftB]
    rw [he]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    have hn := (Finset.mem_erase.mp hk).1
    have hkB : shiftB B j k = B := by funext r; simp [shiftB, hn]
    simp [hn, hkB, Function.update_of_ne]
  -- Gamma recurrence gives Q on the left edge and P on the right edge.
  have hQ : gammaRow A (fun r => B r + 1) (z j) =
      gammaRow A B (z j) * (∏ r, (B r - z j)) := by
    unfold gammaRow
    have h (r : Fin (N + 2)) : Gamma (B r + 1 - z j) =
        (B r - z j) * Gamma (B r - z j) := by
      rw [show B r + 1 - z j = (B r - z j) + 1 by ring]
      exact Gamma_add_one _ (ne_zero_of_re_pos (by simpa [z, vertical] using hB r))
    simp only [h, Finset.prod_mul_distrib]
    ring
  have hP : gammaRow A (fun r => B r + 1) (z j + 1) =
      gammaRow A B (z j) * (∏ r, (A r + z j)) := by
    unfold gammaRow
    have h (r : Fin (N + 2)) : Gamma (A r + (z j + 1)) =
        (A r + z j) * Gamma (A r + z j) := by
      rw [← add_assoc]
      exact Gamma_add_one _ (ne_zero_of_re_pos (by simpa [z, vertical] using hA r))
    simp only [h, Finset.prod_mul_distrib, add_sub_add_right_eq_sub]
    ring
  have hsign : ((-1 : ℂ)^N) * (-1 : ℂ)^N = 1 := by
    rw [← mul_pow]
    norm_num
  change shiftKernel A B j (Function.update z j (z j + 1)) - shiftKernel A B j z = _
  rw [hshift 1, ← show shiftKernel A B j (Function.update z j (z j + 0)) =
    shiftKernel A B j z by simp, hshift 0]
  simp only [add_zero, Function.update_eq_self]
  rw [hP, hQ, density_update, hden, kernel, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [Bool.false_eq_true, ite_false, mul_one, Finset.prod_mul_distrib]
  linear_combination
    density none z * (∏ k ∈ Finset.univ.erase j, gammaRow A B (z k)) *
      gammaRow A B (z j) * ((∏ r, (B r - z j)) / V) *
      (∏ k ∈ Finset.univ.erase j, (A 0 + z k)) * hsign

private lemma kernel_update_A {N : ℕ} (A B : Fin (N + 2) → ℂ) (x : TodaState N)
    (hA : 0 < (A 0).re) :
    kernel (Function.update A 0 (A 0 + 1)) (fun _ => B) (fun _ => false) none (vertical x) =
      kernel A (fun _ => B) (fun _ => false) none (vertical x) *
        ∏ k, (A 0 + vertical x k) := by
  simp only [kernel, Bool.false_eq_true, ite_false, mul_one, mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (density none (vertical x) * ·)
  apply Finset.prod_congr rfl
  intro k _
  unfold gammaRow
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin (N + 2))),
    ← Finset.prod_erase_mul _ (fun r => Gamma (A r + vertical x k)) (Finset.mem_univ 0)]
  have he : (∏ r ∈ Finset.univ.erase 0,
      Gamma (Function.update A 0 (A 0 + 1) r + vertical x k)) =
      ∏ r ∈ Finset.univ.erase 0, Gamma (A r + vertical x k) :=
    Finset.prod_congr rfl (fun r hr => by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1])
  rw [he, Function.update_self, show A 0 + 1 + vertical x k = (A 0 + vertical x k) + 1 by ring,
    Gamma_add_one _ (ne_zero_of_re_pos (by simpa [vertical] using hA))]
  ring

/-- The guarded unit-shift recurrence (10) in Astra's non-circular derivation of
Kozlowski's `ecriture integrale Gustafsen`. -/
theorem gustafson_shift (N : ℕ) (A B : Fin (N + 2) → ℂ)
    (hA : ∀ r, 0 < (A r).re) (hB : ∀ r, 0 < (B r).re) :
    let A' := Function.update A 0 (A 0 + 1)
    Integrable (gustafsonNumerator A B) (sklyaninMeasure N) ∧
    Integrable (gustafsonNumerator A' B) (sklyaninMeasure N) ∧
      (∫ w, gustafsonNumerator A' B w ∂sklyaninMeasure N) =
        (∏ r, (A 0 + B r)) /
          (∑ r, (A r + B r)) *
          (∫ w, gustafsonNumerator A B w ∂sklyaninMeasure N) := by
  let A' := Function.update A 0 (A 0 + 1)
  let W (w : TodaState N) := kernel A (fun _ => B) (fun _ => false) none (vertical w)
  let U (w : TodaState N) := kernel A' (fun _ => B) (fun _ => false) none (vertical w)
  let S := ∑ r, (A r + B r)
  let P := ∏ r, (A 0 + B r)
  have hA' (r : Fin (N + 2)) : 0 < (A' r).re := by
    by_cases hr : r = 0
    · subst r
      simpa [A'] using add_pos (hA 0) zero_lt_one
    · simpa [A', Function.update_of_ne hr] using hA r
  -- The paired density and the Gamma strip bounds give both absolute integrals.
  have hInt (C : Fin (N + 2) → ℂ) (hC : ∀ r, 0 < (C r).re) :
      Integrable (fun w : TodaState N => kernel C (fun _ => B) (fun _ => false) none (vertical w)) := by
    unfold vertical
    simpa only [ofReal_zero, zero_add] using
      integrable_kernel C (fun _ => B) (fun _ => false) none (fun _ => 0)
        (fun _ => by simp) hC (fun _ r => by simpa only [sub_zero] using hB r)
  have hW : Integrable W := hInt A hA
  have hU : Integrable U := hInt A' hA'
  obtain ⟨hWA, hWval⟩ := measure_transfer A B hW
  obtain ⟨hUA, hUval⟩ := measure_transfer A' B hU
  refine ⟨hWA, hUA, ?_⟩
  -- Integrate the endpoint differences and sum the resulting zero integrals.
  let D (j : Fin (N + 1)) (w : TodaState N) :=
    shiftKernel A B j (Function.update (vertical w) j (vertical w j + 1)) -
      shiftKernel A B j (vertical w)
  have hD (j : Fin (N + 1)) : Integrable (D j) ∧ (∫ w, D j w) = 0 := by
    obtain ⟨hl, hr, he⟩ := contour_transfer A B hA hB j
    exact ⟨hr.sub hl, by simp only [D, integral_sub hr hl, he, sub_self]⟩
  have hzero : (∫ w, ∑ j, D j w) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (hD j).1)]
    simp only [(hD _).2, Finset.sum_const_zero]
  -- Interpolation combines the pointwise differences away from the null collision walls.
  have hid : (fun w => ∑ j, D j w) =ᵐ[volume]
      fun w => (-1 : ℂ)^N * (S * U w - P * W w) := by
    filter_upwards [ae_injective_coordinates N] with w hw
    have hz : Function.Injective (vertical w) := by
      intro i k h
      exact hw (by simpa [vertical] using congrArg Complex.im h)
    simp only [D, shift_endpoints A B w hA hB hz, ← Finset.mul_sum, W]
    rw [gustafson_interpolation N A B (vertical w) hz]
    have hu := kernel_update_A A B w (hA 0)
    change U w = _ at hu
    rw [hu]
    dsimp only [S, P, W]
    ring
  rw [integral_congr_ae hid, integral_const_mul,
    integral_sub (hU.const_mul S) (hW.const_mul P), integral_const_mul, integral_const_mul] at hzero
  have hrec := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by norm_num)))
  have hS : S ≠ 0 := by
    apply ne_zero_of_re_pos
    rw [show S.re = ∑ r, ((A r).re + (B r).re) by simp [S, Complex.re_sum]]
    exact Finset.sum_pos (fun r _ => add_pos (hA r) (hB r)) Finset.univ_nonempty
  have hratio : (∫ w, U w) = (P / S) * ∫ w, W w := by
    rw [div_mul_eq_mul_div, eq_div_iff hS, mul_comm (∫ w, U w) S]
    exact hrec
  change (∫ w, gustafsonNumerator A' B w ∂sklyaninMeasure N) =
    P / S * ∫ w, gustafsonNumerator A B w ∂sklyaninMeasure N
  rw [hUval, hWval, show (∫ w, kernel A' (fun _ => B) (fun _ => false) none (vertical w)) =
    (∫ w, U w) by rfl, hratio]
  dsimp only [W]
  ring

end

end PathLaws.Whittaker
