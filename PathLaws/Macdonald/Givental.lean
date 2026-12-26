module

public import PathLaws.Macdonald.Defs
public import PathLaws.Macdonald.QPochhammer

/-! The degree fibres and tableau formula of Borodin–Corwin. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail
open scoped BigOperators

noncomputable section

/-- The exact degree fibre in Borodin–Corwin `MacSymFnSec`. -/
theorem mem_partitionsOfSize {N d : ℕ} {lam : QPartition N} :
    lam ∈ partitionsOfSize N d ↔ partitionSize lam = d := by
  classical
  simp [partitionsOfSize]
  constructor
  · rintro ⟨a, ⟨ha, hsize⟩, rfl⟩
    simpa [partitionSize] using hsize
  · intro hsize
    have hsize' : ∑ i, lam.1 i = d := by
      simpa [partitionSize] using hsize
    -- Each part is at most the total size, so it belongs to the finite box.
    have hle (i : Fin (N + 1)) : lam.1 i ≤ d := by
      rw [← hsize']
      exact Finset.single_le_sum
        (fun j _ => Nat.zero_le (lam.1 j)) (Finset.mem_univ i)
    let a : Fin (N + 1) → Fin (d + 1) := fun i =>
      ⟨lam.1 i, Nat.lt_succ_of_le (hle i)⟩
    refine ⟨a, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      simpa [a] using lam.property hij
    · simpa [a] using hsize'
    · apply Subtype.ext
      funext i
      rfl

/-- A finite product of complex numbers with nonnegative real parts and zero
imaginary parts again has nonnegative real part and zero imaginary part. -/
private lemma prod_re_nonneg_and_im_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hreal : ∀ i ∈ s, (f i).im = 0)
    (hnonneg : ∀ i ∈ s, 0 ≤ (f i).re) :
    0 ≤ (∏ i ∈ s, f i).re ∧ (∏ i ∈ s, f i).im = 0 := by
  classical
  have hprod : (∏ i ∈ s, f i) = ((∏ i ∈ s, (f i).re : ℝ) : ℂ) := by
    calc
      (∏ i ∈ s, f i) = ∏ i ∈ s, (((f i).re : ℝ) : ℂ) := by
        apply Finset.prod_congr rfl
        intro i hi
        apply Complex.ext
        · simp
        · simp [hreal i hi]
      _ = ((∏ i ∈ s, (f i).re : ℝ) : ℂ) := by
        simp
  rw [hprod]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.prod_nonneg hnonneg, trivial⟩

/-- Product form with the two hypotheses bundled together. -/
private lemma prod_re_nonneg_and_im_eq_zero_of_combined {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) (h : ∀ i ∈ s, 0 ≤ (f i).re ∧ (f i).im = 0) :
    0 ≤ (∏ i ∈ s, f i).re ∧ (∏ i ∈ s, f i).im = 0 := by
  exact prod_re_nonneg_and_im_eq_zero s f
    (fun i hi => (h i hi).2) (fun i hi => (h i hi).1)

/-- A complex number with zero imaginary part is the coercion of its real part. -/
private lemma eq_ofReal_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hz]

/-- Multiplication preserves the bundled reality and nonnegativity hypotheses. -/
private lemma mul_re_nonneg_and_im_eq_zero {a b : ℂ}
    (ha : 0 ≤ a.re ∧ a.im = 0) (hb : 0 ≤ b.re ∧ b.im = 0) :
    0 ≤ (a * b).re ∧ (a * b).im = 0 := by
  have h : a * b = ((a.re * b.re : ℝ) : ℂ) := by
    rw [eq_ofReal_of_im_eq_zero ha.2, eq_ofReal_of_im_eq_zero hb.2]
    simp
  rw [h]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg ha.1 hb.1, trivial⟩

/-- Division by a real nonnegative complex number preserves reality and
nonnegativity. -/
private lemma div_re_nonneg_and_im_eq_zero {a b : ℂ}
    (ha : 0 ≤ a.re ∧ a.im = 0) (hb : 0 ≤ b.re ∧ b.im = 0) :
    0 ≤ (a / b).re ∧ (a / b).im = 0 := by
  have h : a / b = ((a.re / b.re : ℝ) : ℂ) := by
    rw [eq_ofReal_of_im_eq_zero ha.2, eq_ofReal_of_im_eq_zero hb.2]
    simp
  rw [h]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_nonneg ha.1 hb.1, trivial⟩

/-- A finite sum of complex numbers with nonnegative real parts and zero
imaginary parts is the coercion of a nonnegative real number. -/
private lemma exists_real_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hreal : ∀ i ∈ s, (f i).im = 0)
    (hnonneg : ∀ i ∈ s, 0 ≤ (f i).re) :
    ∃ c : ℝ, 0 ≤ c ∧ (∑ i ∈ s, f i) = (c : ℂ) := by
  classical
  refine ⟨∑ i ∈ s, (f i).re, Finset.sum_nonneg hnonneg, ?_⟩
  calc
    (∑ i ∈ s, f i) = ∑ i ∈ s, (((f i).re : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Complex.ext
      · simp
      · simp [hreal i hi]
    _ = ((∑ i ∈ s, (f i).re : ℝ) : ℂ) := by
      simp

/-- Bundled version of `exists_real_nonneg_sum`. -/
private lemma exists_real_nonneg_sum_of_combined {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, 0 ≤ (f i).re ∧ (f i).im = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ (∑ i ∈ s, f i) = (c : ℂ) := by
  exact exists_real_nonneg_sum s f
    (fun i hi => (h i hi).2) (fun i hi => (h i hi).1)

/-- The real factors occurring in a convergent `q`-Pochhammer product are
multipliable. -/
private lemma multipliable_real_qPochhammer_factors
    (q u : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Multipliable (fun n : ℕ => (1 : ℝ) - u * q ^ n) := by
  have hs0 : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq0 hq1
  have hsn : Summable (fun n : ℕ => ‖-(u * q ^ n)‖) := by
    have hs : Summable (fun n : ℕ => |u| * q ^ n) := hs0.mul_left |u|
    apply hs.congr
    intro n
    simp [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hm : Multipliable (fun n : ℕ => (1 : ℝ) + (-(u * q ^ n))) :=
    multipliable_one_add_of_summable hsn
  simpa only [sub_eq_add_neg] using hm

/-- Coercion from the reals to the complex numbers commutes with a multipliable
infinite product. -/
private lemma ofReal_tprod_of_multipliable (f : ℕ → ℝ) (hf : Multipliable f) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) := by
  have h := (hf.hasProd.map Complex.ofRealHom.toMonoidHom
    Complex.continuous_ofReal).tprod_eq
  simpa using h.symm

/-- On the real interval `q ∈ [0,1)`, an infinite `q`-Pochhammer symbol at a real
argument at most one is real and nonnegative. -/
private lemma qPochhammerInf_ofReal_re_nonneg_and_im_eq_zero
    (q : QParameter) (u : ℝ) (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hu1 : u ≤ 1) :
    0 ≤ (qPochhammerInf q (u : ℂ)).re ∧
      (qPochhammerInf q (u : ℂ)).im = 0 := by
  have hm : Multipliable (fun n : ℕ => (1 : ℝ) - u * (q : ℝ) ^ n) :=
    multipliable_real_qPochhammer_factors (q : ℝ) u hq0 hq1
  have hval : qPochhammerInf q (u : ℂ) =
      ((∏' n : ℕ, (1 - u * (q : ℝ) ^ n) : ℝ) : ℂ) := by
    calc
      qPochhammerInf q (u : ℂ) =
          ∏' n : ℕ, (((1 - u * (q : ℝ) ^ n : ℝ) : ℂ)) := by
        unfold qPochhammerInf
        apply tprod_congr
        intro n
        push_cast
        ring
      _ = ((∏' n : ℕ, (1 - u * (q : ℝ) ^ n) : ℝ) : ℂ) :=
        (ofReal_tprod_of_multipliable _ hm).symm
  rw [hval]
  constructor
  · simp only [Complex.ofReal_re]
    apply tprod_nonneg
    intro n
    have hqn : (q : ℝ) ^ n ≤ 1 := pow_le_one₀ hq0 hq1.le
    have huqn : u * (q : ℝ) ^ n ≤ 1 := by
      calc
        u * (q : ℝ) ^ n ≤ 1 * 1 :=
          mul_le_mul hu1 hqn (pow_nonneg hq0 n) zero_le_one
        _ = 1 := one_mul 1
    exact sub_nonneg.mpr huqn
  · rfl

/-- Version of the preceding lemma with the argument given as a complex number
known to be real. -/
private lemma qPochhammerInf_param_re_nonneg_and_im_eq_zero
    (q : QParameter) (z : ℂ) (hz : z.im = 0) (hz1 : z.re ≤ 1) :
    0 ≤ (qPochhammerInf q z).re ∧
      (qPochhammerInf q z).im = 0 := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1.le
  have hq1 : (q : ℝ) < 1 := q.2.2
  rw [eq_ofReal_of_im_eq_zero hz]
  exact qPochhammerInf_ofReal_re_nonneg_and_im_eq_zero
    q z.re hq0 hq1 hz1

/-- If three real factors lie in `[0,1]`, their product in the association used
by the Pieri weights is at most one. -/
private lemma mul_three_le_one {a b c : ℝ}
    (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    a * (b * c) ≤ 1 := by
  have hbc : b * c ≤ 1 := by
    calc
      b * c ≤ 1 * 1 := mul_le_mul hb1 hc1 hc0 zero_le_one
      _ = 1 := one_mul 1
  calc
    a * (b * c) ≤ 1 * 1 :=
      mul_le_mul ha1 hbc (mul_nonneg hb0 hc0) zero_le_one
    _ = 1 := one_mul 1

/-- Every tableau weight in Borodin–Corwin `7.13'` is nonnegative for the
real parameters, so every monomial coefficient is real and nonnegative. -/
theorem macdonaldPPoly_coeff_nonneg (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) (a : Fin (N + 1) →₀ ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ (macdonaldPPoly N q t lam).coeff a = (c : ℂ) := by
  classical
  have hq0 : 0 ≤ (q : ℝ) := q.2.1.le
  have hq1 : (q : ℝ) ≤ 1 := (q.2.2).le
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := (t.2.2).le
  -- A coefficient is the sum of the weights of tableaux with that exponent.
  simp only [macdonaldPPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine exists_real_nonneg_sum_of_combined _ _ ?_
  intro i _
  split_ifs
  -- Each Pieri weight is a product of ratios of nonnegative real products.
  · apply prod_re_nonneg_and_im_eq_zero_of_combined
    intro x _
    simp only [macdonaldPsi]
    apply prod_re_nonneg_and_im_eq_zero_of_combined
    intro j _
    apply prod_re_nonneg_and_im_eq_zero_of_combined
    intro k _
    apply div_re_nonneg_and_im_eq_zero
    all_goals
      apply mul_re_nonneg_and_im_eq_zero <;>
        apply div_re_nonneg_and_im_eq_zero
      all_goals
        apply qPochhammerInf_param_re_nonneg_and_im_eq_zero
      all_goals
        simp only [← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
      all_goals
        -- Each q-Pochhammer argument is a product of powers in [0,1].
        apply mul_three_le_one <;>
          first
          | assumption
          | positivity
          | (apply pow_le_one₀ <;> assumption)
  · exact ⟨le_rfl, rfl⟩

/-- Interlacing bounds the size of the lower row by the upper row. -/
private theorem interlaces_sum_le {n : ℕ} {a : Fin n → ℕ} {b : Fin (n + 1) → ℕ}
    (h : Interlaces a b) : (∑ i, a i) ≤ ∑ i, b i := by
  calc
    (∑ i, a i) ≤ ∑ i : Fin n, b i.castSucc := by
      exact Finset.sum_le_sum fun i _ => (h i).1
    _ ≤ (∑ i : Fin n, b i.castSucc) + b (Fin.last n) := Nat.le_add_right _ _
    _ = ∑ i, b i := by rw [Fin.sum_univ_castSucc]

/-- The degree of a finitely supported function on a finite type is the sum of
its values. -/
private theorem degree_equivFunOnFinite_symm {n : ℕ} (f : Fin n → ℕ) :
    Finsupp.degree (Finsupp.equivFunOnFinite.symm f) = ∑ i, f i := by
  classical
  change (Finsupp.equivFunOnFinite.symm f).sum (fun _ d => d) = ∑ i, f i
  rw [Finsupp.sum_fintype] <;> simp

/-- Homogeneity by the telescoping exponents of Borodin–Corwin `7.13'`. -/
theorem macdonaldPPoly_isHomogeneous (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) :
    (macdonaldPPoly N q t lam).IsHomogeneous (partitionSize lam) := by
  classical
  unfold macdonaldPPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro T _
  apply MvPolynomial.isHomogeneous_monomial
  cases N with
  | zero =>
      simp [degree_equivFunOnFinite_symm, partitionSize]
  | succ N =>
      rw [degree_equivFunOnFinite_symm]
      /- `a k` is the size of the row preceding the row used at the `k`th
      variable.  The virtual row above the last array row is `lam`. -/
      let a : ℕ → ℕ := fun k =>
        if hk : k ≤ N + 1 then
          ∑ i : Fin k,
            T.1 ⟨⟨k - 1, by omega⟩, ⟨i.1, by
              change (i : ℕ) < k - 1 + 1
              have hi := i.2
              omega⟩⟩
        else partitionSize lam
      -- Interlacing makes the row sizes nondecreasing, including at the top row.
      have ha : Monotone a := by
        apply monotone_nat_of_le_succ
        intro k
        by_cases hk : N + 2 ≤ k
        · have hk₁ : ¬ k ≤ N + 1 := by omega
          have hk₂ : ¬ k + 1 ≤ N + 1 := by omega
          simp [a, hk₁, hk₂]
        have hk' : k < N + 2 := by omega
        have hprop := T.property
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hprop
        by_cases hk0 : k = 0
        · subst k
          simp [a]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hj : j < N + 1 := by omega
          have hj1 : j + 1 ≤ N + 1 := by omega
          have hs := interlaces_sum_le
            (hprop ⟨j, hj⟩)
          by_cases htop : j + 1 < N + 1
          · have hj2 : j + 2 ≤ N + 1 := by omega
            simp [hj, htop] at hs
            simp [a, hj1, hj2]
            exact_mod_cast hs
          · have hj2 : ¬j + 2 ≤ N + 1 := by omega
            have hj_eq : j = N := by omega
            subst j
            simp [hj] at hs
            simp [a, hj2, partitionSize]
            exact_mod_cast hs
      have heval : a (N + 2) - a 0 = partitionSize lam := by
        simp [a]
      calc
        _ = ∑ k : Fin (N + 2), (a (k.1 + 1) - a k.1) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases h : (k : ℕ) ≤ N
          · have hk' : (k : ℕ) ≤ N + 1 := by omega
            have hk'' : (k : ℕ) + 1 ≤ N + 1 := by omega
            simp [a, h, hk', hk'', Fin.sum_univ_succ]
          · have hkeq : (k : ℕ) = N + 1 := by
              have hk_lt : (k : ℕ) < N + 2 := k.2
              omega
            have hkfin : k = Fin.last (N + 1) := by
              apply Fin.ext
              simpa using hkeq
            subst k
            simp [a, partitionSize]
        -- The row-size differences telescope from the empty row to `lam`.
        _ = a (N + 2) - a 0 :=
          (Fin.sum_univ_eq_sum_range (fun k => a (k + 1) - a k) (N + 2)).trans
            (Finset.sum_range_tsub ha (N + 2))
        _ = partitionSize lam := heval

/-- Multiplication by `q` puts the argument in the open unit disk of `qSec`. -/
private theorem qPochhammerInf_mul_q_ne_zero (q : QParameter) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    qPochhammerInf q ((q.1 : ℂ) * u) ≠ 0 := by
  apply qPochhammerInf_ne_zero
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
  exact (mul_le_of_le_one_right q.2.1.le hu).trans_lt q.2.2

/-- Each ratio in the Pieri product for the empty rows cancels. -/
private theorem macdonaldPsi_empty {k : ℕ} (q : QParameter) (t : TParameter)
    (h : Interlaces (fun _ : Fin k => 0) (fun _ : Fin (k + 1) => 0)) :
    macdonaldPsi q t (fun _ => 0) (fun _ => 0) h = 1 := by
  unfold macdonaldPsi
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  let u := (t.1 : ℂ) ^ (j.val - i.val)
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = (t.1 : ℂ) ^ (j.val - i.val) from rfl, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact pow_le_one₀ t.2.1 t.2.2.le
  have hn : qPochhammerInf q ((t.1 : ℂ) * u) ≠ 0 := by
    apply qPochhammerInf_ne_zero
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_right t.2.1 hu).trans_lt t.2.2
  have hd := qPochhammerInf_mul_q_ne_zero q hu
  simp only [Nat.sub_self, pow_zero, one_mul]
  exact div_self (mul_ne_zero (div_ne_zero hn hd) (div_ne_zero hn hd))

/-- The empty tableau gives the constant one in Borodin–Corwin `7.13'`. -/
theorem macdonaldPPoly_empty (N : ℕ) (q : QParameter) (t : TParameter) :
    macdonaldPPoly N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ = 1 := by
  classical
  -- Every entry lies in `Fin 1`, so all entries and exponents are zero.
  have hexp : Finsupp.equivFunOnFinite.symm (fun _ : Fin (N + 1) => (0 : ℕ)) = 0 := by
    ext i
    rfl
  simp only [macdonaldPPoly, Fin.eq_zero, Fin.val_zero, dite_eq_ite, ite_self,
    Finset.sum_const_zero, Nat.sub_zero, hexp]
  calc
    _ = ∑ _ ∈ _, (1 : MvPolynomial (Fin (N + 1)) ℂ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [MvPolynomial.monomial_zero', ← MvPolynomial.C_1]
      apply congrArg MvPolynomial.C
      apply Finset.prod_eq_one
      intro k _
      exact macdonaldPsi_empty q t (fun _ => ⟨le_rfl, le_rfl⟩)
    -- The unique array interlaces, and its contribution is one.
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_attach, Finset.filter_eq_self.mpr ?_]
      · simp
      · intro a _ k i
        simp only [Fin.eq_zero, Fin.val_zero, dite_eq_ite, ite_self, le_refl, and_self]

/-- Splitting the infinite product in `qSec` expresses each inverse tail
as a finite product divided by `(q;q)∞`. -/
private theorem qPochhammerInf_inv_pow_succ (q : QParameter) (m : ℕ) :
    1 / qPochhammerInf q ((q.1 : ℂ) * (q.1 : ℂ) ^ m) =
      qPochhammer q q.1 m / qPochhammerInf q q.1 := by
  have hu : ‖(q.1 : ℂ) ^ m‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact pow_le_one₀ q.2.1.le q.2.2.le
  have hc := qPochhammerInf_mul_q_ne_zero q (u := 1) (by simp)
  have hc' : qPochhammerInf q q.1 ≠ 0 := by simpa only [mul_one] using hc
  apply (div_eq_div_iff (qPochhammerInf_mul_q_ne_zero q hu) hc').2
  simpa only [one_mul, pow_succ'] using (qPochhammer_mul_tail q m).symm

/-- The specialization of `piereFormPsi` gives the ratio for one row in
Borodin–Corwin `135`. -/
private theorem macdonaldPsi_zeroT {k : ℕ} (q : QParameter)
    (mu : Fin k → ℕ) (lam : Fin (k + 1) → ℕ) (h : Interlaces mu lam) :
    macdonaldPsi q zeroT mu lam h =
      ∏ i : Fin k, qPochhammer q q.1 (lam i.castSucc - lam i.succ) /
        (qPochhammer q q.1 (lam i.castSucc - mu i) *
          qPochhammer q q.1 (mu i - lam i.succ)) := by
  unfold macdonaldPsi
  apply Finset.prod_congr rfl
  intro i _
  -- All factors with `j > i` specialize to one.
  rw [Finset.prod_eq_single_of_mem i (by simp)]
  · -- The diagonal factors are inverse tails, with the same tail constant.
    simp only [Nat.sub_self, pow_zero, mul_one, zeroT, Complex.ofReal_zero, zero_mul,
      qPochhammerInf_zero, qPochhammerInf_inv_pow_succ]
    have hc := qPochhammerInf_mul_q_ne_zero q (u := 1) (by simp)
    have hc' : qPochhammerInf q q.1 ≠ 0 := by simpa only [mul_one] using hc
    rw [div_mul_div_comm, div_mul_div_comm,
      div_div_div_cancel_right₀ (mul_ne_zero hc' hc'), one_mul]
  · intro j hj hji
    have hij : i ≤ j := (Finset.mem_filter.mp hj).2
    have hlt : i < j := lt_of_le_of_ne hij hji.symm
    have hexp : j.val - i.val ≠ 0 :=
      Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
    simp only [zeroT, Complex.ofReal_zero, zero_pow hexp, mul_zero, qPochhammerInf_zero,
      div_one, one_mul]

/-- The tableau formula realizes `134` and `135` of Borodin–Corwin at `t = 0`. -/
theorem eval_macdonaldPPoly_zero (N : ℕ) (q : QParameter) (lam : QPartition N)
    (z : Fin (N + 1) → ℂ) :
    MvPolynomial.eval z (macdonaldPPoly N q zeroT lam) = qWhittakerP N q lam z := by
  classical
  -- Evaluating a tableau monomial gives the product of variable powers in `135`.
  simp only [macdonaldPPoly, qWhittakerP, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero (z i)),
    Finsupp.coe_equivFunOnFinite_symm, macdonaldPsi_zeroT]
  -- Both finite sums now use the same arrays and the same row ratios.
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _
    have hinterlaces := (Finset.mem_filter.mp a.property).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k i => hinterlaces k i⟩
  · intro a₁ _ a₂ _ heq
    exact Subtype.ext heq
  · intro a ha
    refine ⟨⟨a, ?_⟩, Finset.mem_attach _ _, rfl⟩
    have hinterlaces := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k i => hinterlaces k i⟩
  · intro a _
    apply mul_comm

end
end PathLaws.Macdonald
