module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingAux

/-! Single-coordinate weight calculations for Borodin–Corwin
`piereFormPsi` and `piereFormPrime`. -/

@[expose] public section
namespace PathLaws.Macdonald
open KPZErgodicity.GridTail Finset
open scoped BigOperators
noncomputable section

private def tailRatio (q : QParameter) (t : TParameter) (u : ℂ) : ℂ :=
  qPochhammerInf q ((t.1 : ℂ) * u) / qPochhammerInf q ((q.1 : ℂ) * u)

private def shiftRatio {K : Type*} [Field K] (q t u : K) : K :=
  (1 - q * u) / (1 - t * u)

-- The two factors removed from the infinite products give the one-step shift.
private lemma tailRatio_mul_q (q : QParameter) (t : TParameter) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    tailRatio q t ((q.1 : ℂ) * u) =
      tailRatio q t u * shiftRatio (q.1 : ℂ) (t.1 : ℂ) u := by
  have ht : ‖(t.1 : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_right t.2.1 hu).trans_lt t.2.2
  have hq : ‖(q.1 : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact (mul_le_of_le_one_right q.2.1.le hu).trans_lt q.2.2
  have ht' : 1 - (t.1 : ℂ) * u ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at ht
    exact (lt_irrefl _ ht)
  have htstep : (1 - (t.1 : ℂ) * u) *
      qPochhammerInf q ((t.1 : ℂ) * ((q.1 : ℂ) * u)) =
      qPochhammerInf q ((t.1 : ℂ) * u) := by
    simpa only [qPochhammer, prod_range_one, pow_zero, mul_one, one_mul, pow_one, mul_assoc, mul_comm u] using
      qPochhammer_mul_tail_arg q ((t.1 : ℂ) * u) 1
  have hqstep : (1 - (q.1 : ℂ) * u) *
      qPochhammerInf q ((q.1 : ℂ) * ((q.1 : ℂ) * u)) =
      qPochhammerInf q ((q.1 : ℂ) * u) := by
    simpa only [qPochhammer, prod_range_one, pow_zero, mul_one, one_mul, pow_one, mul_assoc, mul_comm u] using
      qPochhammer_mul_tail_arg q ((q.1 : ℂ) * u) 1
  have hq' : 1 - (q.1 : ℂ) * u ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hq
    exact (lt_irrefl _ hq)
  have hqtail : qPochhammerInf q ((q.1 : ℂ) * ((q.1 : ℂ) * u)) ≠ 0 := by
    apply qPochhammerInf_ne_zero
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact (mul_le_of_le_one_right q.2.1.le hq.le).trans_lt q.2.2
  unfold tailRatio shiftRatio
  rw [← htstep, ← hqstep]
  field_simp [ht', hq', hqtail]

-- Separate the changed row and column of a triangular product.
private lemma prod_triangle_shift {ι K : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid K]
    (m : ι) (H H' : ι → ι → K) (L R : ι → K) (D : K)
    (h : ∀ i j, i ≤ j → H' i j =
      H i j * (if j = m then if i = m then D else L i else 1) *
        (if i = m ∧ m < j then R j else 1)) :
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·), H' i j) =
      (∏ i, ∏ j ∈ univ.filter (i ≤ ·), H i j) *
        (D * ∏ i ∈ univ.filter (· < m), L i) * (∏ j ∈ univ.filter (m < ·), R j) := by
  classical
  have hc (i : ι) : (∏ j ∈ univ.filter (i ≤ ·), if j = m then if i = m then D else L i else 1) =
      if i ≤ m then if i = m then D else L i else 1 := by
    rw [prod_ite_eq']
    simp
  have hr (i : ι) : (∏ j ∈ univ.filter (i ≤ ·), if i = m ∧ m < j then R j else 1) =
      if i = m then ∏ j ∈ univ.filter (m < ·), R j else 1 := by
    by_cases hi : i = m
    · subst i
      simp only [true_and, ite_true, ← prod_filter, filter_filter]
      exact prod_congr (filter_congr fun j _ => ⟨And.right, fun h => ⟨h.le, h⟩⟩) fun _ _ => rfl
    · simp [hi]
  calc
    _ = ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
        H i j * (if j = m then if i = m then D else L i else 1) *
          (if i = m ∧ m < j then R j else 1) :=
      prod_congr rfl fun i _ => prod_congr rfl fun j hj => h i j (mem_filter.mp hj).2
    _ = _ := by
      simp only [prod_mul_distrib, hc, hr, prod_ite_eq', mem_univ, ite_true]
      congr 1
      congr 1
      rw [← mul_prod_erase _ _ (mem_univ m)]
      simp only [le_refl, ite_true]
      apply congrArg (D * ·)
      rw [prod_filter]
      rw [← prod_erase univ (a := m) (by simp)]
      apply prod_congr rfl
      intro i hi
      have hne := ne_of_mem_erase hi
      simp only [le_iff_lt_or_eq, hne, or_false, ite_false]

private def horizontalFactor {K : Type*} [Field K] {n : ℕ} (F : K → K) (t : K)
    (x : Fin (n + 1) → K) (v : Fin n → K) (i j : Fin n) : K :=
  F (v i / v j) * F (x i.castSucc / (t * x j.succ)) /
    (F (x i.castSucc / (t * v j)) * F (v i / x j.succ))

-- The horizontal factor changes in its first argument, its second argument,
-- or both, according to the position of the decremented lower coordinate.
private lemma lower_horizontal_shift {K : Type*} [Field K] {n : ℕ} (F : K → K)
    (q t : K) (x : Fin (n + 1) → K) (v : Fin n → K) (m : Fin n)
    (hq : q ≠ 0) (hv : v m ≠ 0)
    (hne : ∀ j ≥ m, shiftRatio q t ((v m / q) / x j.succ) ≠ 0)
    (hne' : ∀ j > m, shiftRatio q t ((v m / q) / v j) ≠ 0)
    (hleft : ∀ i ≤ m, F (q * (x i.castSucc / (t * v m))) =
      F (x i.castSucc / (t * v m)) * shiftRatio q t (x i.castSucc / (t * v m)))
    (hleft' : ∀ i < m, F (q * (v i / v m)) =
      F (v i / v m) * shiftRatio q t (v i / v m))
    (hright : ∀ j ≥ m, F (q * ((v m / q) / x j.succ)) =
      F ((v m / q) / x j.succ) * shiftRatio q t ((v m / q) / x j.succ))
    (hright' : ∀ j > m, F (q * ((v m / q) / v j)) =
      F ((v m / q) / v j) * shiftRatio q t ((v m / q) / v j)) :
    let v' := Function.update v m (v m / q)
    let L := fun i => shiftRatio q t (v i / v m) / shiftRatio q t (x i.castSucc / (t * v m))
    let D := shiftRatio q t ((v m / q) / x m.succ) / shiftRatio q t (x m.castSucc / (t * v m))
    let R := fun j => shiftRatio q t ((v m / q) / x j.succ) / shiftRatio q t ((v m / q) / v j)
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F t x v' i j) =
      (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F t x v i j) *
        (D * ∏ i ∈ univ.filter (· < m), L i) * (∏ j ∈ univ.filter (m < ·), R j) := by
  dsimp only
  apply prod_triangle_shift
  intro i j hij
  have he (a b : K) : a / (b * (v m / q)) = q * (a / (b * v m)) := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have he' (a : K) : a / (v m / q) = q * (a / v m) := by
    rw [div_div_eq_mul_div, mul_comm a, mul_div_assoc]
  have hback (a : K) : q * ((v m / q) / a) = v m / a := by
    rw [← mul_div_assoc, mul_div_cancel₀ _ hq]
  -- Each changed factor is just the one-step ratio, with unchanged factors cancelling.
  by_cases hj : j = m
  · subst j
    by_cases hi : i = m
    · subst i
      simp only [ite_true, lt_irrefl, and_false, ite_false, mul_one, Function.update_self,
        horizontalFactor, div_self hv, div_self (div_ne_zero hv hq)]
      rw [he, hleft m le_rfl, ← hback (x m.succ), hright m le_rfl]
      rw [div_mul_div_comm]
      symm
      convert mul_div_mul_right _ _ (hne m le_rfl) using 1; ring
    · have hi' := lt_of_le_of_ne hij hi
      simp [hi, horizontalFactor]
      rw [he', he, hleft _ hij, hleft' _ hi']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  · by_cases hi : i = m
    · subst i
      have hj' := lt_of_le_of_ne hij (Ne.symm hj)
      simp [hj, hj', horizontalFactor]
      rw [← hback (v j), ← hback (x j.succ), hright _ hij, hright' _ hj']
      rw [div_mul_div_comm]
      symm
      convert mul_div_mul_right _ _ (mul_ne_zero (hne j hij) (hne' j hj')) using 1; ring
    · simp [hj, hi, horizontalFactor]

private lemma shiftRatio_ne (q : QParameter) (t : TParameter) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    shiftRatio (q.1 : ℂ) (t.1 : ℂ) u ≠ 0 := by
  have h (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) : 1 - (a : ℂ) * u ≠ 0 := by
    intro e
    have hn : ‖(a : ℂ) * u‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      exact (mul_le_of_le_one_right ha hu).trans_lt ha'
    rw [← sub_eq_zero.mp e, norm_one] at hn
    exact (lt_irrefl _ hn)
  exact div_ne_zero (h q.1 q.2.1.le q.2.2) (h t.1 t.2.1 t.2.2)

private def spectral {K : Type*} [Field K] {n : ℕ} (q t : K)
    (parts : Fin n → ℕ) (i : Fin n) : K :=
  q ^ parts i * t ^ (n - 1 - i.val)

-- Express the four guarded arguments of the horizontal weight in the
-- spectral coordinates used by the bordered determinant.
private lemma spectral_arguments {K : Type*} [Field K] {n : ℕ} (q t : K)
    (hq : q ≠ 0) (ht : t ≠ 0) (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (hm : Interlaces mu lam) (hl : Antitone lam) (i j : Fin n) (hij : i ≤ j) :
    let x := spectral q t lam
    let v := spectral q t mu
    let c := t ^ (j.val - i.val)
    v i / v j = q ^ (mu i - mu j) * c ∧
    x i.castSucc / (t * x j.succ) = q ^ (lam i.castSucc - lam j.succ) * c ∧
    x i.castSucc / (t * v j) = q ^ (lam i.castSucc - mu j) * c ∧
    v i / x j.succ = q ^ (mu i - lam j.succ) * c := by
  have hpow (a b r s : ℕ) (hab : b ≤ a) (hrs : s ≤ r) :
      (q ^ a * t ^ r) / (q ^ b * t ^ s) = q ^ (a - b) * t ^ (r - s) := by
    rw [← div_mul_div_comm]
    simp only [div_eq_mul_inv, ← pow_sub₀ q hq hab, ← pow_sub₀ t ht hrs]
  have h₁ : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hij
  have h₂ : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hij

  have h₄ : mu j ≤ mu i := by
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (hm j).1.trans ((hl (show i.succ ≤ j.castSucc by change i.val + 1 ≤ j.val; omega)).trans (hm i).2)
    · exact le_rfl
  have hdiff : n - 1 - i.val - (n - 1 - j.val) = j.val - i.val := by omega
  have hdiff' : n - i.val - (n - j.val) = j.val - i.val := by omega
  have hj : t * (q ^ lam j.succ * t ^ (n - j.succ.val)) =
      q ^ lam j.succ * t ^ (n - j.val) := by
    rw [show n - j.val = (n - j.succ.val) + 1 by simp only [Fin.val_succ]; omega, pow_succ]
    ring
  have hj' : t * (q ^ mu j * t ^ (n - 1 - j.val)) = q ^ mu j * t ^ (n - j.val) := by
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega, pow_succ]
    ring
  have hjs : n - j.succ.val = n - 1 - j.val := by simp only [Fin.val_succ]; omega
  have hjs' : n - j.succ.val ≤ n - 1 - i.val := by rw [hjs]; omega
  have hc : n - j.val ≤ n - i.val := by omega
  have hn : n - 1 - j.val ≤ n - 1 - i.val := by omega
  simp only [spectral, Fin.val_castSucc, Nat.add_sub_cancel, hj, hj']
  rw [hpow _ _ _ _ h₄ hn, hpow _ _ _ _ (hl (h₁.trans (show j.castSucc ≤ j.succ by change j.val ≤ j.val + 1; omega))) hc,
    hpow _ _ _ _ ((hm j).1.trans (hl h₁)) hc, hpow _ _ _ _ ((hl h₂).trans (hm i).2) hjs',
    hjs, hdiff, hdiff']
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma spectral_psi {n : ℕ} (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hm : Interlaces mu lam) (hl : Antitone lam) :
    macdonaldPsi q t mu lam hm = ∏ i, ∏ j ∈ univ.filter (i ≤ ·),
      horizontalFactor (tailRatio q t) (t.1 : ℂ)
        (spectral (q.1 : ℂ) (t.1 : ℂ) lam) (spectral (q.1 : ℂ) (t.1 : ℂ) mu) i j := by
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j hj
  obtain ⟨v, xx, xv, vx⟩ := spectral_arguments (q.1 : ℂ) (t.1 : ℂ)
    (by exact_mod_cast q.2.1.ne') (by exact_mod_cast ht.ne') mu lam hm hl i j (mem_filter.mp hj).2
  simp only [horizontalFactor, tailRatio, v, xx, xv, vx]

-- An admissible decrement of a lower part changes the horizontal strip
-- weight by the three groups of adjacent q-tail shifts.
private lemma macdonaldPsi_lower_decrement {n : ℕ} (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (mu mu' : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (hm : Interlaces mu lam) (hm' : Interlaces mu' lam) (hl : Antitone lam) (m : Fin n)
    (hdec : mu' m + 1 = mu m) (hfix : ∀ j ≠ m, mu' j = mu j) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let x := spectral Q T lam
    let v := spectral Q T mu
    let L := fun i => shiftRatio Q T (v i / v m) / shiftRatio Q T (x i.castSucc / (T * v m))
    let D := shiftRatio Q T ((v m / Q) / x m.succ) / shiftRatio Q T (x m.castSucc / (T * v m))
    let R := fun j => shiftRatio Q T ((v m / Q) / x j.succ) / shiftRatio Q T ((v m / Q) / v j)
    macdonaldPsi q t mu' lam hm' = macdonaldPsi q t mu lam hm *
      (D * ∏ i ∈ univ.filter (· < m), L i) * (∏ j ∈ univ.filter (m < ·), R j) := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let x := spectral Q T lam
  let v := spectral Q T mu
  let v' := spectral Q T mu'
  have hQ : Q ≠ 0 := by dsimp [Q]; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by dsimp [T]; exact_mod_cast ht.ne'
  have hvm : v m ≠ 0 := mul_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hT)
  have hua : v' m = v m / Q := by
    apply (eq_div_iff hQ).mpr
    simp only [v, v', spectral, ← hdec, pow_succ]
    ring
  have hub (j : Fin n) (hj : j ≠ m) : v' j = v j := by simp [v', v, spectral, hfix j hj]
  have hu : v' = Function.update v m (v m / Q) := by
    funext j
    by_cases hj : j = m
    · subst j; simpa using hua
    · simpa [hj] using hub j hj
  have hleft (i : Fin n) (hi : i ≤ m) : ‖x i.castSucc / (T * v m)‖ ≤ 1 := by
    rw [(spectral_arguments Q T hQ hT mu lam hm hl i m hi).2.2.1]
    exact psi_arg_bound q t _ _
  have hleft' (i : Fin n) (hi : i < m) : ‖v i / v m‖ ≤ 1 := by
    rw [(spectral_arguments Q T hQ hT mu lam hm hl i m hi.le).1]
    exact psi_arg_bound q t _ _
  have hright (j : Fin n) (hj : m ≤ j) : ‖(v m / Q) / x j.succ‖ ≤ 1 := by
    rw [← hua, (spectral_arguments Q T hQ hT mu' lam hm' hl m j hj).2.2.2]
    exact psi_arg_bound q t _ _
  have hright' (j : Fin n) (hj : m < j) : ‖(v m / Q) / v j‖ ≤ 1 := by
    rw [← hua, ← hub j hj.ne', (spectral_arguments Q T hQ hT mu' lam hm' hl m j hj.le).1]
    exact psi_arg_bound q t _ _
  dsimp only
  rw [spectral_psi q t ht mu' lam hm' hl, spectral_psi q t ht mu lam hm hl]
  change (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor (tailRatio q t) T x v' i j) = _
  rw [hu]
  exact lower_horizontal_shift (tailRatio q t) Q T x v m hQ hvm
    (fun j hj => shiftRatio_ne q t (hright j hj)) (fun j hj => shiftRatio_ne q t (hright' j hj))
    (fun i hi => tailRatio_mul_q q t (hleft i hi)) (fun i hi => tailRatio_mul_q q t (hleft' i hi))
    (fun j hj => tailRatio_mul_q q t (hright j hj)) (fun j hj => tailRatio_mul_q q t (hright' j hj))

private def verticalTerm {ι K : Type*} [LinearOrder ι] [Field K]
    (W : ι → ι → K) (S : Finset ι) (i j : ι) : K :=
  if i < j ∧ i ∉ S ∧ j ∈ S then W i j else 1

-- Inserting one mark creates the factors with that mark at the right
-- endpoint and removes those with that mark at the left endpoint.
private lemma prod_vertical_insert {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    (W : ι → ι → K) (S : Finset ι) (m : ι) (hm : m ∉ S)
    (hW : ∀ j > m, j ∈ S → W m j ≠ 0) :
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·), verticalTerm W (insert m S) i j) =
      (∏ i, ∏ j ∈ univ.filter (i ≤ ·), verticalTerm W S i j) *
        (∏ i ∈ univ.filter (· < m), if i ∈ S then 1 else W i m) *
        (∏ j ∈ univ.filter (m < ·), if j ∈ S then (W m j)⁻¹ else 1) := by
  rw [← one_mul (∏ i ∈ univ.filter (· < m), if i ∈ S then 1 else W i m)]
  apply prod_triangle_shift
  intro i j hij
  rcases eq_or_ne j m with rfl | hj
  · rcases eq_or_ne i j with rfl | hi
    · simp [verticalTerm]
    have hij' := lt_of_le_of_ne hij hi
    by_cases h : i ∈ S <;> simp [verticalTerm, hi, h, hm, hij']
  · rcases eq_or_ne i m with rfl | hi
    · have h := lt_of_le_of_ne hij (Ne.symm hj)
      by_cases hjS : j ∈ S
      · simp [verticalTerm, hjS, hm, hj, h, hW _ h hjS]
      · simp [verticalTerm, hjS, hj]
    · simp [verticalTerm, hi, hj]

private def verticalKernel {ι K : Type*} [Field K] (q t : K) (y : ι → K) (i j : ι) : K :=
  shiftRatio q t (y i / (t * y j)) / shiftRatio q t (y i / y j)

-- This is the factor in BC piereFormPrime for an unmarked i and a
-- marked j, expressed using the spectral coordinates of the upper shape.
private lemma verticalKernel_eq {n : ℕ} (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (hn : Antitone nu) (i j : Fin n) (hij : i < j) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let v := spectral Q T nu
    let d := nu i - nu j
    let k := j.val - i.val
    verticalKernel Q T v i j =
      ((1 - Q ^ (d + 1) * T ^ (k - 1)) * (1 - Q ^ d * T ^ (k + 1))) /
        ((1 - Q ^ (d + 1) * T ^ k) * (1 - Q ^ d * T ^ k)) := by
  let Q : ℂ := q.1
  let T : ℂ := t.1
  have hQ : Q ≠ 0 := by dsimp [Q]; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by dsimp [T]; exact_mod_cast ht.ne'
  have e₁ : n - 1 - j.val ≤ n - 1 - i.val := by omega
  have e₂ : n - 1 - j.val + 1 ≤ n - 1 - i.val := by omega
  have e₃ : n - 1 - i.val - (n - 1 - j.val) = j.val - i.val := by omega
  have e₄ : n - 1 - i.val - (n - 1 - j.val + 1) = j.val - i.val - 1 := by omega
  have e₅ : j.val - i.val - 1 + 1 = j.val - i.val := by omega
  have e₆ : T * (Q ^ nu j * T ^ (n - 1 - j.val)) = Q ^ nu j * T ^ (n - 1 - j.val + 1) := by
    rw [pow_succ]; ring
  dsimp only
  change verticalKernel Q T (spectral Q T nu) i j =
    ((1 - Q ^ (nu i - nu j + 1) * T ^ (j.val - i.val - 1)) *
      (1 - Q ^ (nu i - nu j) * T ^ (j.val - i.val + 1))) /
      ((1 - Q ^ (nu i - nu j + 1) * T ^ (j.val - i.val)) *
        (1 - Q ^ (nu i - nu j) * T ^ (j.val - i.val)))
  unfold verticalKernel spectral
  rw [e₆, ← div_mul_div_comm, ← div_mul_div_comm]
  simp only [div_eq_mul_inv, ← pow_sub₀ Q hQ (hn hij.le), ← pow_sub₀ T hT e₂,
    ← pow_sub₀ T hT e₁, e₃, e₄, shiftRatio]
  have hr (a b : ℕ) : T * (Q ^ a * T ^ b) = Q ^ a * T ^ (b + 1) := by rw [pow_succ]; ring
  have hs (a b : ℕ) : Q * (Q ^ a * T ^ b) = Q ^ (a + 1) * T ^ b := by rw [pow_succ', mul_assoc]
  simp only [hr, hs, e₅, mul_inv_rev, inv_inv]
  ring

private lemma shiftRatio_div {K : Type*} [Field K] (q t u v : K) (hv : v ≠ 0) :
    shiftRatio q t (u / v) = (v - q * u) / (v - t * u) := by
  have h (b : K) : 1 - b * (u / v) = (v - b * u) / v := by
    rw [← mul_div_assoc, sub_div, div_self hv]
  unfold shiftRatio
  rw [h q, h t, div_div_div_cancel_right₀ hv]

-- The shift quotients in the horizontal and vertical weights give the
-- same differences as the pivot formula, up to powers of t/q.
private lemma shiftRatio_qmul {K : Type*} [Field K] (q t u v : K)
    (hq : q ≠ 0) (hv : v ≠ 0) :
    shiftRatio q t ((u / q) / v) = (v - u) / (v - (t / q) * u) := by
  rw [shiftRatio_div q t _ _ hv, mul_div_cancel₀ _ hq, div_mul_eq_mul_div, mul_div_assoc]

private lemma shiftRatio_tmul {K : Type*} [Field K] (q t u v : K)
    (hq : q ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) :
    shiftRatio q t (u / (t * v)) = ((t / q) * v - u) / ((t / q) * (v - u)) := by
  rw [shiftRatio_div q t _ _ (mul_ne_zero ht hv)]
  have hn : t * v - q * u = ((t / q) * v - u) * q := by field_simp [hq]
  have hd : t * v - t * u = ((t / q) * (v - u)) * q := by field_simp [hq]
  rw [hn, hd, mul_div_mul_right _ _ hq]

-- The index to the left of the changed one contributes one inverse power of a.
private lemma lower_left_pair {K : Type*} [Field K] (q t w y : K) (b : Bool)
    (hq : q ≠ 0) (ht : t ≠ 0) (hy : y ≠ 0) (h : shiftRatio q t (w / y) ≠ 0) :
    let a := t / q
    let v := if b then w / q else w
    let z := if b then a * w else w
    shiftRatio q t (v / y) *
      (if b then 1 else shiftRatio q t (w / (t * y)) / shiftRatio q t (w / y)) =
      (z - a * y) / (z - y) / a := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [mul_div_cancel₀ _ h, shiftRatio_tmul q t w y hq ht hy, ← div_mul_eq_div_div]
    have hn : t / q * y - w = -(w - t / q * y) := by ring
    have hd : t / q * (y - w) = -((w - y) * (t / q)) := by ring
    rw [hn, hd, neg_div_neg_eq]
  · simp only [ite_true, mul_one]
    rw [shiftRatio_qmul q t w y hq hy, ← div_mul_eq_div_div]
    have hn : t / q * w - t / q * y = (y - w) * (-(t / q)) := by ring
    have hd : (t / q * w - y) * (t / q) = (y - t / q * w) * (-(t / q)) := by ring
    rw [hn, hd, mul_div_mul_right _ _ (neg_ne_zero.mpr (div_ne_zero ht hq))]

-- The index to the right contributes just the ratio of shifted differences.
private lemma lower_right_pair {K : Type*} [Field K] (q t w y : K) (b : Bool)
    (hq : q ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) (h : shiftRatio q t (y / w) ≠ 0) :
    let a := t / q
    let v := if b then w / q else w
    let z := if b then a * w else w
    (if b then (shiftRatio q t (y / (t * w)) / shiftRatio q t (y / w))⁻¹ else 1) /
      shiftRatio q t ((y / q) / v) = (z - a * y) / (z - y) := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ite_false, shiftRatio_qmul q t y w hq hw, one_div,
      inv_div]
  · simp only [ite_true, div_div_div_cancel_right₀ hq, inv_div]
    rw [← div_mul_eq_div_div, div_mul_cancel_right₀ h, shiftRatio_tmul q t y w hq ht hw, inv_div,
      ← mul_sub]

private lemma lower_upper_left {K : Type*} [Field K] (q t x y : K)
    (hq : q ≠ 0) (ht : t ≠ 0) (hy : y ≠ 0) :
    (shiftRatio q t (x / (t * y)))⁻¹ = (t / q) * ((x - y) / (x - (t / q) * y)) := by
  rw [shiftRatio_tmul q t x y hq ht hy, inv_div, ← mul_div_assoc]
  have hn : t / q * (y - x) = -(t / q * (x - y)) := by ring
  have hd : t / q * y - x = -(x - t / q * y) := by ring
  rw [hn, hd, neg_div_neg_eq]

-- To the left the two powers of t/q cancel. At the diagonal there is
-- no lower-lower factor, so the upper-left factor retains its t/q.
private lemma lower_mixed_left {K : Type*} [Field K] (q t x w y : K) (b : Bool)
    (hq : q ≠ 0) (ht : t ≠ 0) (hy : y ≠ 0) (h : shiftRatio q t (w / y) ≠ 0) :
    let a := t / q
    let v := if b then w / q else w
    let z := if b then a * w else w
    shiftRatio q t (v / y) / shiftRatio q t (x / (t * y)) *
      (if b then 1 else shiftRatio q t (w / (t * y)) / shiftRatio q t (w / y)) =
      ((z - a * y) / (z - y)) * ((x - y) / (x - a * y)) := by
  dsimp only
  rw [div_eq_mul_inv, mul_right_comm, lower_left_pair q t w y b hq ht hy h,
    lower_upper_left q t x y hq ht hy, ← mul_assoc,
    div_mul_cancel₀ _ (div_ne_zero ht hq)]

private lemma lower_mixed_right {K : Type*} [Field K] (q t x w y : K) (b : Bool)
    (hq : q ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) (hw : w ≠ 0) (h : shiftRatio q t (y / w) ≠ 0) :
    let a := t / q
    let v := if b then w / q else w
    let z := if b then a * w else w
    shiftRatio q t ((y / q) / x) / shiftRatio q t ((y / q) / v) *
      (if b then (shiftRatio q t (y / (t * w)) / shiftRatio q t (y / w))⁻¹ else 1) =
      ((z - a * y) / (z - y)) * ((x - y) / (x - a * y)) := by
  dsimp only
  rw [mul_comm, mul_div_left_comm, lower_right_pair q t w y b hq ht hw h,
    shiftRatio_qmul q t y x hq hx, mul_comm]

-- The two ranges on either side of the changed lower coordinate account
-- for every upper coordinate, using castSucc on the left and succ on the right.
private lemma prod_at_cut {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (m : Fin n) :
    (∏ i ∈ univ.filter (· < m), f i.castSucc) * f m.castSucc *
      f m.succ * (∏ j ∈ univ.filter (m < ·), f j.succ) = ∏ i, f i := by
  classical
  let G := fun i => f (m.castSucc.succAbove i)
  rw [Fin.prod_univ_succAbove f m.castSucc]
  change _ = f m.castSucc * ∏ i, G i
  rw [← prod_filter_mul_prod_filter_not univ (· < m) G]
  have hL : (∏ i ∈ univ.filter (· < m), G i) =
      ∏ i ∈ univ.filter (· < m), f i.castSucc := by
    apply prod_congr rfl
    intro i hi
    exact congrArg f (Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.mpr (mem_filter.mp hi).2))
  have hm : m ∈ univ.filter (fun i => ¬i < m) := by simp
  have he : (univ.filter (fun i => ¬i < m)).erase m = univ.filter (m < ·) := by
    ext i
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1.symm, fun h => ⟨h.ne', not_lt_of_ge h.le⟩⟩
  rw [hL, ← mul_prod_erase _ _ hm, he]
  have hR (i : Fin n) (h : m ≤ i) : G i = f i.succ :=
    congrArg f (Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h))
  rw [hR m le_rfl, prod_congr rfl (fun i hi => hR i (mem_filter.mp hi).2.le)]
  ac_rfl

private lemma prod_erase_cut {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → M) (m : Fin n) :
    (∏ i ∈ univ.filter (· < m), f i) * (∏ j ∈ univ.filter (m < ·), f j) =
      ∏ j ∈ univ.erase m, f j := by
  classical
  let U := (univ : Finset (Fin n)).erase m
  have hl : U.filter (· < m) = univ.filter (· < m) := by
    ext i
    simp only [U, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  have hr : U.filter (fun i => ¬i < m) = univ.filter (m < ·) := by
    ext i
    simp only [U, mem_erase, mem_filter, mem_univ, and_true, true_and]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1.symm, fun h => ⟨h.ne', not_lt_of_ge h.le⟩⟩
  rw [← hl, ← hr, prod_filter_mul_prod_filter_not]

-- Collect the individual mixed factors into the two quotients in the
-- lower-coordinate determinant pivot, with the scalar for the changed row.
private lemma lower_mixed_product {K : Type*} [Field K] {n : ℕ}
    (q t : K) (x : Fin (n + 1) → K) (y : Fin n → K) (m : Fin n) (S : Finset (Fin n))
    (hq : q ≠ 0) (ht : t ≠ 0) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hl : ∀ i < m, shiftRatio q t (y i / y m) ≠ 0)
    (hr : ∀ i > m, shiftRatio q t (y m / y i) ≠ 0) :
    let a := t / q
    let v := fun i => if i ∈ S then y i / q else y i
    let z := fun i => if i ∈ S then a * y i else y i
    let D := shiftRatio q t (y m / q / x m.succ) / shiftRatio q t (x m.castSucc / (t * y m))
    let L := fun i => shiftRatio q t (v i / y m) / shiftRatio q t (x i.castSucc / (t * y m))
    let R := fun j => shiftRatio q t (y m / q / x j.succ) / shiftRatio q t (y m / q / v j)
    D * (∏ i ∈ univ.filter (· < m), L i) * (∏ j ∈ univ.filter (m < ·), R j) *
      (∏ i ∈ univ.filter (· < m), if i ∈ S then 1 else verticalKernel q t y i m) *
      (∏ j ∈ univ.filter (m < ·), if j ∈ S then (verticalKernel q t y m j)⁻¹ else 1) =
      a * (∏ j ∈ univ.erase m, (z j - a * y m) / (z j - y m)) *
        (∏ i, (x i - y m) / (x i - a * y m)) := by
  intro a v z D L R
  let U := univ.filter (· < m)
  let V := univ.filter (m < ·)
  let f := fun i => (x i - y m) / (x i - a * y m)
  let g := fun j => (z j - a * y m) / (z j - y m)
  let l := fun i => if i ∈ S then 1 else verticalKernel q t y i m
  let r := fun j => if j ∈ S then (verticalKernel q t y m j)⁻¹ else 1
  have hd : D = a * f m.castSucc * f m.succ := by
    dsimp only [D, f, a]
    rw [div_eq_mul_inv, lower_upper_left q t _ _ hq ht (hy m),
      shiftRatio_qmul q t _ _ hq (hx m.succ)]
    ac_rfl
  have hL : (∏ i ∈ U, L i * l i) = ∏ i ∈ U, g i * f i.castSucc := by
    apply prod_congr rfl
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simpa only [l, L, v, g, z, a, f, verticalKernel, decide_eq_true_eq] using
      lower_mixed_left q t (x i.castSucc) (y i) (y m) (decide (i ∈ S)) hq ht (hy m) (hl i hi')
  have hR : (∏ j ∈ V, R j * r j) = ∏ j ∈ V, g j * f j.succ := by
    apply prod_congr rfl
    intro j hj
    have hj' := (mem_filter.mp hj).2
    simpa only [r, R, v, g, z, a, f, verticalKernel, decide_eq_true_eq] using
      lower_mixed_right q t (x j.succ) (y j) (y m) (decide (j ∈ S)) hq ht
        (hx j.succ) (hy j) (hr j hj')
  change D * (∏ i ∈ U, L i) * (∏ j ∈ V, R j) * (∏ i ∈ U, l i) * (∏ j ∈ V, r j) =
    a * (∏ i ∈ univ.erase m, g i) * (∏ i, f i)
  calc
    _ = D * (∏ i ∈ U, L i * l i) * (∏ j ∈ V, R j * r j) := by
      rw [prod_mul_distrib, prod_mul_distrib]
      ac_rfl
    _ = a * ((∏ i ∈ U, g i) * (∏ j ∈ V, g j)) *
        ((∏ i ∈ U, f i.castSucc) * f m.castSucc * f m.succ * (∏ j ∈ V, f j.succ)) := by
      rw [hL, hR, hd, prod_mul_distrib, prod_mul_distrib]
      ac_rfl
    _ = _ := by rw [prod_at_cut, prod_erase_cut]

end
end PathLaws.Macdonald
