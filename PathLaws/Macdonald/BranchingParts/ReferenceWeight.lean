module

public import PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.BranchingParts.StripWeights
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate
import all PathLaws.Macdonald.BranchingParts.RowUpdate
import all PathLaws.Macdonald.BranchingParts.ColumnPoles
import all PathLaws.Macdonald.BranchingParts.MatrixStrip
import all PathLaws.Macdonald.BranchingParts.StripNormalization

/-! Cancellation of q-tail factors on the common reference strip in
Borodin–Corwin `piereFormPsi` and `piereFormPrime`. -/

@[expose] public section
namespace PathLaws.Macdonald

open Finset KPZErgodicity.GridTail
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

private lemma shifted_div (F r : K → K) (q u v : K)
    (hu : F (q * u) = F u * r u) (hv : F (q * v) = F v * r v)
    (hru : r u ≠ 0) (hrv : r v ≠ 0) :
    F u / F v = (F (q * u) / F (q * v)) * (r v / r u) := by
  rw [hu, hv, div_mul_div_comm]
  symm
  convert mul_div_mul_right _ _ (mul_ne_zero hru hrv) using 1; ring

private lemma divide_marked (q t u v : K) (hq : q ≠ 0) :
    q * (u / (t * (q * v))) = u / (t * v) := by
  rw [mul_left_comm t, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hq]

private lemma divide_marked' (q u v : K) (hq : q ≠ 0) :
    q * (u / (q * v)) = u / v := by
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hq]

private def referenceLeft (q t : K) (x : Fin (n + 1) → K) (v : Fin n → K)
    (J : Finset (Fin n)) (i j : Fin n) : K :=
  if i ∉ J ∧ j ∈ J then
    shiftRatio q t (x i.castSucc / (t * (q * v j))) / shiftRatio q t (v i / (q * v j))
  else 1

private def referenceRight (q t : K) (x : Fin (n + 1) → K) (v : Fin n → K)
    (J : Finset (Fin n)) (i : Fin n) (j : Fin (n + 1)) : K :=
  if i ∉ J ∧ j ∈ J.map Fin.castSuccEmb then
    shiftRatio q t (v i / (q * x j)) / shiftRatio q t (x i.castSucc / (t * (q * x j)))
  else 1

-- Compare the horizontal factor before and after marking the forced
-- coordinates in both shapes. A marked left endpoint contributes one.
private lemma horizontal_reference_pair (F : K → K) (q t : K)
    (x x' : Fin (n + 1) → K) (v v' : Fin n → K)
    (J : Finset (Fin n)) (i j : Fin n) (hq : q ≠ 0) (ht : t ≠ 0)
    (hx : ∀ k, x' k = if k ∈ J.map Fin.castSuccEmb then q * x k else x k)
    (hv : ∀ k, v' k = if k ∈ J then q * v k else v k)
    (he : i ∈ J → x i.castSucc = t * v i)
    (hF : F (v i / v j) ≠ 0 ∧ F (v i / x j.succ) ≠ 0)
    (hF' : F (v' i / v' j) ≠ 0 ∧ F (v' i / x' j.succ) ≠ 0)
    (hstep : ∀ u : K, u = v' i / v' j ∨ u = x' i.castSucc / (t * v' j) ∨
        u = v' i / x' j.succ ∨ u = x' i.castSucc / (t * x' j.succ) →
      F (q * u) = F u * shiftRatio q t u ∧ shiftRatio q t u ≠ 0) :
    horizontalFactor F t x' v' i j = horizontalFactor F t x v i j *
      (referenceLeft q t x v J i j * referenceRight q t x v J i j.succ) := by
  have hmem (k : Fin n) : k.castSucc ∈ J.map Fin.castSuccEmb ↔ k ∈ J := by
    change Fin.castSuccEmb k ∈ _ ↔ _
    simp
  by_cases hi : i ∈ J
  · have he' : x' i.castSucc = t * v' i := by
      rw [hx, hv, ite_eq_left ((hmem i).mpr hi), ite_eq_left hi, he hi]
      ring
    have cancelF (X : Fin (n + 1) → K) (V : Fin n → K) (e : X i.castSucc = t * V i)
        (h : F (V i / V j) ≠ 0 ∧ F (V i / X j.succ) ≠ 0) :
        horizontalFactor F t X V i j = 1 := by
      unfold horizontalFactor
      rw [e, mul_div_mul_left _ _ ht, mul_div_mul_left _ _ ht, div_self (mul_ne_zero h.1 h.2)]
    rw [cancelF _ _ he' hF', cancelF _ _ (he hi) hF]
    simp [referenceLeft, referenceRight, hi]
  · have hxi : x' i.castSucc = x i.castSucc := by rw [hx, ite_eq_right (mt (hmem i).mp hi)]
    have hvi : v' i = v i := by simp [hv, hi]
    have hleft :
        F (v' i / v' j) / F (x' i.castSucc / (t * v' j)) =
          (F (v i / v j) / F (x i.castSucc / (t * v j))) * referenceLeft q t x v J i j := by
      by_cases hj : j ∈ J
      · have e₁ := hstep (v' i / v' j) (Or.inl rfl)
        have e₂ := hstep (x' i.castSucc / (t * v' j)) (Or.inr (Or.inl rfl))
        have hvj : v' j = q * v j := by simp [hv, hj]
        simp only [hxi, hvi, hvj] at e₁ e₂ ⊢
        have e := shifted_div F (shiftRatio q t) q _ _ e₁.1 e₂.1 e₁.2 e₂.2
        rw [divide_marked' q _ _ hq, divide_marked q t _ _ hq] at e
        simpa only [referenceLeft, hi, hj, not_false_eq_true, and_self, ite_true] using e
      · have hvj : v' j = v j := by simp [hv, hj]
        simp [hvi, hvj, hxi, referenceLeft, hi, hj]
    have hright :
        F (x' i.castSucc / (t * x' j.succ)) / F (v' i / x' j.succ) =
          (F (x i.castSucc / (t * x j.succ)) / F (v i / x j.succ)) *
            referenceRight q t x v J i j.succ := by
      by_cases hj : j.succ ∈ J.map Fin.castSuccEmb
      · have e₁ := hstep (x' i.castSucc / (t * x' j.succ)) (Or.inr (Or.inr (Or.inr rfl)))
        have e₂ := hstep (v' i / x' j.succ) (Or.inr (Or.inr (Or.inl rfl)))
        have hxj : x' j.succ = q * x j.succ := by simp [hx, hj]
        simp only [hxi, hvi, hxj] at e₁ e₂ ⊢
        have e := shifted_div F (shiftRatio q t) q _ _ e₁.1 e₂.1 e₁.2 e₂.2
        rw [divide_marked q t _ _ hq, divide_marked' q _ _ hq] at e
        simpa only [referenceRight, hi, hj, not_false_eq_true, and_self, ite_true] using e
      · have hxj : x' j.succ = x j.succ := by simp [hx, hj]
        simp [hvi, hxj, hxi, referenceRight, hi, hj]
    unfold horizontalFactor
    rw [← div_mul_div_comm, ← div_mul_div_comm, hleft, hright]
    ac_rfl

private lemma reference_right_reindex (q t : K) (x : Fin (n + 1) → K) (v : Fin n → K)
    (J : Finset (Fin n)) (i : Fin n) :
    (∏ j ∈ univ.filter (i ≤ ·), referenceRight q t x v J i j.succ) =
      ∏ j ∈ univ.filter (i ≤ ·), referenceRight q t x v J i j.castSucc := by
  let f := referenceRight q t x v J i
  calc
    _ = ∏ j ∈ univ.filter (i.castSucc < ·), f j := by
      rw [product_right_succ]
      simp only [Fin.castSucc_lt_succ_iff, f]
    _ = ∏ j ∈ univ.filter (i < ·), f j.castSucc := by
      simp only [prod_filter, Fin.prod_univ_castSucc (n := n), Fin.castSucc_lt_castSucc_iff]
      have he : Fin.last n ∉ J.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      simp [f, referenceRight, he]
    _ = _ := by
      have hdiag : referenceRight q t x v J i i.castSucc = 1 := by
        simp [referenceRight]
      rw [← prod_erase (univ.filter (i ≤ ·)) hdiag]
      refine prod_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.ne', h.le⟩, fun h => lt_of_le_of_ne h.2 h.1.symm⟩

private lemma upperVertical_reference_reindex (q t : K) (x : Fin (n + 1) → K) (J : Finset (Fin n)) :
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·),
      verticalTerm (upperVerticalKernel q t x) (J.map Fin.castSuccEmb) i j) =
      ∏ i : Fin n, ∏ j ∈ univ.filter (i ≤ ·),
        verticalTerm (upperVerticalKernel q t x) (J.map Fin.castSuccEmb) i.castSucc j.castSucc := by
  let U := J.map Fin.castSuccEmb
  have he : Fin.last n ∉ U := by simp [U, Fin.castSucc_ne_last]
  simp only [prod_filter]
  rw [Fin.prod_univ_castSucc (n := n)]
  have hl (j : Fin (n + 1)) : verticalTerm (upperVerticalKernel q t x) U (Fin.last n) j = 1 := by
    simp [verticalTerm, not_lt_of_ge (Fin.le_last j)]
  have hr (i : Fin (n + 1)) : verticalTerm (upperVerticalKernel q t x) U i (Fin.last n) = 1 := by
    simp [verticalTerm, he]
  change ((∏ i : Fin n, ∏ j : Fin (n + 1),
      if i.castSucc ≤ j then verticalTerm (upperVerticalKernel q t x) U i.castSucc j else 1) *
      ∏ j : Fin (n + 1), if Fin.last n ≤ j then verticalTerm (upperVerticalKernel q t x) U (Fin.last n) j else 1) = _
  simp only [hl, ite_self, prod_const_one, mul_one]
  apply prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp only [hr, ite_self, mul_one, Fin.castSucc_le_castSucc_iff, U]

private lemma vertical_reference_pair (q t : K) (x : Fin (n + 1) → K) (v v' : Fin n → K)
    (J : Finset (Fin n)) (i j : Fin n) (hij : i ≤ j)
    (hv : ∀ k, v' k = if k ∈ J then q * v k else v k)
    (he : j ∈ J → x j.castSucc = t * v j)
    (hR : i < j → i ∉ J → j ∈ J →
      shiftRatio q t (x i.castSucc / (q * x j.castSucc)) ≠ 0 ∧
        shiftRatio q t (x i.castSucc / (t * (q * x j.castSucc))) ≠ 0) :
    referenceLeft q t x v J i j * referenceRight q t x v J i j.castSucc *
      verticalTerm (upperVerticalKernel q t x) (J.map Fin.castSuccEmb) i.castSucc j.castSucc =
      verticalTerm (verticalKernel q t v') J i j := by
  have hmem (k : Fin n) : k.castSucc ∈ J.map Fin.castSuccEmb ↔ k ∈ J := by
    change Fin.castSuccEmb k ∈ _ ↔ _
    simp
  by_cases hi : i ∈ J
  · simp [referenceLeft, referenceRight, verticalTerm, hmem, hi]
  by_cases hj : j ∈ J
  · have hlt : i < j := lt_of_le_of_ne hij (fun e => hi (e.symm ▸ hj))
    have hv₁ : v' i = v i := by simp [hv, hi]
    have hv₂ : v' j = q * v j := by simp [hv, hj]
    have hh : t * (q * v j) = q * x j.castSucc := by rw [he hj]; ring
    have hr := hR hlt hi hj
    simp only [referenceLeft, referenceRight, verticalTerm, upperVerticalKernel, verticalKernel,
      Fin.castSucc_lt_castSucc_iff, hmem, hi, hj, hlt, not_false_eq_true, and_self, ite_true, hv₁, hv₂, hh]
    rw [mul_assoc, div_mul_div_cancel₀ hr.2, div_mul_div_cancel₀' hr.1]
  · simp [referenceLeft, referenceRight, verticalTerm, hmem, hi, hj]

private lemma spectral_argument_bounds (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (mu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ)
    (hm : Interlaces mu lam) (hl : Antitone lam) (i j : Fin n) (hij : i ≤ j) :
    let Q : ℂ := q.1
    let T : ℂ := t.1
    let x := spectral Q T lam
    let v := spectral Q T mu
    ‖v i / v j‖ ≤ 1 ∧ ‖x i.castSucc / (T * v j)‖ ≤ 1 ∧
      ‖v i / x j.succ‖ ≤ 1 ∧ ‖x i.castSucc / (T * x j.succ)‖ ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := spectral_arguments (q.1 : ℂ) (t.1 : ℂ)
    (by exact_mod_cast q.2.1.ne') (by exact_mod_cast ht.ne') mu lam hm hl i j hij
  dsimp only
  rw [h₁, h₂, h₃, h₄]
  exact ⟨psi_arg_bound q t _ _, psi_arg_bound q t _ _, psi_arg_bound q t _ _, psi_arg_bound q t _ _⟩

private lemma reference_weights_eq (q : QParameter) (t : TParameter) (ht : 0 < t.1)
    (nu : Fin n → ℕ) (lam : Fin (n + 1) → ℕ) (hn : Antitone nu) (hl : Antitone lam)
    (hb : ∀ j, lam j.succ ≤ nu j ∧ nu j ≤ lam j.castSucc + 1) :
    let J := forcedUpperSet lam nu
    rowCoefficient q t nu lam J = columnCoefficient q t nu lam (J.map Fin.castSuccEmb) := by
  classical
  let J := forcedUpperSet lam nu
  let U := J.map Fin.castSuccEmb
  let mu := decrementParts nu J
  let kap := incrementParts lam U
  have hJ (j : Fin n) : j ∈ J ↔ nu j = lam j.castSucc + 1 := by simp [J, forcedUpperSet]
  -- Mark only forced upper endpoints. Both horizontal strips then interlace.
  have hrow : Interlaces mu lam ∧ ∀ j ∈ J, 0 < nu j := by
    apply (interlaces_decrement_iff lam nu hb J).mpr
    refine ⟨fun j hj => (hJ j).mpr hj, fun j hj he => ?_⟩
    have hj' := (hJ j).mp he
    have hh := hl j.castSucc_lt_succ.le
    omega
  have hk : Interlaces nu kap := by
    apply (interlaces_increment_iff lam nu hb U).mpr
    refine ⟨fun j hj => mem_map.mpr ⟨j, (hJ j).mpr hj, rfl⟩, ?_⟩
    intro j hj hj'
    obtain ⟨i, hi, e⟩ := mem_map.mp hj'
    change i.castSucc = j.succ at e
    have hval : i.val = j.val + 1 := congrArg Fin.val e
    have he := hn (show j ≤ i by change j.val ≤ i.val; omega)
    have hi' := (hJ i).mp hi
    rw [e] at hi'
    omega
  have hkap := interlaced_upper_antitone _ _ hk
  let Q : ℂ := q.1
  let T : ℂ := t.1
  let x := spectral Q T lam
  let x' := spectral Q T kap
  let v := spectral Q T mu
  let v' := spectral Q T nu
  let F := tailRatio q t
  have hQ : Q ≠ 0 := by change (q.1 : ℂ) ≠ 0; exact_mod_cast q.2.1.ne'
  have hT : T ≠ 0 := by change (t.1 : ℂ) ≠ 0; exact_mod_cast ht.ne'
  have hx (i : Fin (n + 1)) : x' i = if i ∈ U then Q * x i else x i :=
    spectral_increment Q T lam U i
  have hv (j : Fin n) : v' j = if j ∈ J then Q * v j else v j := by
    have he := spectral_decrement (t := T) hQ nu J hrow.2 j
    by_cases hj : j ∈ J
    · simp only [v, v', hj, ite_true] at he ⊢
      rw [he, mul_div_cancel₀ _ hQ]
    · simpa only [v, v', hj, ite_false] using he.symm
  have hpad (j : Fin n) (hj : j ∈ J) : x j.castSucc = T * v j := by
    have h : mu j = lam j.castSucc := by
      simp [mu, decrementParts, hj, (hJ j).mp hj]
    have he : n - j.val = n - 1 - j.val + 1 := by omega
    simp only [x, v, spectral, Nat.add_sub_cancel, Fin.val_castSucc, h]
    rw [he, pow_succ]
    ring
  -- Shift each horizontal factor using the q-product recurrence at marked endpoints.
  have hH (i j : Fin n) (hij : i ≤ j) : horizontalFactor F T x' v' i j =
      horizontalFactor F T x v i j *
        (referenceLeft Q T x v J i j * referenceRight Q T x v J i j.succ) := by
    have b := spectral_argument_bounds q t ht mu lam hrow.1 hl i j hij
    have b' := spectral_argument_bounds q t ht nu kap hk hkap i j hij
    refine horizontal_reference_pair F Q T x x' v v' J i j hQ hT hx hv (hpad i)
      ⟨psi_factor_ne q t b.1, psi_factor_ne q t b.2.2.1⟩
      ⟨psi_factor_ne q t b'.1, psi_factor_ne q t b'.2.2.1⟩ ?_
    intro u hu
    have hbu : ‖u‖ ≤ 1 := by
      rcases hu with rfl | rfl | rfl | rfl
      · exact b'.1
      · exact b'.2.1
      · exact b'.2.2.1
      · exact b'.2.2.2
    exact ⟨tailRatio_mul_q q t hbu, shiftRatio_ne q t hbu⟩
  let LC := fun i j => referenceLeft Q T x v J i j
  let RC := fun i (j : Fin n) => referenceRight Q T x v J i j.castSucc
  let V := verticalTerm (verticalKernel Q T v') J
  let V' := fun i j : Fin n => verticalTerm (upperVerticalKernel Q T x) U i.castSucc j.castSucc
  have hHprod :
      (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F T x' v' i j) =
        (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F T x v i j) *
          ((∏ i, ∏ j ∈ univ.filter (i ≤ ·), LC i j) * (∏ i, ∏ j ∈ univ.filter (i ≤ ·), RC i j)) := by
    calc
      _ = ∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F T x v i j *
          (LC i j * referenceRight Q T x v J i j.succ) :=
        prod_congr rfl fun i _ => prod_congr rfl fun j hj => hH i j (mem_filter.mp hj).2
      _ = _ := by
        simp only [prod_mul_distrib, RC]
        rw [prod_congr rfl (fun i _ => reference_right_reindex Q T x v J i)]
  -- The vertical factors supply the reciprocal corrections after reindexing.
  have hVprod :
      ((∏ i, ∏ j ∈ univ.filter (i ≤ ·), LC i j) * (∏ i, ∏ j ∈ univ.filter (i ≤ ·), RC i j)) *
        (∏ i, ∏ j ∈ univ.filter (i ≤ ·), V' i j) = ∏ i, ∏ j ∈ univ.filter (i ≤ ·), V i j := by
    simp_rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j hj
    refine vertical_reference_pair Q T x v v' J i j (mem_filter.mp hj).2 hv (hpad j) ?_
    intro hij hi hj'
    have hmem (k : Fin n) : k.castSucc ∈ U ↔ k ∈ J := by
      change Fin.castSuccEmb k ∈ _ ↔ _
      simp [U]
    have hxi : x' i.castSucc = x i.castSucc := by simp [hx, hmem, hi]
    have hxj : x' j.castSucc = Q * x j.castSucc := by simp [hx, hmem, hj']
    have hij' := Fin.castSucc_lt_castSucc_iff.mpr hij
    have ha₁ := spectral_div_tpow_norm q t ht kap hkap i.castSucc j.castSucc hij'.le 0 (Nat.zero_le _)
    have ha₂ := spectral_div_tpow_norm q t ht kap hkap i.castSucc j.castSucc hij'.le 1 (by omega)
    change ‖x' i.castSucc / (T ^ 0 * x' j.castSucc)‖ ≤ 1 at ha₁
    change ‖x' i.castSucc / (T ^ 1 * x' j.castSucc)‖ ≤ 1 at ha₂
    simp only [pow_zero, one_mul, hxi, hxj] at ha₁
    simp only [pow_one, hxi, hxj] at ha₂
    exact ⟨shiftRatio_ne q t ha₁, shiftRatio_ne q t ha₂⟩
  change rowCoefficient q t nu lam J = columnCoefficient q t nu lam U
  unfold rowCoefficient columnCoefficient
  rw [dite_eq_left (show Interlaces (decrementParts nu J) lam ∧ ∀ j ∈ J, 0 < nu j from hrow),
    dite_eq_left (show Interlaces nu (incrementParts lam U) from hk)]
  unfold rowStripWeight columnStripWeight
  rw [spectral_psi q t ht mu lam hrow.1 hl, spectral_psi q t ht nu kap hk hkap,
    upperVertical_reference_reindex Q T x J]
  change _ * (∏ i, ∏ j ∈ univ.filter (i ≤ ·), V i j) =
    (∏ i, ∏ j ∈ univ.filter (i ≤ ·), horizontalFactor F T x' v' i j) *
      (∏ i, ∏ j ∈ univ.filter (i ≤ ·), V' i j)
  rw [hHprod, mul_assoc, hVprod]

end
end PathLaws.Macdonald
