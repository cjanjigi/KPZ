/-
The tensor Lagrange coefficient formula below is adapted from Google DeepMind PaperLib
(Apache-2.0), PaperLib/RingTheory/MvPolynomial/CombinatorialNullstellensatz.lean,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819.
The lemmas and their imports and proof scripts are adapted to this package.
-/
module

public import PathLaws.Macdonald.TorusVacuumNormAux2

public import PathLaws.Macdonald.TorusPreliminaries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Separation.CompletelyRegular

/-! The finite q-Dyson calculation for the approved replacement derivation of
Borodin–Corwin `9ex1d`. -/

@[expose] public section

open scoped BigOperators
open Finset KPZErgodicity.GridTail MvPolynomial

namespace PathLaws.Macdonald

noncomputable section

private def dysonPolynomial (N k : ℕ) (q : ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), ∏ r ∈ range k,
    (X j - C (q ^ r) * X i) * (X i - C (q ^ (r + 1)) * X j)

private lemma pow_q_injective (q : QParameter) : Function.Injective (fun a : ℕ => (q.1 : ℂ) ^ a) := by
  intro a b hab
  apply (pow_right_strictAnti₀ q.2.1 q.2.2).injective
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hab

private lemma dyson_grid_point (N k : ℕ) (hk : 0 < k) (q : QParameter)
    (c : Fin (N + 1) → ℕ) (hc : ∀ i, c i ≤ N * k)
    (hvalue : eval (fun i => (q.1 : ℂ) ^ c i) (dysonPolynomial N k q.1) ≠ 0) :
    c = fun i : Fin (N + 1) => (i : ℕ) * k := by
  -- Each factor forbids an interval of differences between exponents.
  have hgap (i j : Fin (N + 1)) (hij : i < j) :
      c i + k ≤ c j ∨ c j + (k + 1) ≤ c i := by
    by_contra! h
    apply hvalue
    simp only [dysonPolynomial, map_prod, map_mul, map_sub, eval_X, eval_C]
    apply prod_eq_zero (mem_univ i)
    apply prod_eq_zero (mem_filter.mpr ⟨mem_univ j, hij⟩)
    by_cases hle : c i ≤ c j
    · have he : c j = c j - c i + c i := by omega
      apply prod_eq_zero (mem_range.mpr (show c j - c i < k by omega))
      rw [show (q.1 : ℂ) ^ c j = (q.1 : ℂ) ^ (c j - c i) * (q.1 : ℂ) ^ c i by
        rw [← pow_add, ← he], sub_self, zero_mul]
    · have he : c i = (c i - c j - 1 + 1) + c j := by omega
      apply prod_eq_zero (mem_range.mpr (show c i - c j - 1 < k by omega))
      rw [show (q.1 : ℂ) ^ c i = (q.1 : ℂ) ^ (c i - c j - 1 + 1) * (q.1 : ℂ) ^ c j by
        rw [← pow_add, ← he], sub_self, mul_zero]
  have hinj : Function.Injective c := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · rcases hgap i j hij with h' | h' <;> omega
    · exact hij
    · rcases hgap j i hij with h' | h' <;> omega
  let s := univ.image c
  have hs : s.card = N + 1 := by simp [s, card_image_of_injective _ hinj]
  let r : Fin (N + 1) ≃ s := Equiv.ofBijective
    (fun i => ⟨c i, mem_image_of_mem c (mem_univ i)⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨i, rfl⟩⟩
  let e : Equiv.Perm (Fin (N + 1)) := (s.orderIsoOfFin hs).toEquiv.trans r.symm
  have he (i : Fin (N + 1)) : c (e i) = s.orderEmbOfFin hs i :=
    congrArg Subtype.val (r.apply_symm_apply ((s.orderIsoOfFin hs) i))
  have hsorted : StrictMono (c ∘ e) := fun i j hij => by
    change c (e i) < c (e j)
    rw [he, he]
    exact (s.orderEmbOfFin hs).strictMono hij
  have hstep (i : Fin N) : c (e i.castSucc) + k ≤ c (e i.succ) := by
    have h := hsorted (Fin.castSucc_lt_succ (i := i))
    change c (e i.castSucc) < c (e i.succ) at h
    rcases lt_trichotomy (e i.castSucc) (e i.succ) with hlt | heq | hgt
    · rcases hgap _ _ hlt with h' | h' <;> omega
    · rw [heq] at h
      exact (lt_irrefl _ h).elim
    · rcases hgap _ _ hgt with h' | h' <;> omega
  -- The sorted exponents have total span at most N*k, so every gap is exactly k.
  let d (i : Fin (N + 1)) : ℤ := (c (e i) : ℤ) - (i : ℕ) * (k : ℤ)
  have hd : Monotone d := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := hstep i
    simpa only [d, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      using (show (c (e i.castSucc) : ℤ) - (i : ℕ) * (k : ℤ) ≤
        (c (e i.succ) : ℤ) - ((i : ℕ) * (k : ℤ) + k) by omega)
  have hzero (i) : d i = 0 := by
    have hlo := hd (Fin.zero_le i)
    have hhi := hd (Fin.le_last i)
    have hlast := hc (e (Fin.last N))
    simp only [d, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero] at hlo
    simp only [d, Fin.val_last] at hhi
    rw [← Nat.cast_mul] at hhi
    dsimp only [d]
    omega
  have hcoord (i : Fin (N + 1)) : c (e i) = (i : ℕ) * k := by
    have h := hzero i
    simp only [d, ← Nat.cast_mul] at h
    omega
  -- An inverted adjacent pair would require a gap of at least k+1.
  have hemono : StrictMono e := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_contra! h
    have hlt := lt_of_le_of_ne h (fun heq => (Fin.castSucc_lt_succ (i := i)).ne (e.injective heq.symm))
    have hgap' := hgap _ _ hlt
    rw [hcoord, hcoord, Fin.val_succ, Fin.val_castSucc, Nat.add_mul] at hgap'
    omega
  have he' : (e : Fin (N + 1) → Fin (N + 1)) = id :=
    (hemono.range_inj_of_wellFoundedLT strictMono_id).mp (by
      rw [e.surjective.range_eq, Set.range_id])
  funext i
  simpa only [congrFun he' i, id_eq] using hcoord i


private lemma prod_range_blocks {A : Type*} [CommMonoid A] (f : ℕ → A) (m k : ℕ) :
    (∏ j ∈ range m, ∏ r ∈ range k, f (j * k + r)) = ∏ r ∈ range (m * k), f r := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, ih, Nat.succ_mul, prod_range_add]

private lemma prod_fin_lt {A : Type*} [CommMonoid A] {N : ℕ} (i : Fin (N + 1)) (f : ℕ → A) :
    (∏ j ∈ univ.filter (· < i), f (j : ℕ)) = ∏ r ∈ range (i : ℕ), f r := by
  apply prod_bij (fun j : Fin (N + 1) => fun _ => (j : ℕ))
  · intro j hj
    simpa using hj
  · exact fun _ _ _ _ h => Fin.ext h
  · intro r hr
    have h := mem_range.mp hr
    exact ⟨⟨r, h.trans i.isLt⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  · intros
    rfl

private lemma prod_fin_gt {A : Type*} [CommMonoid A] {N : ℕ} (i : Fin (N + 1)) (f : ℕ → A) :
    (∏ j ∈ univ.filter (i < ·), f (j : ℕ)) =
      ∏ r ∈ range (N - (i : ℕ)), f ((i : ℕ) + r + 1) := by
  apply prod_nbij' (fun j : Fin (N + 1) => (j : ℕ) - (i : ℕ) - 1)
    (fun r => ⟨((i : ℕ) + r + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  all_goals intro x hx
  · simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hx
    simp only [mem_range]
    have := x.isLt
    omega
  · have h := mem_range.mp hx
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hx
    apply Fin.ext
    have := x.isLt
    simp only [show (i : ℕ) + ((x : ℕ) - (i : ℕ) - 1) + 1 = (x : ℕ) by omega,
      Nat.mod_eq_of_lt x.isLt]
  · have h := mem_range.mp hx
    simp only [Nat.mod_eq_of_lt (show (i : ℕ) + x + 1 < N + 1 by omega)]
    omega
  · simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hx
    rw [show (i : ℕ) + ((x : ℕ) - (i : ℕ) - 1) + 1 = (x : ℕ) by omega]

private lemma prod_range_erase_split {A : Type*} [CommMonoid A] (f : ℕ → A) {c m : ℕ}
    (hc : c ≤ m) :
    (∏ r ∈ (range (m + 1)).erase c, f r) =
      (∏ r ∈ range c, f r) * ∏ r ∈ range (m - c), f (c + r + 1) := by
  rw [← prod_filter_mul_prod_filter_not _ (· < c)]
  congr 1
  · congr 1
    ext r
    simp
    omega
  · apply prod_bij (fun r _ => r - c - 1)
    · intro r hr
      simp only [mem_filter, mem_erase, mem_range] at hr ⊢
      omega
    · intro a ha b hb h
      simp only [mem_filter, mem_erase, mem_range] at ha hb
      omega
    · intro r hr
      simp only [mem_range] at hr
      refine ⟨c + r + 1, ?_, by omega⟩
      simp only [mem_filter, mem_erase, mem_range]
      omega
    · intro r hr
      simp only [mem_filter, mem_erase, mem_range] at hr
      rw [show c + (r - c - 1) + 1 = r by omega]

private lemma qFactorial_ne_zero (q : QParameter) (m : ℕ) :
    qPochhammer q q.1 m ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro r _
  rw [← pow_succ']
  exact sub_ne_zero.mpr (fun h => (Nat.succ_ne_zero r) ((pow_q_injective q)
    (show (q.1 : ℂ) ^ (r + 1) = (q.1 : ℂ) ^ 0 by simp [← h])))

private lemma qFactorial_blocks (q : QParameter) (k m : ℕ) :
    (∏ i : Fin (m + 1), qPochhammer q q.1 (((i : ℕ) + 1) * k)) =
      qPochhammer q q.1 ((m + 1) * k) *
        ∏ i : Fin (m + 1), qPochhammer q q.1 ((i : ℕ) * k) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp [qPochhammer, mul_comm]

private lemma dyson_grid_quotient (N k : ℕ) (q : QParameter) :
    let Q := (q.1 : ℂ)
    let x : Fin (N + 1) → ℂ := fun i => Q ^ ((i : ℕ) * k)
    let U := (range (N * k + 1)).image (fun c => Q ^ c)
    eval x (dysonPolynomial N k Q) / (∏ i, ∏ u ∈ U.erase (x i), (x i - u)) =
      qPochhammer q q.1 ((N + 1) * k) / qPochhammer q q.1 k ^ (N + 1) := by
  classical
  dsimp only
  let Q := (q.1 : ℂ)
  let x : Fin (N + 1) → ℂ := fun i => Q ^ ((i : ℕ) * k)
  let L (i : Fin (N + 1)) := ∏ r ∈ range ((i : ℕ) * k), (x i - Q ^ r)
  let H (i : Fin (N + 1)) (d : ℕ) :=
    ∏ r ∈ range ((N - (i : ℕ)) * k), (1 - Q ^ (d + r + 1))
  let A (i : Fin (N + 1)) := L i * x i ^ ((N - (i : ℕ)) * k)
  -- The first factor of each pair contributes the grid factors below x_i.
  have hlow (j : Fin (N + 1)) :
      (∏ i ∈ univ.filter (· < j), ∏ r ∈ range k, (x j - Q ^ r * x i)) = L j := by
    rw [prod_fin_lt j (fun i => ∏ r ∈ range k, (x j - Q ^ r * Q ^ (i * k)))]
    simp only [L, ← pow_add, add_comm _ (_ * k)]
    exact prod_range_blocks (fun r => x j - Q ^ r) j k
  -- The second factor contributes the grid factors above x_i, shifted by k powers of q.
  have hhigh (i : Fin (N + 1)) :
      (∏ j ∈ univ.filter (i < ·), ∏ r ∈ range k, (x i - Q ^ (r + 1) * x j)) =
        x i ^ ((N - (i : ℕ)) * k) * H i k := by
    rw [prod_fin_gt i (fun j => ∏ r ∈ range k, (x i - Q ^ (r + 1) * Q ^ (j * k)))]
    have hf (j r : ℕ) :
        x i - Q ^ (r + 1) * Q ^ (((i : ℕ) + j + 1) * k) =
          x i * (1 - Q ^ (k + (j * k + r) + 1)) := by
      dsimp only [x]
      rw [mul_sub, mul_one, ← pow_add, ← pow_add]
      congr 2
      rw [Nat.add_mul, Nat.add_mul]
      omega
    simp_rw [hf]
    rw [prod_range_blocks (fun r => x i * (1 - Q ^ (k + r + 1))),
      prod_mul_distrib]
    simp [H]
  have hnum : eval x (dysonPolynomial N k Q) = ∏ i, A i * H i k := by
    simp only [dysonPolynomial, map_prod, map_sub, map_mul, eval_X, eval_C]
    simp_rw [prod_mul_distrib]
    rw [show (∏ i, ∏ j ∈ univ.filter (i < ·), ∏ r ∈ range k, (x j - Q ^ r * x i)) =
        ∏ j, ∏ i ∈ univ.filter (· < j), ∏ r ∈ range k, (x j - Q ^ r * x i) by
      simp only [prod_filter]
      exact prod_comm]
    simp_rw [hlow, hhigh, ← prod_mul_distrib, A, mul_assoc]
  have hden (i : Fin (N + 1)) :
      (∏ u ∈ ((range (N * k + 1)).image (fun c => Q ^ c)).erase (x i), (x i - u)) =
        A i * H i 0 := by
    have hci : (i : ℕ) * k ≤ N * k := Nat.mul_le_mul_right k (by omega)
    rw [show ((range (N * k + 1)).image (fun c => Q ^ c)).erase (x i) =
        ((range (N * k + 1)).erase ((i : ℕ) * k)).image (fun c => Q ^ c) by
      ext u
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨hne, c, hc, rfl⟩
        exact ⟨c, ⟨fun h => hne (congrArg (Q ^ ·) h), hc⟩, rfl⟩
      · rintro ⟨c, ⟨hne, hc⟩, rfl⟩
        exact ⟨fun h => hne (pow_q_injective q h), c, hc, rfl⟩,
      prod_image (pow_q_injective q).injOn, prod_range_erase_split _ hci,
      ← Nat.sub_mul]
    change (∏ r ∈ range ((i : ℕ) * k), (x i - Q ^ r)) *
      (∏ r ∈ range ((N - (i : ℕ)) * k), (x i - Q ^ ((i : ℕ) * k + r + 1))) = _
    have hf (r : ℕ) : x i - Q ^ ((i : ℕ) * k + r + 1) =
        x i * (1 - Q ^ (0 + r + 1)) := by
      dsimp only [x]
      rw [zero_add, mul_sub, mul_one, ← pow_add, add_assoc]
    simp_rw [hf]
    simp only [prod_mul_distrib, prod_const, card_range, A, H, L, mul_assoc]
  have hA (i) : A i ≠ 0 := by
    apply mul_ne_zero
    · apply prod_ne_zero_iff.mpr
      intro r hr
      exact sub_ne_zero.mpr (fun h => (mem_range.mp hr).ne (pow_q_injective q h).symm)
    · exact pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr q.2.1.ne'))
  let P := qPochhammer q q.1
  have hP (i : Fin (N + 1)) : H i 0 = P ((N - (i : ℕ)) * k) := by
    simp only [H, P, Q, qPochhammer, zero_add, pow_succ']
  have hshift (i : Fin (N + 1)) :
      P k * H i k = P (((N - (i : ℕ)) + 1) * k) := by
    dsimp only [P, H, qPochhammer, Q]
    rw [Nat.add_mul, one_mul, add_comm _ k, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro r _
    rw [pow_succ']
  -- After cancelling the common factors, the remaining q-factorials telescope.
  change eval x (dysonPolynomial N k Q) / (∏ i : Fin (N + 1),
    ∏ u ∈ ((range (N * k + 1)).image (fun c => Q ^ c)).erase (x i), (x i - u)) = _
  rw [hnum]
  simp_rw [hden, prod_mul_distrib]
  rw [mul_div_mul_left _ _ (prod_ne_zero_iff.mpr (fun i _ => hA i))]
  have htel :
      (∏ i : Fin (N + 1), P (((N - (i : ℕ)) + 1) * k)) =
        P ((N + 1) * k) * ∏ i : Fin (N + 1), P ((N - (i : ℕ)) * k) := by
    calc
      _ = ∏ i : Fin (N + 1), P (((i : ℕ) + 1) * k) := by simpa [Fin.revPerm_apply, Fin.val_rev] using
        (Equiv.prod_comp (Fin.revPerm (n := N + 1)) (fun i => P (((i : ℕ) + 1) * k)))
      _ = P ((N + 1) * k) * ∏ i : Fin (N + 1), P ((i : ℕ) * k) := qFactorial_blocks q k N
      _ = _ := by
        congr 1
        simpa [Fin.revPerm_apply, Fin.val_rev] using
          (Equiv.prod_comp (Fin.revPerm (n := N + 1)) (fun i => P ((i : ℕ) * k))).symm
  rw [div_eq_div_iff (prod_ne_zero_iff.mpr fun i _ => by rw [hP]; exact qFactorial_ne_zero q _)
    (pow_ne_zero _ (qFactorial_ne_zero q k))]
  rw [mul_comm (∏ i : Fin (N + 1), H i k), ← show (∏ _i : Fin (N + 1), P k) = P k ^ (N + 1) by simp, ← prod_mul_distrib]
  simpa only [hshift, hP] using htel


private lemma dyson_totalDegree (N k : ℕ) (Q : ℂ) :
    (dysonPolynomial N k Q).totalDegree ≤ ∑ _i : Fin (N + 1), N * k := by
  have hf (i j : Fin (N + 1)) (a : ℂ) : (X i - C a * X j).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    refine max_le (totalDegree_X i).le ((totalDegree_mul _ _).trans ?_)
    simp
  have hsum : (∑ i : Fin (N + 1), ∑ _j ∈ univ.filter (i < ·), 2 * k) =
      ∑ _i : Fin (N + 1), N * k := by
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
    have he (i : Fin (N + 1)) : univ.filter (i < ·) = Ioi i := by ext; simp
    simp_rw [he, Fin.card_Ioi, Nat.add_sub_cancel]
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i : ℕ => N - i)]
    simp only [card_univ, Fintype.card_fin]
    rw [show (∑ i ∈ range (N + 1), (N - i)) = ∑ i ∈ range (N + 1), i by
      simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun i => i) (N + 1),
      ← mul_assoc, sum_range_id_mul_two]
    simp [mul_assoc]
  unfold dysonPolynomial
  apply (totalDegree_finsetProd _ _).trans
  rw [← hsum]
  refine sum_le_sum fun i _ => (totalDegree_finsetProd _ _).trans
    (sum_le_sum fun j _ => (totalDegree_finsetProd _ _).trans ?_)
  calc
    _ ≤ ∑ _r ∈ range k, (1 + 1) := sum_le_sum fun r _ =>
      (totalDegree_mul _ _).trans (add_le_add (hf j i _) (hf i j _))
    _ = 2 * k := by simp [mul_comm]

private lemma dyson_coefficient (N k : ℕ) (hk : 0 < k) (q : QParameter) :
    (dysonPolynomial N k q.1).coeff (Finsupp.equivFunOnFinite.symm (fun _ => N * k)) =
      qPochhammer q q.1 ((N + 1) * k) / qPochhammer q q.1 k ^ (N + 1) := by
  classical
  let Q := (q.1 : ℂ)
  let U := (range (N * k + 1)).image (fun c => Q ^ c)
  let x : Fin (N + 1) → ℂ := fun i => Q ^ ((i : ℕ) * k)
  have hU : U.card = N * k + 1 := by
    dsimp only [U]
    rw [card_image_of_injective _ (pow_q_injective q), card_range]
  rw [coeff_eq_sum_eval_div_prod (dyson_totalDegree N k Q) (U := fun _ => U) (fun _ => hU)]
  have hx : x ∈ Fintype.piFinset (fun _ => U) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_image_of_mem _ (mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mul_le_mul_right k (show (i : ℕ) ≤ N by omega))))
  rw [sum_eq_single_of_mem x hx]
  · exact dyson_grid_quotient N k q
  · intro y hy hne
    suffices he : eval y (dysonPolynomial N k Q) = 0 by rw [he, zero_div]
    by_contra hvalue
    have hy' (i) : ∃ c, c ∈ range (N * k + 1) ∧ Q ^ c = y i :=
      mem_image.mp (Fintype.mem_piFinset.mp hy i)
    choose c hc hc' using hy'
    have hcy : (fun i => Q ^ c i) = y := funext hc'
    rw [← hcy] at hvalue
    have he := dyson_grid_point N k hk q c (fun i => Nat.le_of_lt_succ (mem_range.mp (hc i)))
      hvalue
    exact hne (by rw [he] at hcy; exact hcy.symm)


open MeasureTheory

local notation "Θ" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "torusHaar" => Measure.pi (fun _ => AddCircle.haarAddCircle (T := 2 * Real.pi))

private lemma fourier_eq_zpow (n : ℤ) (z : Θ) :
    fourier n z = fourier 1 z ^ n := by
  rw [fourier_apply, fourier_one, AddCircle.toCircle_zsmul, Circle.coe_zpow]

private lemma fourier_integral (n : ℤ) :
    Integrable (fourier n) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ∧
      (∫ z, fourier n z ∂AddCircle.haarAddCircle (T := 2 * Real.pi)) = if n = 0 then 1 else 0 := by
  refine ⟨(fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  split_ifs with h
  · subst n
    simp only [fourier_zero, integral_const, probReal_univ, one_smul]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index h Real.two_pi_pos)

private lemma dyson_monomial_integral (N d : ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) :
    let F := fun z : Fin (N + 1) → Θ =>
      eval (fun i => fourier 1 (z i)) P / ∏ i, fourier 1 (z i) ^ d
    Integrable F torusHaar ∧ (∫ z, F z ∂torusHaar) = P.coeff (Finsupp.equivFunOnFinite.symm (fun _ => d)) := by
  classical
  dsimp only
  let D : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
  let zfun (z : Fin (N + 1) → Θ) (i) := fourier 1 (z i)
  have hn (z) (i) : zfun z i ≠ 0 := Circle.coe_ne_zero _
  have hF (z : Fin (N + 1) → Θ) :
      eval (zfun z) P / (∏ i, zfun z i ^ d) =
        ∑ e ∈ P.support, P.coeff e * ∏ i, fourier (e i - (d : ℤ)) (z i) := by
    conv_lhs => rw [P.as_sum, map_sum, Finset.sum_div]
    apply sum_congr rfl
    intro e _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_div_assoc,
      ← prod_div_distrib]
    simp only [fourier_eq_zpow (e _ - (d : ℤ)), zpow_natCast_sub_natCast₀ (hn _ _), zfun]
  have hc (e : Fin (N + 1) →₀ ℕ) :
      Continuous (fun z : Fin (N + 1) → Θ => P.coeff e * ∏ i, fourier (e i - (d : ℤ)) (z i)) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (fourier _).continuous.comp (continuous_apply i))
  refine ⟨?_, ?_⟩
  · rw [show (fun z : Fin (N + 1) → Θ => eval (zfun z) P / ∏ i, zfun z i ^ d) =
        fun z => ∑ e ∈ P.support, P.coeff e * ∏ i, fourier (e i - (d : ℤ)) (z i) from funext hF]
    exact (continuous_finsetSum _ fun e _ => hc e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ z, eval (zfun z) P / ∏ i, zfun z i ^ d ∂torusHaar) = _
  simp_rw [hF]
  rw [integral_finsetSum _ (fun e _ =>
    (hc e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod, (fourier_integral _).2]
  have hterm (e : Fin (N + 1) →₀ ℕ) :
      P.coeff e * (∏ i, if (e i : ℤ) - d = 0 then (1 : ℂ) else 0) =
        if e = D then P.coeff D else 0 := by
    split_ifs with he
    · subst e
      simp [D]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (e : Fin (N + 1) → ℕ) ≠ D from
        fun h => he (Finsupp.ext (congrFun h)))
      have hi' : (e i : ℤ) - d ≠ 0 := by change e i ≠ d at hi; omega
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi'), mul_zero]
  simp_rw [hterm]
  rw [sum_ite_eq']
  split_ifs with he
  · rfl
  · exact (notMem_support_iff.mp he).symm

private lemma dyson_clear (N k : ℕ) (q : QParameter) (x : Fin (N + 1) → ℂ)
    (hx : ∀ i, x i ≠ 0) :
    eval x (dysonPolynomial N k q.1) / (∏ i, x i ^ (N * k)) =
      ∏ i, ∏ j ∈ univ.filter (i < ·),
        qPochhammer q (x i / x j) k * qPochhammer q ((q.1 : ℂ) * (x j / x i)) k := by
  classical
  let Q := (q.1 : ℂ)
  have hmon : (∏ i, ∏ j ∈ univ.filter (i < ·), (x i * x j) ^ k) = ∏ i, x i ^ (N * k) := by
    simp_rw [mul_pow, prod_mul_distrib]
    rw [show (∏ i, ∏ j ∈ univ.filter (i < ·), x j ^ k) =
        ∏ j, ∏ i ∈ univ.filter (· < j), x j ^ k by
      simp only [prod_filter]
      exact prod_comm, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hlo : univ.filter (· < i) = Iio i := by ext; simp
    have hhi : univ.filter (i < ·) = Ioi i := by ext; simp
    rw [hlo, hhi, prod_const, prod_const, ← pow_add, Fin.card_Iio, Fin.card_Ioi,
      Nat.add_sub_cancel, Nat.sub_add_cancel (show (i : ℕ) ≤ N by omega),
      ← pow_mul, Nat.mul_comm]
  rw [← hmon]
  simp only [dysonPolynomial, map_prod, map_sub, map_mul, eval_X, eval_C, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  rw [← show (∏ _r ∈ range k, x i * x j) = (x i * x j) ^ k by simp, ← prod_div_distrib]
  simp only [qPochhammer, ← prod_mul_distrib]
  apply prod_congr rfl
  intro r _
  field_simp [hx]
  ring

/-- The asymmetric finite product in the approved q-Dyson derivation of
Borodin–Corwin `9ex1d` integrates to the q-factorial quotient under product Haar measure. -/
theorem integral_torus_dyson_product (N k : ℕ) (hk : 0 < k) (q : QParameter) :
    let F := fun z : Fin (N + 1) → Θ =>
      ∏ i, ∏ j ∈ univ.filter (i < ·),
        qPochhammer q (fourier 1 (z i) / fourier 1 (z j)) k *
          qPochhammer q ((q.1 : ℂ) * (fourier 1 (z j) / fourier 1 (z i))) k
    Integrable F torusHaar ∧
      (∫ z, F z ∂torusHaar) = qPochhammer q q.1 ((N + 1) * k) / qPochhammer q q.1 k ^ (N + 1) := by
  dsimp only
  have hd (z : Fin (N + 1) → Θ) :=
    dyson_clear N k q (fun i => fourier 1 (z i)) (fun _ => Circle.coe_ne_zero _)
  simp_rw [← hd]
  obtain ⟨hI, hC⟩ := dyson_monomial_integral N (N * k) (dysonPolynomial N k q.1)
  exact ⟨hI, hC.trans (dyson_coefficient N k hk q)⟩

/-- Group the index gaps in the vacuum product of Borodin–Corwin `9ex1d` by row length. -/
theorem prod_torus_index_gaps (R : ℕ → ℂ) (N : ℕ) :
    (∏ i : Fin (N + 1), ∏ j ∈ univ.filter (i < ·), R ((j : ℕ) - (i : ℕ))) =
      ∏ r ∈ range N, ∏ s ∈ range (r + 1), R (s + 1) := by
  induction N with
  | zero => rw [Fin.prod_univ_one, show (univ.filter (0 < ·) : Finset (Fin 1)) = ∅ by decide,
      prod_empty, range_zero, prod_empty]
  | succ N ih =>
    rw [Fin.prod_univ_succ, prod_range_succ, ← ih]
    rw [show (univ.filter (0 < ·) : Finset (Fin (N + 2))) = Ioi 0 by
      ext; simp [pos_iff_ne_zero], Fin.prod_Ioi_zero]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    rw [Fin.prod_univ_eq_prod_range (fun i => R (i + 1))]
    simp only [prod_filter, Fin.prod_univ_succ, Fin.succ_lt_succ_iff,
      not_lt_of_ge (Fin.zero_le _), ite_false, one_mul, Fin.val_succ, Nat.add_sub_add_right]
    simp only [mul_comm]

/-- Cancel the consecutive ratios in each row of Borodin–Corwin `9ex1d`. -/
theorem prod_torus_factor_ratios (a b : ℕ → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (n : ℕ) :
    (∏ j ∈ range n, (a j * b (j + 1)) / (a (j + 1) * b j)) =
      a 0 * b n / (a n * b 0) := by
  induction n with
  | zero => simp [ha, hb]
  | succ n ih =>
    rw [prod_range_succ, ih]
    field_simp [ha, hb]

end

end PathLaws.Macdonald
