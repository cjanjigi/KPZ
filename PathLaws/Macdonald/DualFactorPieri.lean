module

public import PathLaws.Macdonald.BranchingParts.Pieri
public import PathLaws.Macdonald.Restriction
import all PathLaws.Macdonald.BranchingParts.Reduction
import all PathLaws.Macdonald.BranchingAux

/-! Extracting one box from the vertical and horizontal Pieri identities. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

private def addBox {N : ℕ} (mu : QPartition N) (i : Fin (N + 1)) : Fin (N + 1) → ℕ :=
  verticalPieriParts mu.val {i}

private def addableRows {N : ℕ} (mu : QPartition N) : Finset (Fin (N + 1)) :=
  univ.filter (fun i => Antitone (addBox mu i))

private def addBoxPartition {N : ℕ} (mu : QPartition N) (i : Fin (N + 1))
    (hi : i ∈ addableRows mu) : QPartition N :=
  ⟨addBox mu i, (mem_filter.mp hi).2⟩

private lemma size_addBox {N : ℕ} (mu : QPartition N) (i : Fin (N + 1))
    (hi : i ∈ addableRows mu) : partitionSize (addBoxPartition mu i hi) = partitionSize mu + 1 := by
  simp [partitionSize, addBoxPartition, addBox, verticalPieriParts, sum_add_distrib]

private lemma addBox_injective {N : ℕ} (mu : QPartition N) :
    Function.Injective (fun (i : {i // i ∈ addableRows mu}) => addBoxPartition mu i.val i.property :
      {i // i ∈ addableRows mu} → QPartition N) := by
  intro i j h
  apply Subtype.ext
  by_contra hne
  have he := congrArg (fun L : QPartition N => L.val i.val) h
  simp [addBoxPartition, addBox, verticalPieriParts, hne] at he

private def evalLast {N : ℕ} (x : Fin (N + 1) → ℂ) :
    MvPolynomial (Fin (N + 2)) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (Fin.snoc (Polynomial.C ∘ x) Polynomial.X)

private lemma eval_evalLast {N : ℕ} (x : Fin (N + 1) → ℂ) (z : ℂ)
    (f : MvPolynomial (Fin (N + 2)) ℂ) :
    (evalLast x f).eval z = eval (Fin.snoc x z) f := by
  rw [← Polynomial.coe_evalRingHom, evalLast, map_eval₂Hom]
  apply eval₂Hom_congr
  · ext c
    simp
  · funext i
    induction i using Fin.lastCases <;> simp
  · rfl

private lemma one_box_vertical {N : ℕ} (q : QParameter) (t : TParameter)
    (ht : 0 < t.val) (mu : QPartition N) :
    psum (Fin (N + 1)) ℂ 1 * macdonaldPPoly N q t mu =
      ∑ i ∈ (addableRows mu).attach, verticalPieriWeight q t mu.val {i.val} •
        macdonaldPPoly N q t (addBoxPartition mu i.val i.property) := by
  -- Compare polynomial evaluations on the product of punctured coordinate lines.
  apply MvPolynomial.funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton 0).infinite_compl)
  intro x hx
  have hx₀ (i : Fin (N + 1)) : x i ≠ 0 := hx i (Set.mem_univ i)
  have h :
      (∏ i, (1 + Polynomial.X * Polynomial.C (x i))) *
          Polynomial.C (eval x (macdonaldPPoly N q t mu)) =
        ∑ S ∈ (univ : Finset (Fin (N + 1))).powerset, Polynomial.X ^ S.card *
          Polynomial.C (verticalPieriWeight q t mu.val S *
            verticalPieriValue q t (verticalPieriParts mu.val S) x) := by
    apply Polynomial.funext
    intro u
    simpa only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, verticalPieriValue, dite_eq_left mu.property, mul_assoc] using
      macdonald_tableau_pieri q t ht mu.val mu.property x hx₀ u
  -- Only singleton strips survive in degree one in the generating parameter.
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff 1) h
  have hprod (s : Finset (Fin (N + 1))) :
      (∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (x i))).coeff 1 = ∑ i ∈ s, x i := by
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, add_mul, one_mul, Polynomial.coeff_add, ih,
        mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hz : (∏ j ∈ s, (1 + Polynomial.X * Polynomial.C (x j))).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [Polynomial.eval_prod]
      rw [hz, mul_one, add_comm]
  simp only [Polynomial.coeff_mul_C, hprod, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul] at hc
  rw [map_mul, psum, map_sum]
  simp only [eval_X, pow_one, map_sum]
  rw [hc]
  rw [← sum_filter]
  simp_rw [eq_comm (a := 1)]
  calc
    (∑ S ∈ (univ : Finset (Fin (N + 1))).powerset.filter (fun S => S.card = 1),
        verticalPieriWeight q t mu.val S * verticalPieriValue q t (verticalPieriParts mu.val S) x)
      = ∑ S ∈ ((univ : Finset (Fin (N + 1))).powerset.filter (fun S => S.card = 1)).filter
          (fun S => Antitone (verticalPieriParts mu.val S)),
          verticalPieriWeight q t mu.val S * verticalPieriValue q t (verticalPieriParts mu.val S) x := by
        symm
        apply sum_filter_of_ne
        intro S _ hS
        by_contra hn
        simp [verticalPieriValue, hn] at hS
    _ = _ := by
      symm
      refine sum_nbij (fun i => {i.val}) ?_ ?_ ?_ ?_
      · intro i _
        simp only [mem_filter, mem_powerset, subset_univ, card_singleton, true_and]
        exact (mem_filter.mp i.property).2
      · intro i j _ _ h
        exact Subtype.ext (Finset.singleton_inj.mp h)
      · intro S hS
        obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_filter.mp (mem_filter.mp hS).1).2
        exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2⟩⟩, mem_attach _ _, rfl⟩
      · intro i _
        have hi : Antitone (verticalPieriParts mu.val {i.val}) := (mem_filter.mp i.property).2
        rw [verticalPieriValue, dite_eq_left hi, ← C_mul', map_mul, eval_C]
        rfl

private lemma coeff_one_branching {N d : ℕ} (q : QParameter) (t : TParameter)
    (lam : QPartition (N + 1)) (hlam : partitionSize lam = d + 1)
    (x : Fin (N + 1) → ℂ) :
    (evalLast x (macdonaldPPoly (N + 1) q t lam)).coeff 1 =
      ∑ mu ∈ ((partitionsOfSize N d).filter (fun mu => Interlaces mu.val lam.val)).attach,
        macdonaldPsi q t mu.val.val lam.val (mem_filter.mp mu.property).2 *
          eval x (macdonaldPPoly N q t mu.val) := by
  -- First use branching as a polynomial identity in the last variable.
  let rows (k : ℕ) := (partitionsOfSize N k).filter (fun mu => Interlaces mu.val lam.val)
  have h :
      evalLast x (macdonaldPPoly (N + 1) q t lam) =
        ∑ k ∈ range (partitionSize lam + 1), ∑ mu ∈ (rows k).attach,
          Polynomial.X ^ (partitionSize lam - partitionSize mu.val) *
            Polynomial.C (macdonaldPsi q t mu.val.val lam.val (mem_filter.mp mu.property).2 *
              eval x (macdonaldPPoly N q t mu.val)) := by
    apply Polynomial.funext
    intro z
    rw [eval_evalLast, eval_macdonaldPPoly_branching]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Fin.snoc_castSucc, Fin.snoc_last, rows]
    exact sum_congr rfl fun k _ => sum_congr rfl fun mu _ => by ac_rfl
  -- The coefficient of the first power retains exactly the lower rows of size d.
  rw [h]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  have hrow (k : ℕ) (mu : {mu // mu ∈ rows k}) :
      partitionSize mu.val = k := mem_partitionsOfSize.mp (mem_filter.mp mu.property).1
  simp_rw [hrow]
  rw [sum_eq_single d]
  · simp only [hlam, Nat.add_sub_cancel_left, ite_true, one_mul, rows]
  · intro k hk hkd
    have hne : 1 ≠ partitionSize lam - k := by rw [hlam]; omega
    simp only [hne, ite_false, zero_mul, sum_const_zero]
  · intro hk
    exact (hk (mem_range.mpr (by omega))).elim

private lemma pad_succ_val {N : ℕ} (lam : QPartition N) :
    (padPartition N (N + 1) lam).val = Fin.snoc lam.val 0 := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [padPartition]
  | cast i =>
    have hi : i.castSucc.val < N + 1 := i.isLt
    rw [padPartition, Fin.snoc_castSucc]
    exact dite_eq_left hi

private lemma size_pad_succ {N : ℕ} (lam : QPartition N) :
    partitionSize (padPartition N (N + 1) lam) = partitionSize lam := by
  rw [partitionSize, pad_succ_val, Fin.sum_univ_castSucc]
  simp [partitionSize]

private lemma interlaces_addBox {N : ℕ} (mu : QPartition N) (i : Fin (N + 1))
    (hi : i ∈ addableRows mu) :
    Interlaces mu.val (padPartition N (N + 1) (addBoxPartition mu i hi)).val := by
  rw [pad_succ_val]
  intro j
  constructor
  · simp [addBoxPartition, addBox, verticalPieriParts]
  · induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [he, Fin.snoc_castSucc]
      change verticalPieriParts mu.val {i} j.succ ≤ mu.val j.castSucc
      by_cases hj : j.castSucc = i
      · have hne : j.succ ≠ i := by
          rw [← hj]
          exact ne_of_gt (by simp [Fin.lt_def])
        simpa [verticalPieriParts, hne] using mu.property (show j.castSucc ≤ j.succ by
          simp [Fin.le_def])
      · have ha := (mem_filter.mp hi).2 (show j.castSucc ≤ j.succ by simp [Fin.le_def])
        simpa [addBox, verticalPieriParts, hj] using ha

private lemma verticalPieriWeight_continuous {N : ℕ} (q : QParameter)
    (mu : QPartition N) (S : Finset (Fin (N + 1))) :
    Continuous fun t => verticalPieriWeight q t mu.val S := by
  by_cases ha : Antitone (verticalPieriParts mu.val S)
  · simp only [verticalPieriWeight, ite_eq_left ha]
    apply continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    by_cases h : i < j ∧ i ∉ S ∧ j ∈ S
    · simp only [ite_eq_left h]
      have hb : j.val - i.val ≠ 0 := by
        have : i.val < j.val := h.1
        omega
      have hn (a : ℕ) (t : TParameter) :
          1 - (q.val : ℂ) ^ a * (t.val : ℂ) ^ (j.val - i.val) ≠ 0 := by
        apply sub_ne_zero.mpr
        intro he
        have hm : ‖(q.val : ℂ) ^ a * (t.val : ℂ) ^ (j.val - i.val)‖ < 1 := by
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg q.2.1.le, abs_of_nonneg t.2.1]
          exact (mul_le_of_le_one_left (pow_nonneg t.2.1 _) (pow_le_one₀ q.2.1.le q.2.2.le)).trans_lt
            (pow_lt_one₀ t.2.1 t.2.2 hb)
        simp only [← he, norm_one, lt_self_iff_false] at hm
      exact Continuous.div (by fun_prop) (by fun_prop) (fun t => mul_ne_zero (hn _ t) (hn _ t))
    · simp only [ite_eq_right h]
      exact continuous_const
  · simp only [verticalPieriWeight, ite_eq_right ha]
    exact continuous_const

private lemma one_box_vertical_all {N : ℕ} (q : QParameter) (t : TParameter)
    (mu : QPartition N) :
    psum (Fin (N + 1)) ℂ 1 * macdonaldPPoly N q t mu =
      ∑ i ∈ (addableRows mu).attach, verticalPieriWeight q t mu.val {i.val} •
        macdonaldPPoly N q t (addBoxPartition mu i.val i.property) := by
  -- Extend the one-box rule to t = 0 by continuity of both evaluations.
  apply MvPolynomial.funext
  intro x
  simp only [map_mul, map_sum, ← C_mul', eval_C]
  have hd := (dense_firstSymbol q mu).sdiff_finite (Set.finite_singleton zeroT)
  have hL : Continuous (fun v => eval x (psum (Fin (N + 1)) ℂ 1) *
      eval x (macdonaldPPoly N q v mu)) := continuous_const.mul (continuous_tableau_eval q mu x)
  have hR : Continuous (fun v => ∑ i ∈ (addableRows mu).attach,
      verticalPieriWeight q v mu.val {i.val} *
        eval x (macdonaldPPoly N q v (addBoxPartition mu i.val i.property))) :=
    continuous_finsetSum _ fun i _ =>
      (verticalPieriWeight_continuous q mu _).mul (continuous_tableau_eval q _ x)
  refine Set.EqOn.closure ?_ hL hR (hd t)
  · intro v hv
    have hp : 0 < v.val := lt_of_le_of_ne v.property.1
      (fun he => hv.2 (Subtype.ext he.symm : v = zeroT))
    simpa only [map_mul, map_sum, ← C_mul', eval_C] using
      congrArg (eval x) (one_box_vertical q v hp mu)

end

end PathLaws.Macdonald
