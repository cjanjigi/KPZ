module

public import PathLaws.Macdonald.TorusOrthogonality
import all PathLaws.Macdonald.BranchingParts.Pieri
import all PathLaws.Macdonald.BranchingParts.RowSums
import all PathLaws.Macdonald.BranchingParts.ColumnUpdate
import all PathLaws.Macdonald.BranchingAux
import all PathLaws.Macdonald.TorusPreliminaries

/-! The Pieri-adjoint recurrence for Borodin–Corwin `9ex1d`, whose source
cites Macdonald VI §9, Exercise 1(d). The citation gives the product formula,
not this recurrence proof. Following the author-approved replacement derivation
of 2026-12-18, we obtain it from `piereEqn`, torus adjointness, and the Laurent
shift `macLaurent`. The recurrence is then extended to `t = 0` by continuity. -/

@[expose] public section

namespace PathLaws.Macdonald

open KPZErgodicity.GridTail Finset MeasureTheory MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {N : ℕ}

private def gapTerm (q : QParameter) (t : TParameter) (d k : ℕ) : ℂ :=
  (q.1 : ℂ) ^ d * (t.1 : ℂ) ^ k

private lemma norm_gapTerm_lt_one (q : QParameter) (t : TParameter) (d k : ℕ)
    (h : 0 < d ∨ 0 < k) : ‖gapTerm q t d k‖ < 1 := by
  simp only [gapTerm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg q.2.1.le, abs_of_nonneg t.2.1]
  rcases h with h | h
  · exact (mul_le_of_le_one_right (pow_nonneg q.2.1.le d)
      (pow_le_one₀ t.2.1 t.2.2.le)).trans_lt (pow_lt_one₀ q.2.1.le q.2.2 h.ne')
  · exact (mul_le_of_le_one_left (pow_nonneg t.2.1 k)
      (pow_le_one₀ q.2.1.le q.2.2.le)).trans_lt (pow_lt_one₀ t.2.1 t.2.2 h.ne')

private lemma one_sub_gapTerm_ne (q : QParameter) (t : TParameter) (d k : ℕ)
    (h : 0 < d ∨ 0 < k) : 1 - gapTerm q t d k ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have hn := norm_gapTerm_lt_one q t d k h
  rw [← e, norm_one] at hn
  exact (lt_irrefl 1) hn

private lemma continuous_vertical (q : QParameter) (mu : Fin (N + 1) → ℕ)
    (S : Finset (Fin (N + 1))) : Continuous fun t => vertical q t mu S := by
  classical
  by_cases hs : Antitone (incrementParts mu S)
  · simp only [vertical, ite_eq_left hs]
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    by_cases h : i < j ∧ i ∉ S ∧ j ∈ S
    · simp only [ite_eq_left h]
      exact Continuous.div (by fun_prop) (by fun_prop) fun t =>
        mul_ne_zero (one_sub_gapTerm_ne q t _ _
          (Or.inr (Nat.sub_pos_of_lt h.1)))
          (one_sub_gapTerm_ne q t _ _ (Or.inr (Nat.sub_pos_of_lt h.1)))
    · simp only [ite_eq_right h]
      exact continuous_const
  · simp only [vertical, ite_eq_right hs]
    exact continuous_const

private lemma continuous_tableauValue (q : QParameter) (mu : Fin (N + 1) → ℕ)
    (x : Fin (N + 1) → ℂ) : Continuous fun t => tableauValue q t mu x := by
  by_cases h : Antitone mu
  · simpa only [tableauValue, dite_eq_left h] using continuous_tableau_eval q ⟨mu, h⟩ x
  · simpa only [tableauValue, dite_eq_right h] using (continuous_const : Continuous fun _ : TParameter => (0 : ℂ))

-- The printed strip product has nonvanishing denominators even at t = 0.
-- At fixed nonzero coordinates, extend the existing Pieri identity to t = 0.
private lemma tableau_pieri_all (q : QParameter) (t : TParameter)
    (mu : QPartition N) (x : Fin (N + 1) → ℂ) (hx : ∀ i, x i ≠ 0) (u : ℂ) :
    elementary u x * tableauValue q t mu.val x =
      ∑ S ∈ univ.powerset, u ^ S.card * vertical q t mu.val S *
        tableauValue q t (incrementParts mu.val S) x := by
  let A : Set TParameter := {t | 0 < t.1}
  have hA : Dense A := by
    intro v
    have himage : Subtype.val '' A = Set.Ioo (0 : ℝ) 1 := by
      ext a
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨hs, s.2.2⟩
      · intro ha
        exact ⟨⟨a, ha.1.le, ha.2⟩, ha.1, rfl⟩
    rw [closure_subtype, himage, closure_Ioo zero_ne_one]
    exact ⟨v.2.1, v.2.2.le⟩
  have hL : Continuous fun t => elementary u x * tableauValue q t mu.val x :=
    continuous_const.mul (continuous_tableauValue q mu.val x)
  have hR : Continuous fun t => ∑ S ∈ (univ : Finset (Fin (N + 1))).powerset,
      u ^ S.card * vertical q t mu.val S * tableauValue q t (incrementParts mu.val S) x :=
    continuous_finsetSum _ fun S _ =>
      (continuous_const.mul (continuous_vertical q mu.val S)).mul
        (continuous_tableauValue q (incrementParts mu.val S) x)
  exact congrFun (Continuous.ext_on hA hL hR fun v hv =>
    tableau_pieri q v hv mu.val mu.property x hx u) t

private def stripAdd (mu : QPartition N) (S : Finset (Fin (N + 1)))
    (h : Antitone (incrementParts mu.val S)) : QPartition N :=
  ⟨incrementParts mu.val S, h⟩

private lemma tableauValue_eq_eval (q : QParameter) (t : TParameter)
    (mu : QPartition N) :
    tableauValue q t mu.val = fun x => eval x (macdonaldPPoly N q t mu) := by
  funext x
  exact dite_eq_left mu.property

private lemma incrementParts_injective (mu : Fin (N + 1) → ℕ) :
    Function.Injective (incrementParts mu) := by
  intro S T h
  ext i
  have he := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [incrementParts]

private def fullShift (mu : QPartition N) : QPartition N :=
  ⟨fun i => mu.val i + 1, fun _ _ hij => Nat.add_le_add_right (mu.property hij) 1⟩

private lemma incrementParts_univ (mu : QPartition N) :
    incrementParts mu.val univ = (fullShift mu).val := by
  funext i
  simp [incrementParts, fullShift]

-- The top coefficient of the Pieri generating polynomial is the full strip.
-- Its coefficient is one, giving the Laurent shift in Borodin–Corwin macLaurent.
private lemma eval_fullShift (q : QParameter) (t : TParameter) (mu : QPartition N)
    (x : Fin (N + 1) → ℂ) (hx : ∀ i, x i ≠ 0) :
    eval x (macdonaldPPoly N q t (fullShift mu)) =
      (∏ i, x i) * eval x (macdonaldPPoly N q t mu) := by
  let D := tableauValue q t mu.val x
  let A (S : Finset (Fin (N + 1))) := ∏ i ∈ S, x i
  let B (S : Finset (Fin (N + 1))) :=
    vertical q t mu.val S * tableauValue q t (incrementParts mu.val S) x
  let L : Polynomial ℂ := ∑ S ∈ (univ : Finset (Fin (N + 1))).powerset,
    Polynomial.C (A S * D) * Polynomial.X ^ S.card
  let R : Polynomial ℂ := ∑ S ∈ (univ : Finset (Fin (N + 1))).powerset,
    Polynomial.C (B S) * Polynomial.X ^ S.card
  have he : L = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    suffices ∀ u, Polynomial.eval u L = Polynomial.eval u R by simpa only [this, Set.ofPred_true] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
    intro u
    have hp := tableau_pieri_all q t mu x hx u
    simp only [elementary] at hp
    simp_rw [fun i : Fin (N + 1) => add_comm (1 : ℂ) (u * x i)] at hp
    rw [Finset.prod_add (fun i => u * x i) (fun _ => 1)] at hp
    simp only [prod_const_one, mul_one, prod_mul_distrib, prod_const, sum_mul] at hp
    simpa only [L, R, A, B, D, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_left_comm,
      mul_comm, mul_assoc] using hp
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff (N + 1)) he
  simp only [L, R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  have pick (c : Finset (Fin (N + 1)) → ℂ) :
      (∑ S ∈ univ.powerset, if N + 1 = S.card then c S else 0) = c univ := by
    rw [sum_eq_single univ]
    · simp
    · intro S _ hS
      exact ite_eq_right (fun h => hS ((card_eq_iff_eq_univ S).mp (by simpa using h.symm)))
    · simp
  rw [pick, pick] at hc
  dsimp only [B, vertical] at hc
  rw [incrementParts_univ, ite_eq_left (fullShift mu).property] at hc
  simp only [mem_univ, not_true_eq_false, false_and, and_false, ite_false, prod_const_one,
    one_mul, tableauValue, dite_eq_left (fullShift mu).property, dite_eq_left mu.property,
    A, D] at hc
  exact hc.symm

private lemma continuous_tableauValue_point (q : QParameter) (t : TParameter)
    (mu : Fin (N + 1) → ℕ) : Continuous (tableauValue q t mu) := by
  change Continuous (fun x => tableauValue q t mu x)
  by_cases h : Antitone mu
  · simpa only [tableauValue, dite_eq_left h] using
      (macdonaldPPoly N q t ⟨mu, h⟩).continuous_eval
  · simpa only [tableauValue, dite_eq_right h] using
      (continuous_const : Continuous fun _ : (Fin (N + 1) → ℂ) => (0 : ℂ))

private lemma continuous_elementary (u : ℂ) :
    Continuous (elementary (n := N + 1) u) := by
  unfold elementary
  exact continuous_finsetProd _ fun i _ => continuous_const.add (continuous_const.mul (continuous_apply i))

-- Project the expansion at u = 1. Injectivity of the increments and
-- orthogonality isolate an individual strip regardless of its cardinality.
private lemma torus_pieri_projection (q : QParameter) (t : TParameter)
    (mu : QPartition N) (S : Finset (Fin (N + 1)))
    (hs : Antitone (incrementParts mu.val S)) :
    let P := tableauValue q t mu.val
    let Q := tableauValue q t (incrementParts mu.val S)
    let F := torusPairIntegrand N q t (fun z => elementary 1 z * P z) Q
    let G := torusPairIntegrand N q t Q Q
    IntegrableOn F (qPlancherelTorus N) ∧ IntegrableOn G (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, F θ) =
        vertical q t mu.val S * (∫ θ in qPlancherelTorus N, G θ) := by
  intro P Q F G
  have hP : Continuous P := continuous_tableauValue_point q t _
  have hQ : Continuous Q := continuous_tableauValue_point q t _
  refine ⟨integrableOn_torusPairIntegrand N q t ((continuous_elementary 1).mul hP) hQ,
    integrableOn_torusPairIntegrand N q t hQ hQ, ?_⟩
  let I (T : Finset (Fin (N + 1))) := torusPairIntegrand N q t
    (tableauValue q t (incrementParts mu.val T)) Q
  have hI (T) : IntegrableOn (I T) (qPlancherelTorus N) :=
    integrableOn_torusPairIntegrand N q t (continuous_tableauValue_point q t _) hQ
  have hf (θ : Fin (N + 1) → ℝ) :
      F θ = ∑ T ∈ univ.powerset, vertical q t mu.val T * I T θ := by
    dsimp only [F, I, torusPairIntegrand]
    rw [show elementary 1 (torusPoint θ) * P (torusPoint θ) = _ from
      tableau_pieri_all q t mu (torusPoint θ) (fun _ => Complex.exp_ne_zero _) 1]
    simp only [one_pow, one_mul, sum_mul, sum_div, mul_assoc, mul_div_assoc]
  simp_rw [hf]
  rw [integral_finsetSum _ (fun T _ => (hI T).const_mul _)]
  simp_rw [integral_const_mul]
  refine sum_eq_single S ?_ ?_
  · intro T _ hTS
    by_cases ht : Antitone (incrementParts mu.val T)
    · have hne : stripAdd mu T ht ≠ stripAdd mu S hs := fun he =>
        hTS (incrementParts_injective mu.val (congrArg Subtype.val he))
      have hz := (macdonald_torus_pair_of_ne N q t _ _ hne).2
      have hz' : (∫ θ in qPlancherelTorus N, I T θ) = 0 := by
        dsimp only [I, Q]
        rw [show tableauValue q t (incrementParts mu.val T) = _ from
          tableauValue_eq_eval q t (stripAdd mu T ht),
          show tableauValue q t (incrementParts mu.val S) = _ from
            tableauValue_eq_eval q t (stripAdd mu S hs)]
        exact hz
      rw [hz', mul_zero]
    · simp [vertical, ht]
  · simp

-- The two orientations of each pair of coordinates give conjugate factors.
private lemma star_torusWeight (q : QParameter) (t : TParameter)
    (θ : Fin (N + 1) → ℝ) : star (macdonaldTorusWeight N q t θ) =
      macdonaldTorusWeight N q t θ := by
  let W (j k : Fin (N + 1)) :=
    qPochhammerInf q (torusPoint θ j / torusPoint θ k) /
      qPochhammerInf q ((t.1 : ℂ) * (torusPoint θ j / torusPoint θ k))
  have hw (j k) : W k j = star (W j k) := by
    dsimp only [W]
    simp only [star_div₀, star_qPochhammerInf, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have h := OpenMathHelpers.star_torusPoint_div_helper θ j k
    rw [Complex.star_def, map_div₀] at h
    rw [h]
  change star (∏ j, ∏ k ∈ univ.erase j, W j k) = (∏ j, ∏ k ∈ univ.erase j, W j k)
  rw [OpenMathHelpers.ordered_product_norm_sq_helper _ W hw]
  simp

private lemma torus_integral_swap (q : QParameter) (t : TParameter)
    {f g : (Fin (N + 1) → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    let F := torusPairIntegrand N q t f g
    let G := torusPairIntegrand N q t g f
    IntegrableOn F (qPlancherelTorus N) ∧ IntegrableOn G (qPlancherelTorus N) ∧
      star (∫ θ in qPlancherelTorus N, F θ) = ∫ θ in qPlancherelTorus N, G θ := by
  intro F G
  refine ⟨integrableOn_torusPairIntegrand N q t hf hg,
    integrableOn_torusPairIntegrand N q t hg hf, ?_⟩
  change (starRingEnd ℂ) (∫ θ in qPlancherelTorus N, F θ) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with θ
  change star (torusPairIntegrand N q t f g θ) = torusPairIntegrand N q t g f θ
  have hpi : star (Real.pi : ℂ) = (Real.pi : ℂ) := Complex.conj_ofReal _
  simp only [torusPairIntegrand, star_div₀, star_mul', star_star, star_torusWeight,
    star_pow, star_natCast, star_ofNat, hpi]
  ac_rfl

private lemma star_vertical (q : QParameter) (t : TParameter) (mu : Fin (N + 1) → ℕ)
    (S : Finset (Fin (N + 1))) : star (vertical q t mu S) = vertical q t mu S := by
  dsimp only [vertical]
  split
  · rw [Complex.star_def, map_prod]
    apply prod_congr rfl
    intro i _
    rw [map_prod]
    apply prod_congr rfl
    intro j _
    split <;> simp
  · exact star_zero ℂ

-- On the torus the adjoint of the generating polynomial at u = 1 is
-- the same polynomial divided by the product of all coordinates.
private lemma star_elementary_mul_prod (θ : Fin (N + 1) → ℝ) :
    star (elementary 1 (torusPoint θ)) * (∏ i, torusPoint θ i) =
      elementary 1 (torusPoint θ) := by
  unfold elementary
  change (starRingEnd ℂ) _ * _ = _
  rw [map_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have h := OpenMathHelpers.norm_torusPoint_helper θ i
  have hs : star (torusPoint θ i) = (torusPoint θ i)⁻¹ := (Complex.inv_eq_conj h).symm
  simp only [one_mul, map_add, map_one]
  change (1 + star (torusPoint θ i)) * _ = _
  have hne : torusPoint θ i ≠ 0 := Complex.exp_ne_zero _
  rw [hs, add_mul, one_mul, inv_mul_cancel₀ hne, add_comm]

private lemma incrementParts_compl (mu : QPartition N) (S : Finset (Fin (N + 1))) :
    incrementParts (incrementParts mu.val S) Sᶜ = (fullShift mu).val := by
  funext i
  by_cases hi : i ∈ S <;> simp [incrementParts, fullShift, hi]

-- Apply the two Pieri projections to complementary strips and equate them
-- by moving the generating polynomial across the torus pairing.
private lemma torus_norm_pieri_step (q : QParameter) (t : TParameter)
    (mu : QPartition N) (S : Finset (Fin (N + 1)))
    (hs : Antitone (incrementParts mu.val S)) :
    let lam := stripAdd mu S hs
    let P := fun x => eval x (macdonaldPPoly N q t mu)
    let Q := fun x => eval x (macdonaldPPoly N q t lam)
    let F := torusPairIntegrand N q t Q Q
    let G := torusPairIntegrand N q t P P
    IntegrableOn F (qPlancherelTorus N) ∧ IntegrableOn G (qPlancherelTorus N) ∧
      vertical q t mu.val S * (∫ θ in qPlancherelTorus N, F θ) =
        vertical q t lam.val Sᶜ * (∫ θ in qPlancherelTorus N, G θ) := by
  intro lam P Q F G
  let U := fun x => eval x (macdonaldPPoly N q t (fullShift mu))
  let EP := fun x => elementary 1 x * P x
  let EQ := fun x => elementary 1 x * Q x
  have hP : Continuous P := (macdonaldPPoly N q t mu).continuous_eval
  have hQ : Continuous Q := (macdonaldPPoly N q t lam).continuous_eval
  have hU : Continuous U := (macdonaldPPoly N q t (fullShift mu)).continuous_eval
  have hEQ : Continuous EQ := (continuous_elementary 1).mul hQ
  have hcomp : Antitone (incrementParts lam.val Sᶜ) := by
    change Antitone (incrementParts (incrementParts mu.val S) Sᶜ)
    rw [incrementParts_compl]
    exact (fullShift mu).property
  have hfirst := (torus_pieri_projection q t mu S hs).2.2
  have hsecond := (torus_pieri_projection q t lam Sᶜ hcomp).2.2
  -- The unmarked rows of the first strip become the marked rows of the
  -- second, so that the second output is the uniform shift of the input.
  have hQ' : tableauValue q t (incrementParts mu.val S) = Q := tableauValue_eq_eval q t lam
  have hU' : tableauValue q t (incrementParts lam.val Sᶜ) = U := by
    change tableauValue q t (incrementParts (incrementParts mu.val S) Sᶜ) = U
    rw [incrementParts_compl]
    exact tableauValue_eq_eval q t (fullShift mu)
  rw [tableauValue_eq_eval q t mu, hQ'] at hfirst
  rw [tableauValue_eq_eval q t lam, hU'] at hsecond
  -- The determinant has modulus one. The shifted diagonal pairing is the original one.
  have hunit (θ : Fin (N + 1) → ℝ) :
      U (torusPoint θ) = (∏ i, torusPoint θ i) * P (torusPoint θ) :=
    eval_fullShift q t mu _ (fun _ => Complex.exp_ne_zero _)
  have hdiag : torusPairIntegrand N q t U U = G := by
    funext θ
    let d := ∏ i, torusPoint θ i
    have hd : ‖d‖ = 1 := by simp [d, norm_prod, OpenMathHelpers.norm_torusPoint_helper]
    have hd' : d * star d = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
      norm_num
    dsimp only [G, torusPairIntegrand]
    rw [hunit, star_mul']
    change d * P (torusPoint θ) * (star d * star (P (torusPoint θ)) * _) / _ = _
    rw [show d * P (torusPoint θ) * (star d * star (P (torusPoint θ)) * _) =
      d * star d * (P (torusPoint θ) * (star (P (torusPoint θ)) *
        macdonaldTorusWeight N q t θ)) by ring, hd', one_mul]
  have hadj : torusPairIntegrand N q t EP Q = torusPairIntegrand N q t U EQ := by
    funext θ
    dsimp only [EP, EQ, torusPairIntegrand]
    rw [hunit, star_mul]
    have hk := star_elementary_mul_prod θ
    linear_combination -(P (torusPoint θ) * star (Q (torusPoint θ)) *
      macdonaldTorusWeight N q t θ /
      ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))) * hk
  have hsecond' := congrArg star hsecond
  change star (∫ θ in qPlancherelTorus N, torusPairIntegrand N q t EQ U θ) =
    star (vertical q t lam.val Sᶜ *
      (∫ θ in qPlancherelTorus N, torusPairIntegrand N q t U U θ)) at hsecond'
  rw [(torus_integral_swap q t hEQ hU).2.2, star_mul', star_vertical, hdiag,
    show star (∫ θ in qPlancherelTorus N, G θ) = ∫ θ in qPlancherelTorus N, G θ from
      (torus_integral_swap q t hP hP).2.2] at hsecond'
  change (∫ θ in qPlancherelTorus N, torusPairIntegrand N q t EP Q θ) =
    vertical q t mu.val S * (∫ θ in qPlancherelTorus N, F θ) at hfirst
  rw [hadj, hsecond'] at hfirst
  exact ⟨integrableOn_torusPairIntegrand N q t hQ hQ,
    integrableOn_torusPairIntegrand N q t hP hP, hfirst.symm⟩

end

end PathLaws.Macdonald
