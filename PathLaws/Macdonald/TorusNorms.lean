module

public import PathLaws.Macdonald.TorusRelativeNorms
public import PathLaws.Macdonald.TorusVacuumNorm

@[expose] public section

open KPZErgodicity.GridTail Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace PathLaws.Macdonald

/-- Nonvanishing of the squared torus norm product of Borodin–Corwin `9ex1d`. -/
theorem macdonaldTorusNormSq_ne_zero (N : ℕ) (q : QParameter) (t : TParameter)
    (lam : QPartition N) : macdonaldTorusNormSq N q t lam ≠ 0 := by
  -- Each q-Pochhammer argument has norm strictly below one.
  have h (d k : ℕ) (hk : 0 < d ∨ 0 < k) :
      ‖(q.1 : ℂ) ^ d * (t.1 : ℂ) ^ k‖ < 1 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg q.2.1.le, abs_of_nonneg t.2.1]
    rcases hk with hd | hk
    · exact (mul_le_of_le_one_right (pow_nonneg q.2.1.le d)
        (pow_le_one₀ t.2.1 t.2.2.le)).trans_lt (pow_lt_one₀ q.2.1.le q.2.2 hd.ne')
    · exact (mul_le_of_le_one_left (pow_nonneg t.2.1 k)
        (pow_le_one₀ q.2.1.le q.2.2.le)).trans_lt (pow_lt_one₀ t.2.1 t.2.2 hk.ne')
  unfold macdonaldTorusNormSq
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hk : 0 < j.val - i.val := Nat.sub_pos_of_lt (Finset.mem_filter.mp hj).2
  exact div_ne_zero
    (mul_ne_zero (qPochhammerInf_ne_zero q (h _ _ (Or.inr hk)))
      (qPochhammerInf_ne_zero q (h _ _ (Or.inr hk))))
    (mul_ne_zero (qPochhammerInf_ne_zero q (h _ _ (Or.inr (Nat.succ_pos _))))
      (qPochhammerInf_ne_zero q (h _ _ (Or.inl (Nat.succ_pos _)))))

/-- The absolute torus pairing of Macdonald polynomials in Borodin–Corwin
`torusSec` and `9ex1d`. -/
theorem macdonald_torus_pair (N : ℕ) (q : QParameter) (t : TParameter)
    (kap lam : QPartition N) :
    let F := torusPairIntegrand N q t
      (fun z => MvPolynomial.eval z (macdonaldPPoly N q t kap))
      (fun z => MvPolynomial.eval z (macdonaldPPoly N q t lam))
    IntegrableOn F (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, F θ) =
        if kap = lam then macdonaldTorusNormSq N q t lam else 0 := by
  by_cases he : kap = lam
  · subst kap
    have hr := macdonald_torus_norm_relative N q t lam
    have hv := macdonald_torus_vacuum_norm N q t
    refine ⟨hr.1, ?_⟩
    simp only [ite_true]
    dsimp only at hr hv
    rw [hv.2] at hr
    rw [mul_comm (macdonaldTorusNormSq N q t ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)] at hr
    exact mul_right_cancel₀ (macdonaldTorusNormSq_ne_zero N q t _) hr.2.2
  · simpa only [ite_eq_right he] using macdonald_torus_pair_of_ne N q t kap lam he

/-- At `t = 0`, the norm product in Borodin–Corwin `Qlemma` reduces to adjacent gaps. -/
private theorem norm_zeroT (N : ℕ) (q : QParameter) (lam : QPartition N) :
    macdonaldTorusNormSq N q zeroT lam =
      (∏ j : Fin N, qPochhammerInf q
        ((q.1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1)))⁻¹ := by
  classical
  unfold macdonaldTorusNormSq
  rw [Fin.prod_univ_castSucc]
  have hlast : ∀ j : Fin (N + 1), ¬ Fin.last N < j := by
    intro j hj
    have := j.isLt
    simp only [Fin.lt_def, Fin.val_last] at hj
    omega
  simp only [hlast, filter_false, prod_empty, mul_one]
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hs : i.castSucc < i.succ := by simp
  rw [Finset.prod_eq_single i.succ]
  · simp [zeroT, qPochhammerInf_zero, Fin.val_succ, Fin.val_castSucc]
  · intro j hj hne
    have hij : i.castSucc < j := (Finset.mem_filter.mp hj).2
    have hk : 0 < j.val - i.val - 1 := by
      have hne' : j.val ≠ i.val + 1 := by
        intro hh
        apply hne
        apply Fin.ext
        simpa using hh
      have hij' : i.val < j.val := hij
      omega
    have hk' : 0 < j.val - i.val := by omega
    simp [zeroT, zero_pow hk.ne', zero_pow hk'.ne', qPochhammerInf_zero]
  · intro h
    exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)).elim

/-- The `t = 0` torus pairing of the Givental polynomials of Borodin–Corwin `Qlemma`. -/
theorem qWhittaker_torus_pair (N : ℕ) (q : QParameter) (kap lam : QPartition N) :
    let F := torusPairIntegrand N q zeroT (qWhittakerP N q kap) (qWhittakerP N q lam)
    IntegrableOn F (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, F θ) =
        if kap = lam then
          (∏ j : Fin N, qPochhammerInf q
            ((q.1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1)))⁻¹
        else 0 := by
  -- Specialize the general pairing, then reduce its norm product.
  simpa only [eval_macdonaldPPoly_zero, norm_zeroT] using
    macdonald_torus_pair N q zeroT kap lam

end PathLaws.Macdonald
