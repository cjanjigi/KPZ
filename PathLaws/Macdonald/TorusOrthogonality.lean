module

public import PathLaws.Macdonald.Branching
public import PathLaws.Macdonald.TorusAdjointness

@[expose] public section

open KPZErgodicity.GridTail MeasureTheory MvPolynomial
open scoped BigOperators Classical

noncomputable section
namespace PathLaws.Macdonald

-- Torus adjointness with the normalized eigenrelations from Borodin–Corwin `prop5`.
private theorem macdonald_torus_eigen_pair (N : ℕ) (q : QParameter) (t : TParameter)
    (kap lam : QPartition N) (r : Fin (N + 1)) :
    let P := macdonaldPPoly N q t kap
    let Q := macdonaldPPoly N q t lam
    let A := torusPairIntegrand N q t
      (fun z => eval z (macdonaldDifferenceEigenvalue N q t (r.val + 1) kap • P))
      (fun z => eval z Q)
    let B := torusPairIntegrand N q t (fun z => eval z P)
      (fun z => eval z (macdonaldDifferenceEigenvalue N q t (r.val + 1) lam • Q))
    IntegrableOn A (qPlancherelTorus N) ∧ IntegrableOn B (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, A θ) = ∫ θ in qPlancherelTorus N, B θ := by
  -- The tableau polynomials are symmetric joint eigenpolynomials.
  have hp := macdonaldPPoly_monic_eigen N q t kap
  have hq := macdonaldPPoly_monic_eigen N q t lam
  have sp := (isMacdonaldMonic_macdonaldPPoly_iff N q t kap).mp hp.1
  have sq := (isMacdonaldMonic_macdonaldPPoly_iff N q t lam).mp hq.1
  -- Move the normalized difference operator across the torus pairing.
  obtain ⟨F, G, hF, hG, hpair⟩ := macdonald_torus_difference_pair N q t
    (r.val + 1) r.isLt sp sq
  -- Cancel the common polynomial denominator to identify each quotient.
  have hF' := mul_left_cancel₀ (macdonaldDifferenceDenominator_ne_zero N) (hF.symm.trans (hp.2 r))
  have hG' := mul_left_cancel₀ (macdonaldDifferenceDenominator_ne_zero N) (hG.symm.trans (hq.2 r))
  simpa only [hF', hG'] using hpair

/-- Orthogonality of distinct Macdonald polynomials in Borodin–Corwin `torusSec`.
Torus adjointness and the joint eigenrelations from `prop5` give the vanishing
pairing. The operators and eigenvalues omit the common power of `t`, so their
joint eigenvalues separate partitions also at `t = 0`. -/
theorem macdonald_torus_pair_of_ne (N : ℕ) (q : QParameter) (t : TParameter)
    (kap lam : QPartition N) (hne : kap ≠ lam) :
    let F := torusPairIntegrand N q t
      (fun z => MvPolynomial.eval z (macdonaldPPoly N q t kap))
      (fun z => MvPolynomial.eval z (macdonaldPPoly N q t lam))
    IntegrableOn F (qPlancherelTorus N) ∧
      (∫ θ in qPlancherelTorus N, F θ) = 0 := by
  intro F
  let P := macdonaldPPoly N q t kap
  let Q := macdonaldPPoly N q t lam
  -- Polynomial evaluation is continuous and the angle box is compact.
  have hF : IntegrableOn F (qPlancherelTorus N) :=
    integrableOn_torusPairIntegrand N q t P.continuous_eval Q.continuous_eval
  refine ⟨hF, ?_⟩
  -- Joint eigenvalue separation supplies one operator with distinct eigenvalues.
  obtain ⟨r, hr⟩ : ∃ r : Fin (N + 1), macdonaldDifferenceEigenvalue N q t (r.val + 1) kap ≠
      macdonaldDifferenceEigenvalue N q t (r.val + 1) lam := by
    by_contra! he
    exact hne (macdonaldDifference_eigenvalues_injective N q t (funext he))
  let a := macdonaldDifferenceEigenvalue N q t (r.val + 1) kap
  let b := macdonaldDifferenceEigenvalue N q t (r.val + 1) lam
  -- The second eigenvalue is real, so conjugation leaves it fixed.
  have hb : star b = b := by
    dsimp only [b]
    rw [Complex.star_def]
    simp only [macdonaldDifferenceEigenvalue, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  -- Factor the eigenvalue out of each weighted integrand.
  let A := torusPairIntegrand N q t (fun z => eval z (a • P)) (fun z => eval z Q)
  let B := torusPairIntegrand N q t (fun z => eval z P) (fun z => eval z (b • Q))
  have hA : A = fun θ => a * F θ := by
    funext θ
    simp only [A, F, torusPairIntegrand, smul_eval, div_eq_mul_inv]
    ac_rfl
  have hB : B = fun θ => b * F θ := by
    funext θ
    simp only [B, F, torusPairIntegrand, smul_eval, star_mul, hb, div_eq_mul_inv]
    ac_rfl
  -- Adjointness gives equal scalar multiples of the pairing. Distinctness forces zero.
  have hpair : (∫ θ in qPlancherelTorus N, A θ) = ∫ θ in qPlancherelTorus N, B θ :=
    (macdonald_torus_eigen_pair N q t kap lam r).2.2
  rw [hA, hB, integral_const_mul, integral_const_mul] at hpair
  by_contra hz
  exact hr (mul_right_cancel₀ hz hpair)

end PathLaws.Macdonald
