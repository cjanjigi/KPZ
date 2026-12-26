module

public import PathLaws.Macdonald.Defs.Cauchy
public import PathLaws.Macdonald.Defs.Torus
import PathLaws.Macdonald.Givental
import PathLaws.Macdonald.Plancherel
import PathLaws.Macdonald.TorusNorms
import PathLaws.Polymer.OCY.QWhittakerDegreeExtraction

@[expose] public section

open MeasureTheory PathLaws.Macdonald PathLaws.Polymer.OCY
open scoped BigOperators

namespace KPZErgodicity.GridTail

noncomputable section

private theorem degree_pair_integrand (N : ℕ) (q : QParameter) (lam : QPartition N)
    (θ : Fin (N + 1) → ℝ) :
    let d := ∑ j, lam.1 j
    let z := fun j => Complex.exp (Complex.I * (θ j : ℂ))
    torusPairIntegrand N q zeroT (fun w => (∑ j, w j) ^ d) (qWhittakerP N q lam) θ =
      (∑ j, z j) ^ d * (star (qWhittakerP N q lam z) *
        (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j, qPochhammerInf q (z j / z k)) /
        ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))) := by
  simp only [torusPairIntegrand, macdonaldTorusWeight, torusPoint, zeroT, Complex.ofReal_zero,
    zero_mul, qPochhammerInf_zero, div_one, mul_div_assoc]
  rfl

/-- The Plancherel coefficient evaluated by torus projection, Borodin–Corwin `Qlemma`. -/
theorem integral_qPlancherel_eq_coefficient (N : ℕ) (q : QParameter)
    (γ : PositiveTime) (lam : QPartition N) :
    IntegrableOn (qPlancherelIntegrand N q γ lam) (qPlancherelTorus N) ∧
      (∏ j : Fin N, qPochhammerInf q
        ((q.1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1))) *
          (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) =
        qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam := by
  classical
  let d := ∑ j, lam.1 j
  let s := partitionsOfSize N d
  let a : ℂ := (γ.1 : ℂ) ^ d / (d.factorial : ℂ)
  let F := torusPairIntegrand N q zeroT (fun w => (∑ j, w j) ^ d) (qWhittakerP N q lam)
  let P (kap : QPartition N) :=
    torusPairIntegrand N q zeroT (qWhittakerP N q kap) (qWhittakerP N q lam)
  let C := qWhittakerPlancherelCoeff N q (γ.1 : ℂ)
  let D := ∏ j : Fin N, qPochhammerInf q
    ((q.1 : ℂ) ^ (lam.1 j.castSucc - lam.1 j.succ + 1))
  -- Select the degree of the target partition and identify its angle integrand.
  have hdegree := integral_qPlancherel_eq_degree N q γ lam
  refine ⟨hdegree.2.1, ?_⟩
  have hmono : (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) =
      a * (∫ θ in qPlancherelTorus N, F θ) := by
    simpa only [F, a, d, degree_pair_integrand] using hdegree.2.2
  -- Expand this Cauchy degree in the Givental polynomials, keeping the weight fixed.
  have hkernel (θ : Fin (N + 1) → ℝ) : a * F θ = ∑ kap ∈ s, C kap * P kap θ := by
    have hCauchy : a * (∑ j, torusPoint θ j) ^ d =
        ∑ kap ∈ s, C kap * qWhittakerP N q kap (torusPoint θ) := by
      simpa only [a, s, C, mul_pow, div_mul_eq_mul_div, mul_comm (C _)] using
        (qWhittaker_plancherel_cauchy_degree N d q (γ.1 : ℂ) (torusPoint θ)).symm
    simp only [F, P, torusPairIntegrand, mul_div_assoc, ← mul_assoc, ← Finset.sum_mul, hCauchy]
  -- The torus pairing theorem supplies integrability, so the finite sum can be integrated termwise.
  have hpair (kap : QPartition N) := qWhittaker_torus_pair N q kap lam
  have hsum : (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) =
      ∑ kap ∈ s, C kap * (∫ θ in qPlancherelTorus N, P kap θ) := by
    rw [hmono, ← integral_const_mul]
    simp_rw [hkernel]
    simpa only [integral_const_mul] using
      integral_finsetSum s (fun kap _ => (hpair kap).1.const_mul (C kap))
  -- Orthogonality leaves the target partition with its squared t = 0 norm.
  have hlam : lam ∈ s := mem_partitionsOfSize.mpr rfl
  have hproject : (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) =
      C lam * D⁻¹ := by
    rw [hsum]
    refine (Finset.sum_eq_single lam ?_ ?_).trans ?_
    · intro kap _ hne
      simp only [P, (hpair kap).2, ite_eq_right hne, mul_zero]
    · exact fun hn => (hn hlam).elim
    · simp only [P, (hpair lam).2, ite_true, D]
  -- The reciprocal norm cancels since every adjacent-gap argument has norm below one.
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply PathLaws.Macdonald.qPochhammerInf_ne_zero
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q.2.1]
    exact pow_lt_one₀ q.2.1.le q.2.2 (Nat.succ_ne_zero _)
  change D * (∫ θ in qPlancherelTorus N, qPlancherelIntegrand N q γ lam θ) = C lam
  rw [hproject, mul_left_comm, mul_inv_cancel₀ hD, mul_one]

-- Match the degree-extraction integrand to the one used by the torus pairing.
example (N : ℕ) (q : QParameter) (lam : QPartition N) (θ : Fin (N + 1) → ℝ) :
    let d := ∑ j, lam.1 j
    let z := fun j => Complex.exp (Complex.I * (θ j : ℂ))
    torusPairIntegrand N q zeroT (fun w => (∑ j, w j) ^ d) (qWhittakerP N q lam) θ =
      (∑ j, z j) ^ d * (star (qWhittakerP N q lam z) *
        (∏ j : Fin (N + 1), ∏ k ∈ Finset.univ.erase j, qPochhammerInf q (z j / z k)) /
        ((2 * (Real.pi : ℂ)) ^ (N + 1) * ((N + 1).factorial : ℂ))) :=
  degree_pair_integrand N q lam θ

end

end KPZErgodicity.GridTail
