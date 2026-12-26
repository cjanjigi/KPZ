module

public import PathLaws.Macdonald.Defs
import PathLaws.Macdonald.Givental
import PathLaws.Macdonald.Plancherel
import PathLaws.Polymer.OCY.QWhittakerTorusProjection

/-! The zero-drift Plancherel top-row law of Borodin–Corwin. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace KPZErgodicity.GridTail
open PathLaws.Polymer.OCY PathLaws.Macdonald

/-- The torus projection of Borodin–Corwin `Qlemma` writes the mass in `ascmeasure`
as the all-ones tableau value times the Plancherel coefficient and exponential normalization. -/
theorem qWhittakerMass_eq_coefficient (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (lam : QPartition N) :
    qWhittakerMass N q γ lam =
      (qWhittakerP N q lam (fun _ => 1) *
        qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam *
        (Real.exp (-γ.1 * (N + 1)) : ℂ)).re := by
  -- The inverse squared norm cancels the norm of the projected polynomial.
  unfold qWhittakerMass
  rw [mul_assoc (qWhittakerP N q lam (fun _ => 1))]
  rw [(integral_qPlancherel_eq_coefficient N q γ lam).2]

/-- Total mass of the counting-measure realization of the top-row law
in Borodin–Corwin `ascmeasure` and `theorem26`. -/
theorem qWhittakerLaw_apply_univ (N : ℕ) (q : QParameter) (γ : PositiveTime) :
    qWhittakerLaw N q γ Set.univ =
      ∑' lam : QPartition N, ENNReal.ofReal (qWhittakerMass N q γ lam) := by
  classical
  simp [qWhittakerLaw, lintegral_count]

private theorem qWhittakerP_one_nonneg (N : ℕ) (q : QParameter) (lam : QPartition N) :
    ∃ p : ℝ, 0 ≤ p ∧ qWhittakerP N q lam (fun _ => 1) = (p : ℂ) := by
  classical
  let P := macdonaldPPoly N q zeroT lam
  -- At the all-ones alphabet each monomial contributes its coefficient from `135`.
  rw [← eval_macdonaldPPoly_zero, MvPolynomial.eval_eq]
  change ∃ p : ℝ, 0 ≤ p ∧
    (∑ a ∈ P.support, P.coeff a * ∏ i ∈ a.support, (1 : ℂ) ^ a i) = (p : ℂ)
  choose c hc hcoeff using macdonaldPPoly_coeff_nonneg N q zeroT lam
  refine ⟨∑ a ∈ P.support, c a, Finset.sum_nonneg (fun a _ => hc a), ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ => hcoeff a

private theorem qWhittakerMass_nonneg (N : ℕ) (q : QParameter) (γ : PositiveTime)
    (lam : QPartition N) : 0 ≤ qWhittakerMass N q γ lam := by
  -- The tableau value and the Plancherel specialization are nonnegative reals.
  obtain ⟨p, hp, hP⟩ := qWhittakerP_one_nonneg N q lam
  obtain ⟨c, hc, hQ⟩ := qWhittaker_plancherel_coeff_nonneg N q ⟨γ.1, γ.2.le⟩ lam
  change qWhittakerPlancherelCoeff N q (γ.1 : ℂ) lam = (c : ℂ) at hQ
  rw [qWhittakerMass_eq_coefficient, hP, hQ]
  simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using
    mul_nonneg (mul_nonneg hp hc) (Real.exp_pos (-γ.1 * (N + 1))).le

private theorem sum_qWhittakerMass_degree (N d : ℕ) (q : QParameter) (γ : PositiveTime) :
    (∑ lam ∈ partitionsOfSize N d, qWhittakerMass N q γ lam) =
      (γ.1 * (N + 1)) ^ d / (d.factorial : ℝ) * Real.exp (-γ.1 * (N + 1)) := by
  classical
  -- Cauchy at the all-ones alphabet gives the degree coefficient in the partition function.
  have hCauchy := qWhittaker_plancherel_cauchy_degree N d q (γ.1 : ℂ)
    (fun _ => 1)
  have hAlphabet : (∑ _ : Fin (N + 1), (1 : ℂ)) = (((N : ℝ) + 1 : ℝ) : ℂ) := by
    simp
  rw [hAlphabet, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div] at hCauchy
  -- Multiply by the common normalization and take real parts of the finite sum.
  have hMass := congrArg (fun z : ℂ => (z * (Real.exp (-γ.1 * (N + 1)) : ℂ)).re) hCauchy
  simpa only [Finset.sum_mul, Complex.re_sum, ← qWhittakerMass_eq_coefficient,
    ← Complex.ofReal_mul, Complex.ofReal_re] using hMass

/-- Nonnegativity and normalization of the zero-drift Plancherel law
of Borodin–Corwin `ascmeasure` and `theorem26`, at the paused limit's premise. -/
theorem q_whittaker_plancherel_probability (N : ℕ) (q : QParameter) (γ : PositiveTime) :
    (∀ lam, 0 ≤ qWhittakerMass N q γ lam) ∧ IsProbabilityMeasure (qWhittakerLaw N q γ) := by
  classical
  have hNonneg : ∀ lam, 0 ≤ qWhittakerMass N q γ lam := qWhittakerMass_nonneg N q γ
  refine ⟨hNonneg, ⟨?_⟩⟩
  rw [qWhittakerLaw_apply_univ, ← ENNReal.tsum_fiberwise _ (partitionSize (N := N))]
  -- Each degree fibre is finite. Its mass is the normalized Cauchy coefficient.
  have hDegree (d : ℕ) :
      (∑' lam : partitionSize (N := N) ⁻¹' {d}, ENNReal.ofReal (qWhittakerMass N q γ lam)) =
        ENNReal.ofReal ((γ.1 * (N + 1)) ^ d / (d.factorial : ℝ) *
          Real.exp (-γ.1 * (N + 1))) := by
    have hFibre : partitionSize (N := N) ⁻¹' {d} = (partitionsOfSize N d : Set (QPartition N)) := by
      ext lam
      exact mem_partitionsOfSize.symm
    rw [hFibre]
    change (∑' lam : ↥(partitionsOfSize N d), ENNReal.ofReal (qWhittakerMass N q γ lam)) = _
    rw [Finset.tsum_subtype (partitionsOfSize N d)
      (fun lam => ENNReal.ofReal (qWhittakerMass N q γ lam)),
      ← ENNReal.ofReal_sum_of_nonneg (fun lam _ => hNonneg lam),
      sum_qWhittakerMass_degree]
  simp only [hDegree]
  -- Summing the exponential coefficients cancels the partition function.
  let x : ℝ := γ.1 * (N + 1)
  have hx : 0 ≤ x := mul_nonneg γ.2.le (by positivity)
  have hExp := (NormedSpace.expSeries_div_hasSum_exp x).mul_right (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hExp
  simp only [neg_mul]
  change (∑' d : ℕ, ENNReal.ofReal (x ^ d / (d.factorial : ℝ) * Real.exp (-x))) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => mul_nonneg
    (div_nonneg (pow_nonneg hx d) (Nat.cast_nonneg _)) (Real.exp_pos _).le) hExp.summable,
    hExp.tsum_eq, ENNReal.ofReal_one]

example : ∀ (N : ℕ) (q : QParameter) (γ : PositiveTime),
    (∀ lam, 0 ≤ qWhittakerMass N q γ lam) ∧ IsProbabilityMeasure (qWhittakerLaw N q γ) :=
  q_whittaker_plancherel_probability

end KPZErgodicity.GridTail
