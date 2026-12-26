module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Finite overlap couplings of probability measures on a finite label space. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PathLaws.Measure

-- Kimi K3.1 Pro Low supplied the checked finite-array construction retained here.
private theorem exists_finite_overlap_coupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) :
    ∃ w : ι → ι → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = p i) ∧ (∀ j, ∑ i, w i j = q j) ∧
      (∀ i, w i i = min (p i) (q i)) := by
  let c : ι → ℝ := fun i => min (p i) (q i)
  let a : ι → ℝ := fun i => p i - c i
  let b : ι → ℝ := fun i => q i - c i
  let R : ℝ := ∑ i, a i
  -- The two residual vectors have the same total after removing the common diagonal.
  have ha (i : ι) : 0 ≤ a i := sub_nonneg.mpr (min_le_left _ _)
  have hb (i : ι) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have hsum : ∑ i, b i = R := by
    dsimp [b, R, a, c]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hps, hqs]
  have hRnonneg : 0 ≤ R := Finset.sum_nonneg (fun i _ => ha i)
  by_cases hR : R = 0
  · have ha0 : ∀ i, a i = 0 := by
      intro i
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha k)).mp hR) i (Finset.mem_univ i)
    have hb0 : ∀ i, b i = 0 := by
      intro i
      have hbs : ∑ k, b k = 0 := by rw [hsum, hR]
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hb k)).mp hbs) i (Finset.mem_univ i)
    -- Zero residual total forces both nonnegative residual vectors to vanish.
    have hpq (i : ι) : p i = q i := by
      have hai := ha0 i
      have hbi := hb0 i
      dsimp [a, b, c] at hai hbi
      linarith
    refine ⟨fun i j => if i = j then c i else 0, ?_, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst j; simpa [c] using le_min (hp i) (hq i)
      · simp [hij]
    · intro i; simp [c, hpq i]
    · intro j; simp [c, hpq j]
    · intro i; simp [c]
  · have hdiag (i : ι) : a i * b i = 0 := by
      rcases le_total (p i) (q i) with hij | hij
      · have hc : c i = p i := min_eq_left hij
        simp [a, hc]
      · have hc : c i = q i := min_eq_right hij
        simp [b, hc]
    -- Put the common mass on the diagonal, then couple residuals by their product.
    let w : ι → ι → ℝ := fun i j => (if i = j then c i else 0) + a i * b j / R
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro i j
      apply add_nonneg
      · split_ifs
        · exact le_min (hp i) (hq i)
        · exact le_rfl
      · exact div_nonneg (mul_nonneg (ha i) (hb j)) hRnonneg
    · intro i
      -- Summing a residual row cancels the common total R in the denominator.
      have hprod : ∑ j, a i * b j / R = a i := by
        rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
        simp [hR]
      calc
        ∑ j, w i j = c i + ∑ j, a i * b j / R := by simp [w, Finset.sum_add_distrib]
        _ = c i + a i := by rw [hprod]
        _ = p i := by dsimp [a]; ring
    · intro j
      -- The same factorization gives each residual column its prescribed mass.
      have hprod : ∑ i, a i * b j / R = b j := by
        rw [← Finset.sum_div, ← Finset.sum_mul, show ∑ i, a i = R from rfl]
        simp [hR]
      calc
        ∑ i, w i j = c j + ∑ i, a i * b j / R := by simp [w, Finset.sum_add_distrib]
        _ = c j + b j := by rw [hprod]
        _ = q j := by dsimp [b]; ring
    · intro i; simp [w, hdiag i, c]

/-- Finite probability measures admit a coupling whose diagonal mass at each
label is the smaller of the two marginal masses. The checked array places the
common mass on the diagonal and, when the residual total is positive, couples
the remaining masses by their product divided by that total. Its finite PMF
realization supplies the finite-label step of the subsequential coupling
preceding DOV L:sheet-lem. The array construction was supplied under the open
weight attribution `OPEN-MATH-OS-PRODUCTION, finite-label-overlap-coupling`. -/
theorem exists_finite_overlap_measure_coupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P Q : Measure ι) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ Γ : Measure (ι × ι), IsProbabilityMeasure Γ ∧
      Measure.map Prod.fst Γ = P ∧ Measure.map Prod.snd Γ = Q ∧
      ∀ i, Γ {(i, i)} = ENNReal.ofReal (min (P {i}).toReal (Q {i}).toReal) := by
  classical
  let p : ι → ℝ := fun i => (P {i}).toReal
  let q : ι → ℝ := fun i => (Q {i}).toReal
  -- Singleton masses form probability vectors because the finite space is atomic.
  have hp (i : ι) : 0 ≤ p i := ENNReal.toReal_nonneg
  have hq (i : ι) : 0 ≤ q i := ENNReal.toReal_nonneg
  have hps : ∑ i, p i = 1 := by
    rw [← ENNReal.toReal_sum (fun i hi => measure_ne_top P {i}), sum_measure_singleton]
    simp
  have hqs : ∑ i, q i = 1 := by
    rw [← ENNReal.toReal_sum (fun i hi => measure_ne_top Q {i}), sum_measure_singleton]
    simp
  obtain ⟨w, hw, hrow, hcol, hdiag⟩ :=
    exists_finite_overlap_coupling p q hp hq hps hqs
  -- Convert the real array to ENNReal weights for the finite PMF construction.
  let F : ι × ι → ℝ≥0∞ := fun z => ENNReal.ofReal (w z.1 z.2)
  have hF : ∑ z, F z = 1 := by
    simp only [F]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hw z.1 z.2), Fintype.sum_prod_type]
    simp only [hrow, hps]
    simp
  have hFrow (i : ι) : ∑ j, F (i, j) = P {i} := by
    simp only [F]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw i j), hrow i]
    exact ENNReal.ofReal_toReal (measure_ne_top P {i})
  have hFcol (j : ι) : ∑ i, F (i, j) = Q {j} := by
    simp only [F]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i j), hcol j]
    exact ENNReal.ofReal_toReal (measure_ne_top Q {j})
  let Γ : Measure (ι × ι) := (PMF.ofFintype F hF).toMeasure
  have hprob : IsProbabilityMeasure Γ := inferInstance
  refine ⟨Γ, hprob, ?_, ?_, ?_⟩
  -- Identify the first marginal by checking its singleton masses.
  · apply Measure.ext_of_singleton
    intro i
    rw [Measure.map_apply measurable_fst (measurableSet_singleton i)]
    dsimp only [Γ]
    rw [PMF.toMeasure_ofFintype_apply _ _ (measurable_fst (measurableSet_singleton i)),
      tsum_fintype, Fintype.sum_prod_type]
    simpa only [Set.indicator_apply, Set.mem_preimage, Prod.fst, Set.mem_singleton_iff,
      Finset.sum_ite_irrel, Finset.sum_const_zero, ite_true, Finset.sum_ite_eq', Finset.mem_univ] using hFrow i
  -- Identify the second marginal by the corresponding column sums.
  · apply Measure.ext_of_singleton
    intro j
    rw [Measure.map_apply measurable_snd (measurableSet_singleton j)]
    dsimp only [Γ]
    rw [PMF.toMeasure_ofFintype_apply _ _ (measurable_snd (measurableSet_singleton j)),
      tsum_fintype, Fintype.sum_prod_type]
    simpa only [Set.indicator_apply, Set.mem_preimage, Prod.snd, Set.mem_singleton_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hFcol j
  -- The PMF singleton formula returns the prescribed common diagonal mass.
  · intro i
    dsimp only [Γ]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]
    exact congrArg ENNReal.ofReal (hdiag i)

end PathLaws.Measure
