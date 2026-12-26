module

public import PathLaws.LastPassage.BrownianStationaryIncrementGaussian
public import PathLaws.Brownian.DriftedLawsAux
public import Mathlib.Analysis.PSeries

/-! Gaussian grid increments in DOV Theorem 6.3, Step 2. -/

@[expose] public section
namespace PathLaws.DL
open MeasureTheory ProbabilityTheory Set
open Filter
open scoped NNReal

/-- A derivation of the omitted Gaussian estimate in DOV Theorem 6.3, Step 2:
the finite increment maximum obeys the union bound by the Chernoff estimate
`measure_tails_le_of_hasLaw_gaussianReal`. -/
theorem gaussian_grid_increment_max_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k n : ℕ}
    (X : Fin k → Fin n → Ω → ℝ) (v : ℝ≥0) (hv : 0 < v)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal 0 v) μ)
    (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | ∃ i j, a ≤ |X i j ω|} ≤
      (2 * k * n : ℝ) * Real.exp (-(a^2) / (2 * (v : ℝ))) := by
  -- Each cell event is a union of the upper and lower Gaussian tails.
  have hcell (i : Fin k) (j : Fin n) :
      μ.real {ω | a ≤ |X i j ω|} ≤ 2 * Real.exp (-(a^2) / (2 * (v : ℝ))) := by
    have heq : {ω | a ≤ |X i j ω|} =
        {ω | a ≤ X i j ω} ∪ {ω | X i j ω ≤ -a} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, le_abs, le_neg]
    have ht := measure_tails_le_of_hasLaw_gaussianReal (hX i j) hv a ha
    rw [heq]
    calc
      μ.real ({ω | a ≤ X i j ω} ∪ {ω | X i j ω ≤ -a}) ≤
          μ.real {ω | a ≤ X i j ω} + μ.real {ω | X i j ω ≤ -a} :=
        measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(a^2) / (2 * (v : ℝ))) := by linarith [ht.1, ht.2]
  -- Sum over the finite product of row and cell indices.
  have hevent : {ω | ∃ i j, a ≤ |X i j ω|} =
      ⋃ p : Fin k × Fin n, {ω | a ≤ |X p.1 p.2 ω|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Prod.exists]
  rw [hevent]
  calc
    μ.real (⋃ p : Fin k × Fin n, {ω | a ≤ |X p.1 p.2 ω|}) ≤
        ∑ p : Fin k × Fin n, μ.real {ω | a ≤ |X p.1 p.2 ω|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin k × Fin n, 2 * Real.exp (-(a^2) / (2 * (v : ℝ))) :=
      Finset.sum_le_sum fun p _ => hcell p.1 p.2
    _ = (2 * k * n : ℝ) * Real.exp (-(a^2) / (2 * (v : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

/-- The variance-two Brownian increments on the unit grid satisfy the Gaussian
maximum bound, by `IsTwoSidedBrownianReal.hasLaw_increment` and Gaussian scaling
(DOV Theorem 6.3, Step 2). -/
theorem brownian_grid_increment_max_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k n : ℕ} (hn : 0 < n)
    (B : Fin k → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | ∃ i : Fin k, ∃ j : Fin n,
      a ≤ |Real.sqrt 2 * (B i ω ((j.val + 1 : ℝ) / n) - B i ω (j.val / n))|} ≤
      (2 * k * n : ℝ) * Real.exp (-(a^2) / (2 * (2 / (n : ℝ)))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let v : ℝ≥0 := ⟨2 / (n : ℝ), by positivity⟩
  have hv : 0 < v := by show (0 : ℝ) < 2 / (n : ℝ); positivity
  have hlaw (i : Fin k) (j : Fin n) :
      HasLaw (fun ω => Real.sqrt 2 *
        (B i ω ((j.val + 1 : ℝ) / n) - B i ω (j.val / n)))
        (gaussianReal 0 v) μ := by
    -- The grid cell has length 1/n; spatial scaling multiplies variance by two.
    have ht : ((j.val + 1 : ℝ) / n) - j.val / n = 1 / (n : ℝ) := by
      field_simp
      ring
    have h := gaussianReal_const_mul ((hB i).hasLaw_increment
      (j.val / n) ((j.val + 1 : ℝ) / n)) (Real.sqrt 2)
    convert h using 1
    congr 1
    · simp only [mul_zero]
    · apply NNReal.eq
      simp only [ht, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      change 2 / (n : ℝ) = 2 * (1 / (n : ℝ))
      ring
  exact gaussian_grid_increment_max_tail μ _ v hv hlaw a ha

/-- The grid values of the variance-two rows in DOV Theorem 6.3, Step 1,
obey the Step 2 Gaussian bound, using `IsTwoSidedBrownianReal.hasLaw_increment`
and the Chernoff estimate `measure_tails_le_of_hasLaw_gaussianReal`. -/
theorem scaled_brownian_grid_increment_max_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k n : ℕ} (hn : 0 < n)
    (B : Fin k → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (H : Fin k → Ω → ℝ → ℝ)
    (hH : ∀ i ω t, t ∈ Icc (0 : ℝ) 1 → H i ω t = Real.sqrt 2 * B i ω t)
    (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | ∃ i : Fin k, ∃ j : Fin n,
      a ≤ |H i ω ((j.val + 1 : ℝ) / n) - H i ω (j.val / n)|} ≤
      (2 * k * n : ℝ) * Real.exp (-(a^2) / (2 * (2 / (n : ℝ)))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hgrid (j : Fin n) : (j.val : ℝ) / n ∈ Icc (0 : ℝ) 1 ∧
      (j.val + 1 : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    constructor <;> constructor
    · positivity
    · apply (div_le_one hnR).2
      linarith
    · positivity
    · exact (div_le_one hnR).2 hj
  have hevent : {ω | ∃ i : Fin k, ∃ j : Fin n,
      a ≤ |H i ω ((j.val + 1 : ℝ) / n) - H i ω (j.val / n)|} =
      {ω | ∃ i : Fin k, ∃ j : Fin n,
      a ≤ |Real.sqrt 2 * (B i ω ((j.val + 1 : ℝ) / n) - B i ω (j.val / n))|} := by
    ext ω
    simp only [mem_ofPred_eq]
    apply exists_congr fun i => exists_congr fun j => ?_
    rw [hH i ω _ (hgrid j).2, hH i ω _ (hgrid j).1, ← mul_sub]
  rw [hevent]
  exact brownian_grid_increment_max_tail μ hn B hB a ha

-- A logarithmic Gaussian tail eventually beats the inverse-square series.
private theorem summable_log_gaussian :
    Summable (fun k : ℕ => 4 * (k : ℝ)^2 * Real.exp (-(Real.log (k : ℝ))^2 / 4)) := by
  have hs : Summable (fun k : ℕ => 4 * (k : ℝ) ^ (-2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
  apply hs.of_norm_bounded_eventually_nat
  -- Eventually the logarithm is at least sixteen, so the exponent beats minus two log k.
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 16, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : -(Real.log (k : ℝ))^2 / 4 + 2 * Real.log (k : ℝ) ≤
      -2 * Real.log (k : ℝ) := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : (k : ℝ)^2 = Real.exp (2 * Real.log (k : ℝ)) := by
    rw [show (2 : ℝ) * Real.log (k : ℝ) = Real.log (k : ℝ) + Real.log (k : ℝ) by ring, Real.exp_add, Real.exp_log hkpos]
    ring
  have hm : (k : ℝ) ^ (-2 : ℝ) = Real.exp (-2 * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hkpos]
    congr 1
    ring
  rw [hp, hm, mul_assoc, ← Real.exp_add]
  gcongr
  linarith

/-- The node-increment probabilities in DOV Theorem 6.3, E:Mk, are summable.
The grid bound is `scaled_brownian_grid_increment_max_tail`; the paper-scale
threshold dominates the threshold expressed using the rounded grid size. -/
theorem scaled_brownian_grid_increment_summable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1 / 3)
    (B : ∀ k, Fin k → Ω → C(ℝ, ℝ))
    (hB : ∀ k i, IsTwoSidedBrownianReal (B k i) μ)
    (H : ∀ k, Fin k → Ω → ℝ → ℝ)
    (hH : ∀ k i ω t, t ∈ Icc (0 : ℝ) 1 → H k i ω t = Real.sqrt 2 * B k i ω t) :
    Summable (fun k : ℕ => μ.real {ω | ∃ i : Fin k,
      ∃ j : Fin ⌈(k : ℝ) ^ (2 / 3 + γ)⌉₊,
      Real.log k / Real.sqrt ((k : ℝ) ^ (2 / 3 + γ)) ≤
        |H k i ω ((j.val + 1 : ℝ) / ⌈(k : ℝ) ^ (2 / 3 + γ)⌉₊) -
         H k i ω (j.val / ⌈(k : ℝ) ^ (2 / 3 + γ)⌉₊)|}) := by
  apply summable_log_gaussian.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  let n : ℕ := ⌈(k : ℝ) ^ (2 / 3 + γ)⌉₊
  -- The finite prefix is harmless; on the tail the rounded grid size is positive.
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) ^ (2 / 3 + γ) := lt_of_lt_of_le (by norm_num) (Real.one_le_rpow hkR (by linarith [hγ]))
  have hnlo : (k : ℝ) ^ (2 / 3 + γ) ≤ n := Nat.le_ceil _
  have hnR : (0 : ℝ) < n := lt_of_lt_of_le hp hnlo
  have hn : 0 < n := by exact_mod_cast hnR
  have hnu : n ≤ k := by
    apply Nat.ceil_le.mpr
    exact Real.rpow_le_self_of_one_le hkR (by linarith)
  have hnupper : (n : ℝ) ≤ k := by exact_mod_cast hnu
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hkR
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  -- Rounding up enlarges the denominator and lowers the comparison threshold.
  have hth : Real.log k / Real.sqrt (n : ℝ) ≤
      Real.log k / Real.sqrt ((k : ℝ) ^ (2 / 3 + γ)) := by
    exact div_le_div_of_nonneg_left hlog (Real.sqrt_pos.2 hp) (Real.sqrt_le_sqrt hnlo)
  have hsub : {ω | ∃ i : Fin k, ∃ j : Fin n,
      Real.log k / Real.sqrt ((k : ℝ) ^ (2 / 3 + γ)) ≤
        |H k i ω ((j.val + 1 : ℝ) / n) - H k i ω (j.val / n)|} ⊆
      {ω | ∃ i : Fin k, ∃ j : Fin n,
      Real.log k / Real.sqrt (n : ℝ) ≤
        |H k i ω ((j.val + 1 : ℝ) / n) - H k i ω (j.val / n)|} := by
    rintro ω ⟨i, j, hj⟩
    exact ⟨i, j, hth.trans hj⟩
  -- Apply the checked Gaussian readout estimate and simplify its exponent.
  have hbound := scaled_brownian_grid_increment_max_tail μ hn (B k) (hB k) (H k)
    (hH k) (Real.log k / Real.sqrt (n : ℝ)) (div_nonneg hlog hsqrt.le)
  have hexp : -(Real.log k / Real.sqrt (n : ℝ)) ^ 2 / (2 * (2 / (n : ℝ))) =
      -(Real.log k)^2 / 4 := by
    have hs := Real.sq_sqrt hnR.le
    field_simp
    nlinarith
  rw [hexp] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
  calc
    _ ≤ μ.real _ := measureReal_mono hsub
    _ ≤ (2 * k * n : ℝ) * Real.exp (-(Real.log k)^2 / 4) := hbound
    _ ≤ 4 * (k : ℝ)^2 * Real.exp (-(Real.log k)^2 / 4) := by
      have : (2 * (k : ℝ) * n) ≤ 4 * (k : ℝ)^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)

end PathLaws.DL
