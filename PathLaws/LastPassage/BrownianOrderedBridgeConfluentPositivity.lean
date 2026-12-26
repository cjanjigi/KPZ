module

public import PathLaws.LastPassage.BrownianOrderedBridgePartialConfluence
public import PathLaws.LastPassage.BrownianOrderedBridgePinDerivatives
public import PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensityAux
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! Positivity properties of the partially confluent Gaussian determinant. -/

@[expose] public section

open Filter ProbabilityTheory
open Polynomial
open scoped BigOperators NNReal Topology

namespace PathLaws

/-- Equal pins have strictly increasing derivative orders, by the counting
definition `pinTieOrder` used in the partial-confluence determinant. -/
theorem pinTieOrder_lt_of_eq {n : ℕ} (x : Fin n → ℝ) {i j : Fin n}
    (hij : i < j) (heq : x i = x j) : pinTieOrder x i < pinTieOrder x j := by
  classical
  unfold pinTieOrder
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iio] at hk ⊢
    exact ⟨lt_trans hk.1 hij, hk.2.trans heq⟩
  · intro h
    have hj : i ∈ (Finset.Iio j).filter (fun l => x l = x j) := by
      simp [hij, heq]
    rw [← h] at hj
    simp at hj

/-- The limiting determinant is nonnegative on the strict chamber, by
`tendsto_gaussian_det_partial_confluence` and `DL.brownian_chamber_det_pos`. -/
theorem gaussian_det_partial_confluence_nonneg {n : ℕ} (x : Fin n → ℝ)
    (hx : Monotone x) (z : Fin n → ℝ) (hz : StrictMono z) (s : ℝ≥0) (hs : 0 < s) :
    0 ≤ (Matrix.of fun (i j : Fin n) =>
      iteratedDeriv (pinTieOrder x i) (fun u => gaussianPDFReal u s (z j)) (x i)).det := by
  -- Positive rank spacing makes the weak pins strictly increasing.
  have hstrict (ε : ℝ) (hε : 0 < ε) : StrictMono (fun i : Fin n => x i + ε * (i : ℝ)) := by
    intro i j hij
    have hxij := hx hij.le
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    nlinarith
  -- The strict-chamber determinants and the spacing powers are positive.
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ (Matrix.of fun (i j : Fin n) =>
        gaussianPDFReal (x i + ε * (i : ℝ)) s (z j)).det /
          ε ^ (∑ i : Fin n, pinTieOrder x i) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (div_pos (DL.brownian_chamber_det_pos s (by exact_mod_cast hs)
      _ z (hstrict ε hε) hz) (pow_pos hε _)).le
  -- Pass the inequality to the confluence limit.
  exact ge_of_tendsto (tendsto_gaussian_det_partial_confluence x hx z s hs) hpos

/-- The limiting determinant is continuous in its evaluation points, by the
polynomial formula `iteratedDeriv_gaussianPDFReal_pin`. -/
theorem continuous_gaussian_det_partial_confluence {n : ℕ} (x : Fin n → ℝ) (s : ℝ≥0) :
    Continuous (fun z : Fin n → ℝ => (Matrix.of fun (i j : Fin n) =>
      iteratedDeriv (pinTieOrder x i) (fun u => gaussianPDFReal u s (z j)) (x i)).det) := by
  -- Each entry is a polynomial times a Gaussian, and determinants are continuous.
  simp_rw [iteratedDeriv_gaussianPDFReal_pin]
  unfold gaussianPDFReal
  fun_prop

private theorem tendsto_polynomial_div_exp_mul (p : ℝ[X]) {b : ℝ} (hb : 0 < b) (d : ℕ) :
    Tendsto (fun u : ℝ => (p.eval u / Real.exp (b * u)) / u ^ d) atTop (𝓝 0) := by
  -- Rescale the argument in the polynomial-over-exponential limit.
  have hscaled := (p.comp (C b⁻¹ * X)).tendsto_div_exp_atTop.comp
    ((tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id)
  have hdecay : Tendsto (fun u : ℝ => p.eval u / Real.exp (b * u)) atTop (𝓝 0) := by
    refine hscaled.congr fun u => ?_
    have hcancel : b⁻¹ * (b * u) = u := by field_simp
    simp [eval_comp, hcancel]
  -- The reciprocal degree power has a finite limit, also when the degree is zero.
  have hpower := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow d
  simpa only [div_eq_mul_inv, inv_pow, zero_mul] using hdecay.mul hpower

private theorem polynomial_eq_zero_of_sum_mul_exp (A : Finset ℝ) (P : ℝ → ℝ[X])
    (hzero : ∀ u : ℝ, ∑ b ∈ A, (P b).eval u * Real.exp (b * u) = 0)
    {a₀ : ℝ} (ha₀ : a₀ ∈ A) : P a₀ = 0 := by
  classical
  by_contra hne
  -- Choose the largest exponent with a nonzero group polynomial.
  let B := A.filter fun b => P b ≠ 0
  have hB : B.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hne⟩⟩
  let a := B.max' hB
  have ha : a ∈ B := Finset.max'_mem B hB
  have hPa : P a ≠ 0 := (Finset.mem_filter.mp ha).2
  let d := (P a).natDegree
  have hterm (b : ℝ) (hb : b ∈ B) :
      Tendsto (fun u : ℝ => ((P b).eval u / Real.exp ((a - b) * u)) / u ^ d)
        atTop (𝓝 (if b = a then (P a).leadingCoeff else 0)) := by
    by_cases hba : b = a
    · -- The largest group, divided by its degree power, tends to its leading coefficient.
      subst b
      have hdegree : (P a).degree = ((X : ℝ[X]) ^ d).degree := by
        rw [degree_eq_natDegree hPa, degree_X_pow]
      simpa [eval_pow, leadingCoeff_pow] using
        (P a).div_tendsto_atTop_leadingCoeff_div_of_degree_eq ((X : ℝ[X]) ^ d) hdegree
    · -- Every smaller exponential group vanishes after division.
      have hlt : b < a := (Finset.le_max' B b hb).lt_of_ne hba
      simpa only [ite_eq_right hba] using tendsto_polynomial_div_exp_mul (P b) (sub_pos.mpr hlt) d
  have hsum := tendsto_finsetSum B hterm
  rw [Finset.sum_ite_eq' B a, ite_eq_left ha] at hsum
  -- Divide the vanishing sum by the largest exponential and the degree power.
  have hdiv (u : ℝ) :
      (∑ b ∈ B, ((P b).eval u / Real.exp ((a - b) * u)) / u ^ d) = 0 := by
    calc
      _ = (∑ b ∈ B, (P b).eval u * Real.exp (b * u)) /
          Real.exp (a * u) / u ^ d := by
        rw [Finset.sum_div, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b _
        rw [sub_mul, Real.exp_sub, div_div_eq_mul_div]
      _ = (∑ b ∈ A, (P b).eval u * Real.exp (b * u)) /
          Real.exp (a * u) / u ^ d := by
        rw [← Finset.sum_filter_add_sum_filter_not A (fun b => P b ≠ 0)]
        have hvanish : ∑ b ∈ A.filter (fun b => ¬ P b ≠ 0),
            (P b).eval u * Real.exp (b * u) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hp : P b = 0 := not_not.mp (Finset.mem_filter.mp hb).2
          simp [hp]
        rw [hvanish, add_zero]
      _ = 0 := by rw [hzero, zero_div, zero_div]
  have hlead : (P a).leadingCoeff = 0 :=
    tendsto_nhds_unique (hsum.congr hdiv) tendsto_const_nhds
  exact hPa (leadingCoeff_eq_zero.mp hlead)

private theorem gaussianPDFReal_pin_factor (s : ℝ≥0) (x u : ℝ) :
    gaussianPDFReal x s u =
      gaussianPDFReal 0 s u * (Real.exp (-(x ^ 2) / (2 * (s : ℝ))) *
        Real.exp ((x / (s : ℝ)) * u)) := by
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  simp only [sub_zero]
  congr 2
  by_cases hs : (s : ℝ) = 0
  · simp [hs]
  · field_simp
    ring

/-- The rows given by `iteratedDeriv_gaussianPDFReal_pin` are linearly independent.
This is an auxiliary calculation for Dauvergne–Virág Definition 2.2. -/
theorem linearIndependent_gaussian_partial_confluence_rows {n : ℕ} (x : Fin n → ℝ)
    (s : ℝ≥0) (hs : 0 < s) :
    LinearIndependent ℝ (fun (i : Fin n) (u : ℝ) =>
      iteratedDeriv (pinTieOrder x i) (fun v => gaussianPDFReal v s u) (x i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let level (i : Fin n) := x i / (s : ℝ)
  let Q (i : Fin n) := (gaussianPinPolynomial s (pinTieOrder x i)).comp (X - C (x i))
  let w (i : Fin n) := c i * Real.exp (-(x i ^ 2) / (2 * (s : ℝ)))
  let A := Finset.univ.image level
  let P (b : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => level i = b), C (w i) * Q i
  -- Remove the common Gaussian factor using its positivity at positive variance.
  have hrow (u : ℝ) : ∑ i : Fin n, w i * (Q i).eval u * Real.exp (level i * u) = 0 := by
    have h := congrFun hc u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      iteratedDeriv_gaussianPDFReal_pin] at h
    have heval (i : Fin n) : (Q i).eval u =
        (gaussianPinPolynomial s (pinTieOrder x i)).eval (u - x i) := by simp [Q, eval_comp]
    have hfactored : gaussianPDFReal 0 s u *
        (∑ i : Fin n, w i * (Q i).eval u * Real.exp (level i * u)) = 0 := by
      calc
        _ = ∑ i : Fin n, c i * ((gaussianPinPolynomial s (pinTieOrder x i)).eval (u - x i) *
            gaussianPDFReal (x i) s u) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [heval, gaussianPDFReal_pin_factor s (x i) u]
          dsimp [w, level]
          ring
        _ = 0 := h
    exact (mul_eq_zero.mp hfactored).resolve_left (gaussianPDFReal_pos 0 s u hs.ne').ne'
  -- Group the weighted, shifted polynomials by their common exponent.
  have hgroup (u : ℝ) : ∑ b ∈ A, (P b).eval u * Real.exp (b * u) = 0 := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    rw [← hrow u, ← Finset.sum_fiberwise_of_maps_to (g := level)
      (fun i hi => Finset.mem_image_of_mem level hi)
      (fun i => w i * (Q i).eval u * Real.exp (level i * u))]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  have hdegree (i : Fin n) : (Q i).natDegree = pinTieOrder x i := by
    simp [Q, natDegree_comp, (gaussianPinPolynomial_degree_leadingCoeff s hs _).1]
  have hlead (i : Fin n) : (Q i).leadingCoeff ≠ 0 := by
    have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    simpa [Q, leadingCoeff_comp (q := X - C (x i)) (by simp),
      (gaussianPinPolynomial_degree_leadingCoeff s hs _).2] using
      (pow_ne_zero (pinTieOrder x i) (inv_ne_zero hsR))
  -- In each tied block, the last nonzero coefficient has the unique highest degree.
  intro i
  by_contra hi
  let B := Finset.univ.filter fun j => level j = level i ∧ c j ≠ 0
  have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi⟩⟩
  let j := B.max' hB
  obtain ⟨hjlevel, hjc⟩ := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
  have hcoeff : (P (level i)).coeff (pinTieOrder x j) =
      w j * (Q j).leadingCoeff := by
    simp only [P, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_eq_single j]
    · rw [← hdegree j, coeff_natDegree]
    · intro k hk hkj
      by_cases hkc : c k = 0
      · simp [w, hkc]
      have hklevel := (Finset.mem_filter.mp hk).2
      have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklevel, hkc⟩
      have hkjlt : k < j := (Finset.le_max' B k hkB).lt_of_ne hkj
      have hpin : x k = x j :=
        (div_left_inj' (show (s : ℝ) ≠ 0 by exact_mod_cast hs.ne')).mp
          (hklevel.trans hjlevel.symm)
      rw [coeff_eq_zero_of_natDegree_lt ((hdegree k).trans_lt
        (pinTieOrder_lt_of_eq x hkjlt hpin)), mul_zero]
    · exact fun h => False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlevel⟩))
  have hP := polynomial_eq_zero_of_sum_mul_exp A P hgroup
    (Finset.mem_image_of_mem level (Finset.mem_univ i))
  have hnonzero : w j * (Q j).leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero hjc (Real.exp_ne_zero _)) (hlead j)
  rw [hP, coeff_zero] at hcoeff
  exact hnonzero hcoeff.symm

private theorem span_range_evaluation_eq_top {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : LinearIndependent ℝ f) :
    Submodule.span ℝ (Set.range (fun u i => f i u)) = ⊤ := by
  classical
  let v (u : ℝ) (i : Fin n) := f i u
  let W := Submodule.span ℝ (Set.range v)
  change W = ⊤
  -- A functional annihilating the evaluation vectors gives a relation among the rows.
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  let e := Pi.basisFun ℝ (Fin n)
  have hφsum (y : Fin n → ℝ) : φ y = ∑ i, y i * φ (e i) := by
    have h := congrArg φ (e.sum_repr y)
    simpa only [e, map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] using h.symm
  have hrelation : (∑ i, φ (e i) • f i) = 0 := by
    ext u
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφ (v u)
      (Submodule.subset_span (Set.mem_range_self u))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply, v]
      using (hφsum (v u)).symm.trans hz
  have hcoeff := Fintype.linearIndependent_iff.mp hf _ hrelation
  -- All its coordinate coefficients vanish by row independence.
  apply LinearMap.ext
  intro y
  change φ y = 0
  rw [hφsum]
  simp only [hcoeff, mul_zero, Finset.sum_const_zero]

private theorem exists_strictMono_det_evaluation_ne_zero {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : LinearIndependent ℝ f) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ (Matrix.of fun i j => f i (z j)).det ≠ 0 := by
  classical
  let v (u : ℝ) (i : Fin n) := f i u
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := span_range_evaluation_eq_top hf
  -- Choose a basis among the spanning evaluation vectors and index it by Fin n.
  let b := Module.Basis.ofSpan hspan.ge
  let := FiniteDimensional.fintypeBasisIndex b
  have hcard := Module.finrank_eq_card_basis b
  rw [Module.finrank_fin_fun] at hcard
  let e := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hcard)
  have hv (j : Fin n) : b (e j) ∈ Set.range v :=
    Module.Basis.ofSpan_subset hspan.ge ⟨e j, rfl⟩
  choose z hz using hv
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f i (z j)
  have hcols : LinearIndependent ℝ M.col := by
    have heq : M.col = fun j => b (e j) := funext hz
    rw [heq]
    exact b.linearIndependent.comp e e.injective
  have hdet : M.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col hcols)
  -- Independent columns give distinct evaluation arguments, so sorting is strict.
  have hzinj : Function.Injective z := by
    intro i j hij
    apply hcols.injective
    exact congrArg v hij
  let σ := Tuple.sort z
  refine ⟨z ∘ σ, (Tuple.monotone_sort z).strictMono_of_injective (hzinj.comp σ.injective), ?_⟩
  -- The column permutation preserves the absolute determinant.
  change (M.submatrix (Equiv.refl _) σ).det ≠ 0
  intro hzero
  have habs := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ M
  rw [hzero, abs_zero] at habs
  exact hdet (abs_eq_zero.mp habs.symm)

/-- The limiting determinant in `tendsto_gaussian_det_partial_confluence` is
strictly positive at some point of the strict chamber. This is an auxiliary
calculation for Dauvergne–Virág Definition 2.2. -/
theorem exists_gaussian_det_partial_confluence_pos {n : ℕ} (x : Fin n → ℝ)
    (hx : Monotone x) (s : ℝ≥0) (hs : 0 < s) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ 0 < (Matrix.of fun (i j : Fin n) =>
      iteratedDeriv (pinTieOrder x i) (fun u => gaussianPDFReal u s (z j)) (x i)).det := by
  -- Independent rows give a nonzero determinant at a strictly increasing tuple.
  obtain ⟨z, hz, hdet⟩ := exists_strictMono_det_evaluation_ne_zero
    (linearIndependent_gaussian_partial_confluence_rows x s hs)
  -- At that tuple the confluence limit is nonnegative.
  exact ⟨z, hz, lt_of_le_of_ne (gaussian_det_partial_confluence_nonneg x hx z hz s hs) hdet.symm⟩

/-- The strict chamber points where the limiting determinant is positive form
an open set, by `continuous_gaussian_det_partial_confluence`. -/
theorem isOpen_gaussian_det_partial_confluence_pos {n : ℕ} (x : Fin n → ℝ) (s : ℝ≥0) :
    IsOpen {z : Fin n → ℝ | StrictMono z ∧ 0 < (Matrix.of fun (i j : Fin n) =>
      iteratedDeriv (pinTieOrder x i) (fun u => gaussianPDFReal u s (z j)) (x i)).det} := by
  -- The chamber is the intersection of finitely many strict coordinate inequalities.
  have hchamber : IsOpen {z : Fin n → ℝ | StrictMono z} := by
    let pairs := Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)
    have heq : {z : Fin n → ℝ | StrictMono z} =
        ⋂ ij ∈ pairs, {z | z ij.1 < z ij.2} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, pairs, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.forall]
      rfl
    rw [heq]
    exact isOpen_biInter_finset fun ij _ => isOpen_lt (continuous_apply ij.1) (continuous_apply ij.2)
  -- Positivity of the continuous determinant supplies the other open condition.
  exact hchamber.inter (isOpen_lt continuous_const (continuous_gaussian_det_partial_confluence x s))

end PathLaws
end
