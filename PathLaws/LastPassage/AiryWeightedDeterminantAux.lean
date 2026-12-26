module

public import PathLaws.LastPassage.AirySpectralTimeSymmetries
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PathLaws.LastPassage.AiryFredholmTimeSeparation
import PathLaws.LastPassage.BrownianAiryKernelLimit
import PathLaws.LastPassage.BrownianFredholmConvergence
import PathLaws.LastPassage.BrownianFredholmFinite
import PathLaws.LastPassage.HermiteHistoryGapDeterminant
import PathLaws.LastPassage.DVAiryTopClockTails
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-! Finite projection estimates for the weighted Airy trace argument. -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace KPZErgodicity.GridTail

private theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 - p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg fun i _ => hp i
    calc
      _ ≤ (1 - p a) * (1 - ∑ i ∈ s, p i) := by nlinarith only [mul_nonneg (hp a) hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp' a))

open Classical in
private theorem det_one_sub_bounds {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G.PosSemidef) (hC : (1 - G).PosSemidef) :
    0 ≤ (1 - G).det ∧ (1 - G).det ≤ Real.exp (-G.trace) ∧ 1 - (1 - G).det ≤ G.trace := by
  let p := hG.1.eigenvalues
  have hp (i : Fin n) : 0 ≤ p i := hG.eigenvalues_nonneg i
  -- Test positivity of the complement on each normalized eigenvector.
  have hp' (i : Fin n) : p i ≤ 1 := by
    let v : Fin n → ℝ := ⇑(hG.1.eigenvectorBasis i)
    have hn : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      simp only [inner_self_eq_norm_sq_to_K, hG.1.eigenvectorBasis.orthonormal.1 i]
      norm_num
    have hv : G *ᵥ v = p i • v := hG.1.mulVec_eigenvectorBasis i
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv, dotProduct_smul, hn,
      smul_eq_mul, mul_one] at h
    exact sub_nonneg.mp h
  -- Diagonalize the two matrices in the same eigenbasis.
  let U := hG.1.eigenvectorUnitary
  have he : 1 - G = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i => 1 - p i) := by
    rw [show G = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal p) from hG.1.spectral_theorem,
      ← map_one (Unitary.conjStarAlgAut ℝ _ U), ← map_sub]
    exact congrArg (Unitary.conjStarAlgAut ℝ _ U) (by
      rw [← Matrix.diagonal_one, Matrix.diagonal_sub])
  have hdet : (1 - G).det = ∏ i, (1 - p i) := by
    rw [he, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hu : (↑U : Matrix (Fin n) (Fin n) ℝ).det * (star (↑U : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by
      rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
    rw [mul_right_comm, hu, one_mul]
  have htrace : G.trace = ∑ i, p i := hG.1.trace_eq_sum_eigenvalues
  refine ⟨hC.det_nonneg, ?_, ?_⟩
  · rw [hdet, htrace]
    let q : Fin n → Set.Icc (0 : ℝ) 1 := fun i => ⟨p i, hp i, hp' i⟩
    simpa only [Finset.sum_neg_distrib] using
      PathLaws.DL.bernoulli_no_points_prod_le_exp q
  · rw [hdet, htrace]
    linarith only [prod_one_sub_ge_one_sub_sum Finset.univ p hp hp']

open Classical in
private theorem gram_posSemidef {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {n : ℕ} (f : Fin n → X → ℝ) (hf : ∀ i j, Integrable (fun x => f i x * f j x) μ) :
    (Matrix.of fun i j => ∫ x, f i x * f j x ∂μ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, mul_comm (f j _) (f i _)]
  · intro v
    let g (i j : Fin n) (x : X) := v i * (f i x * f j x) * v j
    have hg (i j : Fin n) : Integrable (g i j) μ := ((hf i j).const_mul _).mul_const _
    have he (x : X) : (∑ i, ∑ j, g i j x) = (∑ i, v i * f i x) ^ 2 := by
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [g]; ring
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum, ← mul_assoc]
    calc
      0 ≤ ∫ x, (∑ i, v i * f i x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      _ = ∫ x, ∑ i, ∑ j, g i j x ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => (he x).symm)
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hg i j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hg i j)]
        simp only [g, integral_mul_const, integral_const_mul]

open Classical in
private theorem integral_mode_kernel_coefficient {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {n : ℕ} (f : Fin n → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfg : ∀ i j, Integrable (fun x => f i x * f j x) μ)
    (m : ℕ) :
    let K (x y : X) := ∑ i, f i x * f i y
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ x, f i x * f j x ∂μ
    Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
        (Measure.pi fun _ => μ) ∧
    (∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)) =
      ∑ q : Fin m → Fin n, (Matrix.of fun i j => G (q i) (q j)).det := by
  intro K G
  let D (q : Fin m → Fin n) (x : Fin m → X) :=
    (Matrix.of fun i j => f (q i) (x j)).det * (Matrix.of fun i j => f (q i) (x j)).det
  -- Andréief in counting measure expands the sampled projection determinant.
  have hsample (x : Fin m → X) :
      (Matrix.of fun i j => K (x i) (x j)).det =
        (∑ q : Fin m → Fin n, D q x) / (m.factorial : ℝ) := by
    have hi (i j : Fin m) : Integrable (fun a : Fin n => f a (x i) * f a (x j)) Measure.count :=
      Integrable.of_finite
    have ha := (PathLaws.det_integral_mul_eq_integral_det_mul Measure.count
      (fun (i : Fin m) (a : Fin n) => f a (x i)) (fun i a => f a (x i))
      (fun _ => measurable_of_finite _) (fun _ => measurable_of_finite _) hi).2
    have hcount : (Measure.pi (fun _ : Fin m => (Measure.count : Measure (Fin n)))) =
        Measure.count := by
      apply Measure.ext_of_singleton
      intro q
      rw [Measure.pi_singleton]
      simp
    dsimp only at ha
    rw [hcount] at ha
    have ht (q : Fin m → Fin n) :
        Matrix.det (fun i j => f (q j) (x i)) =
          Matrix.det (fun i j => f (q i) (x j)) :=
      Matrix.det_transpose (Matrix.of fun i j => f (q i) (x j))
    simpa only [integral_count, ht, K, D] using! ha
  -- Andréief in the spatial measure integrates each product of mode determinants.
  have hmode (q : Fin m → Fin n) :
      Integrable (D q) (Measure.pi fun _ => μ) ∧
      (∫ x, D q x ∂(Measure.pi fun _ => μ)) =
        (m.factorial : ℝ) * (Matrix.of fun i j => G (q i) (q j)).det :=
    PathLaws.integral_det_products_eq_factorial_det μ (f ∘ q) (f ∘ q)
      (fun i => hf (q i)) (fun i => hf (q i)) (fun i j => hfg (q i) (q j))
  have hs := integrable_finsetSum Finset.univ fun q _ => (hmode q).1
  refine ⟨?_, ?_⟩
  · exact (hs.div_const _).congr (Filter.Eventually.of_forall fun x => (hsample x).symm)
  · simp_rw [hsample]
    rw [integral_div, integral_finsetSum _ (fun q _ => (hmode q).1)]
    simp_rw [(hmode _).2]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by positivity)]

open Classical in
/-- Finite weighted Hermite projections prove the determinant inequalities
used by the approved Airy trace argument. Duke `lem.locadd` cites AGZ10,
Proposition 4.2.30, for local admissibility and goodness; the coefficient
expansion here uses `PathLaws.integral_det_products_eq_factorial_det`. -/
private theorem finite_weighted_projection_trace_bounds {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {n : ℕ} (f : Fin n → X → ℝ)
    (hf : ∀ i, Measurable (f i))
    (horth : ∀ i j, Integrable (fun x => f i x * f j x) μ ∧
      (∫ x, f i x * f j x ∂μ) = if i = j then 1 else 0)
    (w : X → ℝ) (hw : Measurable w) (hwn : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    let K (x y : X) := Real.sqrt (w x) * (∑ i, f i x * f i y) * Real.sqrt (w y)
    let D := ∑' m : ℕ, (-1 : ℝ)^m / (m.factorial : ℝ) *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)
    0 ≤ D ∧ D ≤ Real.exp (-(∫ x, K x x ∂μ)) ∧ 1 - D ≤ ∫ x, K x x ∂μ := by
  intro K D
  let F (i : Fin n) (x : X) := Real.sqrt (w x) * f i x
  let F' (i : Fin n) (x : X) := Real.sqrt (1 - w x) * f i x
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ x, F i x * F j x ∂μ
  have hF (i : Fin n) : Measurable (F i) := (Real.continuous_sqrt.measurable.comp hw).mul (hf i)
  have hF' (i : Fin n) : Measurable (F' i) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub hw)).mul (hf i)
  have hmul (v a b : ℝ) (hv : 0 ≤ v) :
      (Real.sqrt v * a) * (Real.sqrt v * b) = v * (a * b) := by
    rw [show (Real.sqrt v * a) * (Real.sqrt v * b) = (Real.sqrt v)^2 * (a * b) by ring,
      Real.sq_sqrt hv]
  have hi (i j : Fin n) : Integrable (fun x => F i x * F j x) μ := by
    refine (horth i j).1.norm.mono' ((hF i).mul (hF j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F]
    rw [hmul _ _ _ (hwn x), norm_mul, Real.norm_of_nonneg (hwn x)]
    exact mul_le_of_le_one_left (norm_nonneg (f i x * f j x)) (hw₁ x)
  have hi' (i j : Fin n) : Integrable (fun x => F' i x * F' j x) μ := by
    refine (horth i j).1.norm.mono' ((hF' i).mul (hF' j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F']
    rw [hmul _ _ _ (sub_nonneg.mpr (hw₁ x)), norm_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr (hw₁ x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hwn x))
  -- Orthonormality identifies one minus the weighted Gram matrix with the complementary weight.
  have hcomp : 1 - G = Matrix.of fun i j => ∫ x, F' i x * F' j x ∂μ := by
    ext i j
    have he (x : X) : F' i x * F' j x + F i x * F j x = f i x * f j x := by
      dsimp only [F, F']
      rw [hmul _ _ _ (hwn x), hmul _ _ _ (sub_nonneg.mpr (hw₁ x))]
      ring
    have h := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall he)
    rw [integral_add (hi' i j) (hi i j), (horth i j).2] at h
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, G]
    linarith only [h]
  have hK (x y : X) : K x y = ∑ i, F i x * F i y := by
    simp only [K, F, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcoef (m : ℕ) := integral_mode_kernel_coefficient μ F hF hi m
  dsimp only at hcoef
  simp_rw [← hK] at hcoef
  -- Group the finite expansion by degree. Above rank n the tuple sum vanishes.
  have hD : D = (1 - G).det := by
    have he := PathLaws.det_one_sub_mul_diagonal_fredholm_expansion G (fun _ => (1 : ℝ))
    simp only [Matrix.diagonal_one, Fintype.card_fin, Finset.prod_const_one,
      mul_one] at he
    rw [he]
    dsimp only [D]
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun m _ => congrArg (_ * ·) (hcoef m).2
    · intro m hm
      rw [(hcoef m).2]
      have hz := PathLaws.fredholm_inner_sum_eq_zero_of_card_lt G (fun _ => (1 : ℝ)) m
        (by simp only [Fintype.card_fin]; exact Nat.lt_of_succ_le (Nat.le_of_not_gt
          (fun h => hm (Finset.mem_range.mpr h))))
      simp only [Finset.prod_const_one, mul_one] at hz
      exact (congrArg (_ * ·) hz).trans (mul_zero _)
  have htrace : G.trace = ∫ x, K x x ∂μ := by
    simp_rw [hK]
    rw [integral_finsetSum _ (fun i _ => hi i i)]
    rfl
  have hb := det_one_sub_bounds G (gram_posSemidef μ F hi)
    (hcomp.symm ▸ gram_posSemidef μ F' hi')
  rw [← hD, htrace] at hb
  exact hb

/-- The approved Hermite and cutoff trace argument passes its three finite
determinant inequalities to the limit using
`PathLaws.tendsto_fredholm_expansion`; the common diagonal envelope supplies
the limiting trace integrability. Duke `lem.locadd` cites AGZ10,
Proposition 4.2.30, for local admissibility and goodness. -/
theorem weighted_projection_trace_bounds_of_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (Kₙ : ℕ → X → X → ℝ) (K : X → X → ℝ)
    (hKₙ : ∀ n, Measurable (fun p : X × X => Kₙ n p.1 p.2))
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (w : X → ℝ) (hwpos : ∀ x, 0 < w x) (hwm : Measurable w)
    (hw : Integrable (fun x => w x ^ 2) μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, ∀ x y, |Kₙ n x y| ≤ C * w x * w y)
    (hlim : ∀ x y, Tendsto (fun n => Kₙ n x y) atTop (𝓝 (K x y)))
    (hfinite : ∀ᶠ n in atTop,
      let D := ∑' m : ℕ, (-1 : ℝ)^m / (m.factorial : ℝ) *
        ∫ x : Fin m → X, (Matrix.of fun i j => Kₙ n (x i) (x j)).det ∂(Measure.pi fun _ => μ)
      0 ≤ D ∧
      D ≤ Real.exp (-(∫ x, Kₙ n x x ∂μ)) ∧ 1 - D ≤ ∫ x, Kₙ n x x ∂μ) :
    let a (m : ℕ) := (-1 : ℝ)^m / (m.factorial : ℝ) *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)
    let D := ∑' m : ℕ, a m
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => μ)) ∧ Summable (fun m => |a m|) ∧
    Integrable (fun x => K x x) μ ∧
    0 ≤ D ∧ D ≤ Real.exp (-(∫ x, K x x ∂μ)) ∧ 1 - D ≤ ∫ x, K x x ∂μ := by
  intro a D
  obtain ⟨hi, _, hs, _, hD⟩ :=
    PathLaws.tendsto_fredholm_expansion μ Kₙ K hKₙ hK w hwpos hwm hw C hC hbound hlim
  have hdiag (n : ℕ) : Measurable (fun x => Kₙ n x x) :=
    (hKₙ n).comp (measurable_id.prodMk measurable_id)
  have hmajor (x : X) : |K x x| ≤ C * w x ^ 2 :=
    le_of_tendsto (hlim x x).abs <| hbound.mono fun n hn => by
      simpa only [pow_two, mul_assoc] using hn x x
  have hiDiag : Integrable (fun x => K x x) μ := by
    refine (hw.const_mul C).mono'
      (hK.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hmajor x
  -- Dominate the diagonal by the same square weight used for the series.
  have hI : Tendsto (fun n => ∫ x, Kₙ n x x ∂μ) atTop (𝓝 (∫ x, K x x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * w x ^ 2)
      (Filter.Eventually.of_forall fun n => (hdiag n).aestronglyMeasurable)
      (hbound.mono fun n hn => Filter.Eventually.of_forall fun x => ?_)
      (hw.const_mul C) (Filter.Eventually.of_forall fun x => hlim x x)
    simpa only [Real.norm_eq_abs, pow_two, mul_assoc] using hn x x
  refine ⟨hi, hs, hiDiag, ?_, ?_, ?_⟩
  · exact ge_of_tendsto hD (hfinite.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto hD (Real.continuous_exp.continuousAt.tendsto.comp hI.neg)
      (hfinite.mono fun _ h => h.2.1)
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hD) hI
      (hfinite.mono fun _ h => h.2.2)

local notation "edgeScale" => (fun n : ℕ => Real.sqrt ((n : ℝ) ^ (-(1 : ℝ) / 3)))

local notation "edgeHermite" => (fun (n : ℕ) (x y : ℝ) =>
  edgeScale n * PathLaws.hermiteOccupied n 0
    (2 * Real.sqrt n + edgeScale n * x) (2 * Real.sqrt n + edgeScale n * y))

private theorem measurable_edgeHermite (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => edgeHermite n p.1 p.2) := by
  apply Measurable.mul measurable_const
  change Measurable ((fun p : ℝ × ℝ => PathLaws.hermiteOccupied n 0 p.1 p.2) ∘
    (fun p : ℝ × ℝ => (2 * Real.sqrt n + edgeScale n * p.1, 2 * Real.sqrt n + edgeScale n * p.2)))
  apply (PathLaws.continuous_hermiteOccupied n 0).measurable.comp
  fun_prop

open Classical in
private theorem edge_hermite_trace_bounds (n : ℕ) (hn : 0 < n)
    (w : ℝ → ℝ) (hw : Measurable w) (hwn : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    let K (x y : ℝ) := Real.sqrt (w x) * edgeHermite n x y * Real.sqrt (w y)
    let D := ∑' m : ℕ, (-1 : ℝ)^m / (m.factorial : ℝ) *
      ∫ x : Fin m → ℝ, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => volume)
    0 ≤ D ∧ D ≤ Real.exp (-(∫ x, K x x)) ∧ 1 - D ≤ ∫ x, K x x := by
  intro K D
  let a := 2 * Real.sqrt n
  let d := edgeScale n
  let f (i : Fin n) (x : ℝ) := Real.sqrt d * PathLaws.hermiteMode i (a + d * x)
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hf (i : Fin n) : Measurable (f i) := by
    unfold f PathLaws.hermiteMode gaussianPDFReal
    fun_prop
  -- The square root of the spatial Jacobian preserves orthonormality.
  have horth (i j : Fin n) : Integrable (fun x => f i x * f j x) ∧
      (∫ x, f i x * f j x) = if i = j then 1 else 0 := by
    let g (z : ℝ) := PathLaws.hermiteMode i z * PathLaws.hermiteMode j z
    have hi : Integrable g := (PathLaws.hermiteMode_orthonormal i j).1
    have ha : Integrable (fun z => g (a + z)) :=
      (measurePreserving_add_left volume a).integrable_comp_of_integrable hi
    have hmul (x : ℝ) : f i x * f j x = d * g (a + d * x) := by
      dsimp only [f, g]
      calc
        _ = (Real.sqrt d)^2 * (PathLaws.hermiteMode i (a + d * x) *
            PathLaws.hermiteMode j (a + d * x)) := by ring
        _ = _ := by rw [Real.sq_sqrt hd.le]
    simp_rw [hmul]
    refine ⟨(ha.comp_mul_left' hd.ne').const_mul _, ?_⟩
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun z => g (a + z)) d,
      abs_of_pos (inv_pos.mpr hd), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul,
      integral_add_left_eq_self]
    simpa only [g, Fin.val_inj] using (PathLaws.hermiteMode_orthonormal i j).2
  have hkernel (x y : ℝ) : edgeHermite n x y = ∑ i, f i x * f i y := by
    simp only [PathLaws.hermiteOccupied, mul_zero, Real.exp_zero, one_mul, ←
      Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change d * (_ * _) = (Real.sqrt d * _) * (Real.sqrt d * _)
    calc
      _ = (Real.sqrt d)^2 * (PathLaws.hermiteMode i (a + d * x) *
          PathLaws.hermiteMode i (a + d * y)) := by rw [Real.sq_sqrt hd.le]
      _ = _ := by ring
  simp only [K, D, hkernel]
  exact finite_weighted_projection_trace_bounds volume f hf horth w hw hwn hw₁

private theorem tendsto_edgeHermite (x y : ℝ) :
    Tendsto (fun n => edgeHermite n x y) atTop (𝓝 (PathLaws.physicalAirySpectralKernel 0 x y)) := by
  have h := (PathLaws.tendsto_hermiteOccupied_edge x y 0 (fun _ => x) (fun _ => y) (fun _ => 0)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds).2.2
  simpa only [zero_mul, mul_zero, Real.exp_zero, mul_one, one_mul,
    PathLaws.physicalAirySpectralKernel, PathLaws.physicalAiryProfile, lt_self_iff_false,
    ite_false, integral_Ici_eq_integral_Ioi]
    using h

open Classical in
/-- Weighted Hermite projections on a ray give the cutoff bounds in the trace
argument in the approved weighted-trace plan, using
`PathLaws.tendsto_hermiteOccupied_edge` and
`PathLaws.DL.brownian_same_time_uniform_bound`. -/
theorem weighted_airy_ray_trace_bounds (R : ℝ) (hR : 0 ≤ R)
    (w : ℝ → ℝ) (hw : Measurable w) (hwn : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    let W := (Ici (-R)).indicator w
    let K (x y : ℝ) := Real.sqrt (W x) * PathLaws.physicalAirySpectralKernel 0 x y * Real.sqrt (W y)
    let a (m : ℕ) := (-1 : ℝ)^m / (m.factorial : ℝ) *
      ∫ x : Fin m → ℝ, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => volume)
    let D := ∑' m : ℕ, a m
    (∀ m, Integrable (fun x : Fin m → ℝ => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => volume)) ∧ Summable (fun m => |a m|) ∧
    Integrable (fun x => K x x) ∧ 0 ≤ D ∧ D ≤ Real.exp (-(∫ x, K x x)) ∧
    1 - D ≤ ∫ x, K x x := by
  intro W K a D
  let Kₙ (n : ℕ) (x y : ℝ) := Real.sqrt (W x) * edgeHermite n x y * Real.sqrt (W y)
  have hW : Measurable W := hw.indicator measurableSet_Ici
  have hWn (x : ℝ) : 0 ≤ W x := indicator_nonneg (fun x _ => hwn x) x
  have hW₁ (x : ℝ) : W x ≤ 1 :=
    (indicator_le' (s := Ici (-R)) (g := fun _ => (1 : ℝ)) (fun x _ => hw₁ x)
      (fun _ _ => zero_le_one)) x
  have hsqrt : Measurable (fun x => Real.sqrt (W x)) := Real.continuous_sqrt.measurable.comp hW
  have hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2) :=
    ((hsqrt.comp measurable_fst).mul
      (PathLaws.measurable_physicalAiry_entry (d := fun _ : ℝ × ℝ => 0)
        measurable_const measurable_fst measurable_snd)).mul
        (hsqrt.comp measurable_snd)
  have hKₙ (n : ℕ) : Measurable (fun p : ℝ × ℝ => Kₙ n p.1 p.2) :=
    ((hsqrt.comp measurable_fst).mul (measurable_edgeHermite n)).mul (hsqrt.comp measurable_snd)
  obtain ⟨C, c, hC, hc, _, hHermite⟩ := PathLaws.DL.brownian_same_time_uniform_bound 0 R hR
  let g (x : ℝ) := if x ∈ Ici (-R) then Real.exp (-c * x) else Real.exp x
  have hgm : Measurable g :=
    Measurable.ite measurableSet_Ici (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)) Real.continuous_exp.measurable
  have hgp (x : ℝ) : 0 < g x := by
    by_cases hx : x ∈ Ici (-R) <;> simp only [g, hx, ite_true, ite_false, Real.exp_pos]
  have hgi : Integrable (fun x => g x ^ 2) := by
    have hp : IntegrableOn (fun x => g x ^ 2) (Ici (-R)) := by
      refine ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (a := -2 * c) (by linarith only [hc]) (-R))).congr_fun
          (fun x hx => ?_) measurableSet_Ici
      simp only [g, hx, ite_true, ← Real.exp_nat_mul, Nat.cast_ofNat]
      congr 1
      ring
    have hn : IntegrableOn (fun x => g x ^ 2) (Iio (-R)) := by
      refine ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) (-R)).mono_set
        Iio_subset_Iic_self).congr_fun (fun x hx => ?_) measurableSet_Iio
      have hx' : x ∉ Ici (-R) := not_le.mpr hx
      simp only [g, hx', ite_false, ← Real.exp_nat_mul, Nat.cast_ofNat]
    simpa only [Iio_union_Ici, integrableOn_univ] using hn.union hp
  -- The uniform edge bound dominates every weighted entry on the ray.
  have hb : ∀ᶠ n in atTop, ∀ x y, |Kₙ n x y| ≤ C * g x * g y := by
    filter_upwards [hHermite] with n hn x y
    by_cases hx : x ∈ Ici (-R)
    · by_cases hy : y ∈ Ici (-R)
      · have hE : |edgeHermite n x y| ≤ C * Real.exp (-c * (x + y)) := by
          simpa [PathLaws.hermiteExtendedFiniteKernel_nonpos _ _ _ _
            (show (0 : ℝ) ≤ 0 from le_rfl)] using (hn 0 x y (by simp) hx hy).2
        have hwroot (z : ℝ) : Real.sqrt (W z) ≤ 1 := Real.sqrt_le_one.mpr (hW₁ z)
        rw [show Kₙ n x y = Real.sqrt (W x) * edgeHermite n x y * Real.sqrt (W y) from rfl,
          abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        calc
          _ ≤ |edgeHermite n x y| * Real.sqrt (W y) :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hwroot x))
              (Real.sqrt_nonneg _)
          _ ≤ |edgeHermite n x y| := mul_le_of_le_one_right (abs_nonneg _) (hwroot y)
          _ ≤ _ := by simpa only [g, hx, hy, ite_true, mul_add, Real.exp_add, mul_assoc] using hE
      · simp only [Kₙ, W, indicator_of_notMem hy, Real.sqrt_zero, mul_zero, abs_zero]
        positivity
    · simp only [Kₙ, W, indicator_of_notMem hx, Real.sqrt_zero, zero_mul, abs_zero]
      positivity
  have hl (x y : ℝ) : Tendsto (fun n => Kₙ n x y) atTop (𝓝 (K x y)) :=
    ((tendsto_edgeHermite x y).const_mul (Real.sqrt (W x))).mul_const (Real.sqrt (W y))
  have hfin : ∀ᶠ n in atTop,
      let Dₙ := ∑' m : ℕ, (-1 : ℝ)^m / (m.factorial : ℝ) *
        ∫ x : Fin m → ℝ, (Matrix.of fun i j => Kₙ n (x i) (x j)).det ∂(Measure.pi fun _ => volume)
      0 ≤ Dₙ ∧ Dₙ ≤ Real.exp (-(∫ x, Kₙ n x x)) ∧
        1 - Dₙ ≤ ∫ x, Kₙ n x x := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact edge_hermite_trace_bounds n hn W hW hWn hW₁
  exact weighted_projection_trace_bounds_of_tendsto volume Kₙ K hKₙ hK g hgp hgm hgi C hC.le hb hl hfin

end KPZErgodicity.GridTail
