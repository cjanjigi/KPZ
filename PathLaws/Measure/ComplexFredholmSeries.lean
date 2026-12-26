module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PathLaws.LastPassage.BrownianFredholmConvergence
import PathLaws.Measure.ComplexFredholmSeriesAux
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Topology Matrix ComplexOrder

namespace KPZErgodicity.GridTail

noncomputable section

/-- The integrand in the degree-`m` coefficient of BCF `eqFredholm`. -/
def fredholmIntegrand {X : Type*} (K : X → X → ℂ) (m : ℕ) (x : Fin m → X) : ℂ :=
  (Matrix.of fun i j => K (x i) (x j)).det

/-- The integrability and absolute summability in BCF `eqFredholm`. A minus
determinant is represented by passing the negated kernel. -/
structure FredholmSeries {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℂ) : Prop where
  integrable (m : ℕ) : Integrable (fredholmIntegrand K m) (Measure.pi fun _ => μ)
  summable : Summable fun m : ℕ =>
    ‖(m.factorial : ℂ)⁻¹ * ∫ x, fredholmIntegrand K m x ∂(Measure.pi fun _ => μ)‖

/-- The guarded Fredholm determinant `det(I + K)` of BCF `eqFredholm`. -/
def fredholmDet {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℂ)
    (_h : FredholmSeries μ K) : ℂ :=
  ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * ∫ x, fredholmIntegrand K m x ∂(Measure.pi fun _ => μ)

private theorem norm_det_le_of_norm_entries_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ ≤ (Real.sqrt m) ^ m := by
  cases m with
  | zero => simp
  | succ n =>
    -- Apply the Gram spectrum argument in `PathLaws.sq_det_le_pow_of_abs_entries_le`.
    let G := Aᴴ * A
    have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    let z := hG.isHermitian.eigenvalues
    have hz : ∀ i, 0 ≤ z i := hG.eigenvalues_nonneg
    have hdet : ‖A.det‖ ^ 2 = ∏ i, z i := by
      have h : G.det = ∏ i, (z i : ℂ) := hG.isHermitian.det_eq_prod_eigenvalues
      rw [show G.det = A.det * (starRingEnd ℂ) A.det by
        simp [G, Matrix.det_mul, mul_comm],
        Complex.mul_conj', ← Complex.ofReal_prod, ← Complex.ofReal_pow] at h
      exact Complex.ofReal_injective h
    have htrace : ∑ i, z i ≤ (n + 1 : ℝ) ^ 2 := by
      have h : G.trace = ∑ i, (z i : ℂ) := hG.isHermitian.trace_eq_sum_eigenvalues
      rw [← Complex.ofReal_sum] at h
      rw [← Complex.ofReal_re (∑ i, z i), ← h]
      unfold G
      have hnorm (w : ℂ) : star w * w = (‖w‖ ^ 2 : ℝ) := by
        rw [mul_comm]
        simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' w
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        hnorm, ← Complex.ofReal_sum, Complex.ofReal_re]
      calc
        _ ≤ ∑ _i : Fin (n+1), ∑ _j : Fin (n+1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hA j i) 2
        _ = (n + 1 : ℝ) ^ 2 := by simp [pow_two, mul_add]
    have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin (n+1) => 1) z
      (by simp) (by simp; positivity) (fun i _ => hz i)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hmean : (∏ i, z i) ^ ((n + 1 : ℝ)⁻¹) ≤ n + 1 := by
      refine (show (∏ i, z i) ^ ((n + 1 : ℝ)⁻¹) ≤ (∑ i, z i) / (n + 1) by
        simpa [div_eq_mul_inv, mul_comm] using ham).trans ((div_le_iff₀ hn).2 ?_)
      simpa only [pow_two] using htrace
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hz i) _) hmean (n+1)
    rw [← Real.rpow_mul_natCast (Finset.prod_nonneg fun i _ => hz i)] at hpow
    have hsq : ‖A.det‖ ^ 2 ≤ (n + 1 : ℝ) ^ (n+1) := by
      simpa [← hdet, hn.ne'] using hpow
    apply le_of_not_gt
    intro h
    have hlt := pow_lt_pow_left₀ h (by positivity) (show 2 ≠ 0 by decide)
    rw [← pow_mul, mul_comm (n+1) 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_succ] at hlt
    exact (not_lt_of_ge hsq) hlt

private theorem norm_fredholmIntegrand_le {X : Type*} (K : X → X → ℂ) (g : X → ℝ)
    (m : ℕ) (x : Fin m → X) (hbound : ∀ i j, ‖K (x i) (x j)‖ ≤ g (x i)) :
    ‖fredholmIntegrand K m x‖ ≤ (Real.sqrt m) ^ m * ∏ i, g (x i) := by
  -- Remove a zero row, or factor the positive row weights from the determinant.
  have hg (i : Fin m) : 0 ≤ g (x i) := (norm_nonneg _).trans (hbound i i)
  by_cases hz : ∃ i, g (x i) = 0
  · obtain ⟨i, hi⟩ := hz
    have hd : fredholmIntegrand K m x = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i fun j => norm_le_zero_iff.mp (hi ▸ hbound i j)
    rw [hd, norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hg j)
  · have hp (i : Fin m) : 0 < g (x i) := lt_of_le_of_ne (hg i) (fun h => hz ⟨i, h.symm⟩)
    let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => K (x i) (x j) / (g (x i) : ℂ)
    have hA (i j : Fin m) : ‖A i j‖ ≤ 1 := by
      change ‖K (x i) (x j) / (g (x i) : ℂ)‖ ≤ 1
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hg i), div_le_iff₀ (hp i), one_mul]
      exact hbound i j
    have hM : (Matrix.of fun i j => K (x i) (x j)) =
        Matrix.diagonal (fun i => (g (x i) : ℂ)) * A := by
      ext i j
      rw [Matrix.diagonal_mul]
      change K (x i) (x j) = (g (x i) : ℂ) * (K (x i) (x j) / (g (x i) : ℂ))
      field_simp [(hp i).ne']
    rw [fredholmIntegrand, hM, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod]
    simp_rw [Complex.norm_real, Real.norm_of_nonneg (hg _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_det_le_of_norm_entries_le_one A hA)
      (Finset.prod_nonneg fun i _ => hg i)

private theorem measurable_fredholmIntegrand {X : Type*} [MeasurableSpace X]
    (K : X → X → ℂ) (hK : Measurable (fun p : X × X => K p.1 p.2)) (m : ℕ) :
    Measurable (fredholmIntegrand K m) := by
  apply continuous_id.matrix_det.measurable.comp
  refine Measurable.of_eval_matrix _ fun i j => ?_
  change Measurable (fun x : Fin m → X => K (x i) (x j))
  exact hK.comp (show Measurable (fun x : Fin m → X => (x i, x j)) from
    (measurable_pi_apply i).prodMk (measurable_pi_apply j))

private theorem row_envelope_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (g : X → ℝ) (hg : Integrable g μ)
    (hgn : ∀ x, 0 ≤ g x) (m : ℕ) :
    Integrable (fun x : Fin m → X => (Real.sqrt m)^m * ∏ i, g (x i))
        (Measure.pi fun _ => μ) ∧
      (∫ x : Fin m → X, (Real.sqrt m)^m * ∏ i, g (x i) ∂(Measure.pi fun _ => μ)) =
        (Real.sqrt m * ∫ x, g x ∂μ) ^ m := by
  -- The existing product integral applies with square weight equal to the row envelope.
  have hw : Integrable (fun x => (Real.sqrt (g x)) ^ 2) μ := by
    simpa only [Real.sq_sqrt (hgn _)] using hg
  simpa only [Real.sq_sqrt (hgn _), mul_one, mul_pow] using
    PathLaws.integrable_fredholm_separable_envelope μ (fun x => Real.sqrt (g x)) hw m 1

private theorem row_coefficient_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℂ) (g : X → ℝ)
    (hg : Integrable g μ) (hgn : ∀ x, 0 ≤ g x) (m : ℕ)
    (hK : AEStronglyMeasurable (fredholmIntegrand K m) (Measure.pi fun _ => μ))
    (hbound : ∀ᵐ x : Fin m → X ∂(Measure.pi fun _ => μ), ∀ i j, ‖K (x i) (x j)‖ ≤ g (x i)) :
    Integrable (fredholmIntegrand K m) (Measure.pi fun _ => μ) ∧
      ‖(m.factorial : ℂ)⁻¹ * ∫ x, fredholmIntegrand K m x ∂(Measure.pi fun _ => μ)‖ ≤
        (Real.sqrt m * ∫ x, g x ∂μ)^m / m.factorial := by
  have he := row_envelope_integral μ g hg hgn m
  have hb := hbound.mono (norm_fredholmIntegrand_le K g m)
  refine ⟨he.1.mono' hK hb, ?_⟩
  have hi := norm_integral_le_of_norm_le he.1 hb
  rw [he.2] at hi
  rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

/-- BCF `exponentialdecaycutoff`, with an integrable row envelope in the
parameter measure. The kernel includes the tangent of any contour pullback. -/
theorem fredholm_series_of_row_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℂ)
    (hK : Measurable (fun p : X × X => K p.1 p.2)) (g : X → ℝ) (hg : Integrable g μ)
    (hbound : ∀ x y, ‖K x y‖ ≤ g x) : FredholmSeries μ K := by
  have hgn (x : X) : 0 ≤ g x := (norm_nonneg _).trans (hbound x x)
  have hcoeff m := row_coefficient_le μ K g hg hgn m
    (measurable_fredholmIntegrand K hK m).aestronglyMeasurable
    (Eventually.of_forall fun x i j => hbound (x i) (x j))
  -- The integrated Hadamard majorants form a summable sequence.
  refine ⟨fun m => (hcoeff m).1, ?_⟩
  apply (PathLaws.summable_fredholm_hadamard _ (integral_nonneg hgn)).of_nonneg_of_le
    (fun m => norm_nonneg _)
  exact fun m => (hcoeff m).2

/-- BCF `uniformptconvergence` and `exponentialdecaycutoff`: on a finite contour,
uniform convergence supplies one eventual bound `C + η` for every contour pair.
In pulled-back coordinates the envelope also includes the tangent factor. This
common integrable row envelope gives convergence on a fixed parameter space for
sequences and for the one-sided real limit in BCF. -/
theorem tendsto_fredholm_det_of_row_bound {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated]
    (Kᵢ : ι → X → X → ℂ) (K : X → X → ℂ)
    (hKᵢ : ∀ i, Measurable (fun p : X × X => Kᵢ i p.1 p.2))
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (g : X → ℝ) (hg : Integrable g μ) (hbound : ∀ i x y, ‖Kᵢ i x y‖ ≤ g x)
    (hlim : ∀ x y, Tendsto (fun i => Kᵢ i x y) l (𝓝 (K x y))) :
    ∃ (hᵢ : ∀ i, FredholmSeries μ (Kᵢ i)) (h : FredholmSeries μ K),
      Tendsto (fun i => fredholmDet μ (Kᵢ i) (hᵢ i)) l (𝓝 (fredholmDet μ K h)) := by
  have hKb (x y : X) : ‖K x y‖ ≤ g x :=
    le_of_tendsto (hlim x y).norm (Eventually.of_forall fun i => hbound i x y)
  have hgn (x : X) : 0 ≤ g x := (norm_nonneg _).trans (hKb x x)
  refine ⟨fun i => fredholm_series_of_row_bound μ _ (hKᵢ i) g hg (hbound i),
    fredholm_series_of_row_bound μ K hK g hg hKb, ?_⟩
  unfold fredholmDet
  -- Apply dominated convergence to the series of integrated coefficients.
  apply tendsto_tsum_of_dominated_convergence
    (PathLaws.summable_fredholm_hadamard _ (integral_nonneg hgn))
  · intro m
    apply Tendsto.const_mul
    -- For each coefficient, apply dominated convergence on the finite product space.
    apply tendsto_integral_filter_of_dominated_convergence (μ := Measure.pi fun _ : Fin m => μ)
      (fun x : Fin m → X => (Real.sqrt m)^m * ∏ j, g (x j))
    · exact Eventually.of_forall fun i =>
        (measurable_fredholmIntegrand _ (hKᵢ i) m).aestronglyMeasurable
    · exact Eventually.of_forall fun i => Eventually.of_forall fun x =>
        norm_fredholmIntegrand_le _ g m x fun j k => hbound i (x j) (x k)
    · exact (row_envelope_integral μ g hg hgn m).1
    · apply Eventually.of_forall
      intro x
      apply (continuous_id.matrix_det.continuousAt.tendsto).comp
      exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => hlim (x j) (x k)
  · exact Eventually.of_forall fun i m =>
      (row_coefficient_le μ (Kᵢ i) g hg hgn m
        (measurable_fredholmIntegrand _ (hKᵢ i) m).aestronglyMeasurable
        (Eventually.of_forall fun x j k => hbound i (x j) (x k))).2

/-- BCF `exponentialdecaycutoff`: the determinants on the restricted volume
measures converge to the determinant on the complete real parameter space. -/
theorem tendsto_fredholm_det_restrict_Icc (K : ℝ → ℝ → ℂ)
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2)) (g : ℝ → ℝ)
    (hg : Integrable g) (hbound : ∀ x y, ‖K x y‖ ≤ g x) :
    ∃ (hR : ∀ R : ℝ, FredholmSeries (volume.restrict (Icc (-R) R)) K)
      (h : FredholmSeries volume K),
      Tendsto (fun R : ℝ => fredholmDet (volume.restrict (Icc (-R) R)) K (hR R))
        atTop (𝓝 (fredholmDet volume K h)) := by
  classical
  -- The projected kernel vanishes in each row outside the cutoff.
  let Kᵣ (R : ℝ) (x y : ℝ) := (Icc (-R) R).indicator (fun x => K x y) x
  have hKm (R : ℝ) : Measurable (fun p : ℝ × ℝ => Kᵣ R p.1 p.2) :=
    hK.indicator (measurableSet_Icc.preimage measurable_fst)
  have hKb (R x y : ℝ) : ‖Kᵣ R x y‖ ≤ g x := by
    by_cases hx : x ∈ Icc (-R) R
    · simpa only [Kᵣ, indicator_of_mem hx] using hbound x y
    · simpa only [Kᵣ, indicator_of_notMem hx, norm_zero] using
        (norm_nonneg _).trans (hbound x x)
  have hlim (x y : ℝ) : Tendsto (fun R => Kᵣ R x y) atTop (𝓝 (K x y)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max (-x) x)] with R hR
    have hx : x ∈ Icc (-R) R :=
      ⟨neg_le.mp ((le_max_left _ _).trans hR), (le_max_right _ _).trans hR⟩
    exact (indicator_of_mem hx (fun z => K z y)).symm
  obtain ⟨hᵣ, h, ht⟩ :=
    tendsto_fredholm_det_of_row_bound volume atTop Kᵣ K hKm hK g hg hKb hlim
  let hR := fun R => fredholm_series_of_row_bound (volume.restrict (Icc (-R) R)) K
    hK g hg.integrableOn hbound
  refine ⟨hR, h, ht.congr' (Eventually.of_forall fun R => ?_)⟩
  -- Projecting rows gives the same coefficient as restricting every coordinate measure.
  unfold fredholmDet
  congr 1
  funext m
  congr 1
  rw [← Measure.restrict_pi_pi, ← integral_indicator (MeasurableSet.univ_pi fun _ =>
    measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ univ.pi (fun _ : Fin m => Icc (-R) R)
  · simp only [indicator_of_mem hx, fredholmIntegrand, Kᵣ,
      indicator_of_mem (mem_univ_pi.mp hx _)]
  · have hi : ∃ i, x i ∉ Icc (-R) R := by
      simpa only [mem_univ_pi, not_forall] using hx
    obtain ⟨i, hi⟩ := hi
    rw [indicator_of_notMem hx]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => indicator_of_notMem hi (fun z => K z (x j))

/-- The determinant integrand for the two factors in BCF
`PFLemKPZreformuation`. -/
def fredholmFactorProduct {X Y : Type*} (A : X → Y → ℂ) (B : Y → X → ℂ)
    (m : ℕ) (p : (Fin m → X) × (Fin m → Y)) : ℂ :=
  (Matrix.of fun i j => A (p.1 i) (p.2 j)).det *
    (Matrix.of fun i j => B (p.2 i) (p.1 j)).det

/-- The normalized contour pullback in BCF `eqFredholm`. The determinant
includes one tangent factor per integration coordinate. -/
def contourFredholmKernel (K : ℂ → ℂ → ℂ) (γ : ℝ → ℂ) (x y : ℝ) : ℂ :=
  K (γ x) (γ y) * deriv γ x / (2 * Real.pi * Complex.I)

section

local notation "ε" σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem sum_perm_cross {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (τ : Equiv.Perm (Fin m)) :
    (∑ σ : Equiv.Perm (Fin m), (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) = M.det := by
  classical
  -- Replace σ by σ * τ, then reindex the product by τ.
  calc
    _ = ∑ σ : Equiv.Perm (Fin m), (ε (σ * τ) * ε τ) * ∏ i, M ((σ * τ) i) (τ i) :=
      (Equiv.sum_comp (Equiv.mulRight τ) _).symm
    _ = M.det := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsign : ε (σ * τ) * ε τ = ε σ := by
        rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc,
          ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one, mul_one]
      rw [hsign]
      congr 1
      exact Equiv.prod_comp τ (fun i => M (σ i) i)

private theorem integral_det_mul_eq_factorial_det {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] {m : ℕ} (f g : Fin m → Y → ℂ)
    (hfg : ∀ i j, Integrable (fun y => f i y * g j y) ν) :
    let d := fun y : Fin m → Y =>
      (Matrix.of fun i j => f i (y j)).det * (Matrix.of fun i j => g j (y i)).det
    let νm := Measure.pi (fun _ : Fin m => ν)
    Integrable d νm ∧
      (∫ y, d y ∂νm) = (m.factorial : ℂ) * (Matrix.of fun i j => ∫ y, f i y * g j y ∂ν).det := by
  classical
  dsimp only
  -- Use the Leibniz expansion from `PathLaws.det_integral_mul_eq_integral_det_mul` over ℂ.
  let T (τ σ : Equiv.Perm (Fin m)) (y : Fin m → Y) :=
    (ε σ * ε τ) * ∏ i, f (σ i) (y i) * g (τ i) (y i)
  have hT (τ σ : Equiv.Perm (Fin m)) :
      Integrable (T τ σ) (Measure.pi fun _ => ν) :=
    (Integrable.fintype_prod (fun i => hfg (σ i) (τ i))).const_mul _
  have hexpand (y : Fin m → Y) :
      (Matrix.of fun i j => f i (y j)).det * (Matrix.of fun i j => g j (y i)).det =
        ∑ τ, ∑ σ, T τ σ y := by
    rw [← Matrix.det_transpose (Matrix.of fun i j => g j (y i)), Matrix.det_apply',
      Matrix.det_apply', Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
    simp only [T, Matrix.of_apply, Matrix.transpose_apply, Finset.prod_mul_distrib]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hexpand]
    exact integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun σ _ => hT τ σ
  -- Fubini turns each product integral into the product of cross integrals.
  have hTint (τ σ : Equiv.Perm (Fin m)) :
      (∫ y, T τ σ y ∂(Measure.pi fun _ => ν)) =
        (ε σ * ε τ) * ∏ i, ∫ y, f (σ i) y * g (τ i) y ∂ν := by
    dsimp only [T]
    rw [integral_const_mul]
    exact congrArg ((ε σ * ε τ) * ·)
      (integral_fintype_prod_eq_prod (fun i y => f (σ i) y * g (τ i) y))
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun τ _ => integrable_finsetSum _ fun σ _ => hT τ σ)]
  simp_rw [integral_finsetSum _ (fun σ _ => hT _ σ), hTint]
  -- Each inner permutation sum gives the same determinant.
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => ∫ y, f i y * g j y ∂ν
  change (∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
    (ε σ * ε τ) * ∏ i, M (σ i) (τ i)) = _
  simp_rw [sum_perm_cross M]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl

end

/-- BCF `PFLemKPZreformuation`: the cross integrals give Andréief's identity
on each section of the two determinants, in the complex form of
`PathLaws.det_integral_mul_eq_integral_det_mul`. Absolute integrability allows Fubini
to exchange the factors in the Fredholm coefficient. -/
theorem fredholm_coefficient_factor_exchange {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν]
    (A : X → Y → ℂ) (B : Y → X → ℂ) (m : ℕ)
    (hA : Measurable (fun p : X × Y => A p.1 p.2))
    (hB : Measurable (fun p : Y × X => B p.1 p.2))
    (hAB : ∀ x x', Integrable (fun y => A x y * B y x') ν)
    (hBA : ∀ y y', Integrable (fun x => B y x * A x y') μ)
    (hprod : Integrable (fredholmFactorProduct A B m)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν))) :
    let AB := fun x x' => ∫ y, A x y * B y x' ∂ν
    let BA := fun y y' => ∫ x, B y x * A x y' ∂μ
    Integrable (fredholmIntegrand AB m) (Measure.pi fun _ => μ) ∧
    Integrable (fredholmIntegrand BA m) (Measure.pi fun _ => ν) ∧
    (∫ x, fredholmIntegrand AB m x ∂(Measure.pi fun _ => μ)) =
      ∫ y, fredholmIntegrand BA m y ∂(Measure.pi fun _ => ν) := by
  let μm := Measure.pi (fun _ : Fin m => μ)
  let νm := Measure.pi (fun _ : Fin m => ν)
  let D := fredholmFactorProduct A B m
  let AB := fun x x' => ∫ y, A x y * B y x' ∂ν
  let BA := fun y y' => ∫ x, B y x * A x y' ∂μ
  change Integrable (fredholmIntegrand AB m) μm ∧ Integrable (fredholmIntegrand BA m) νm ∧ _
  -- Identify the two iterated integrands by applying Andréief to the fixed coordinates.
  have hDY (x : Fin m → X) :
      (∫ y, D (x, y) ∂νm) = (m.factorial : ℂ) * fredholmIntegrand AB m x :=
    (integral_det_mul_eq_factorial_det ν (fun i y => A (x i) y) (fun j y => B y (x j))
      (fun i j => hAB (x i) (x j))).2
  have hDX (y : Fin m → Y) :
      (∫ x, D (x, y) ∂μm) = (m.factorial : ℂ) * fredholmIntegrand BA m y := by
    have hswap (x : Fin m → X) : D (x, y) =
        (Matrix.of fun i j => B (y i) (x j)).det * (Matrix.of fun i j => A (x i) (y j)).det :=
      mul_comm _ _
    simp_rw [hswap]
    exact (integral_det_mul_eq_factorial_det μ (fun i x => B (y i) x) (fun j x => A x (y j))
      (fun i j => hBA (y i) (y j))).2
  -- Measurability of the cross integrals follows from measurable parameter integration.
  have hABm : Measurable (fun p : X × X => AB p.1 p.2) := by
    have hm : Measurable (fun p : (X × X) × Y => A p.1.1 p.2 * B p.2 p.1.2) :=
      (hA.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hB.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hBAm : Measurable (fun p : Y × Y => BA p.1 p.2) := by
    have hm : Measurable (fun p : (Y × Y) × X => B p.1.1 p.2 * A p.2 p.1.2) :=
      (hB.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hA.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnorm : ‖(m.factorial : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  -- The norms of the two section integrals are bounded by the section integrals of norms.
  refine ⟨?_, ?_, ?_⟩
  · apply (hprod.integral_norm_prod_left.const_mul ‖(m.factorial : ℂ)‖⁻¹).mono'
      (measurable_fredholmIntegrand AB hABm m).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    have h := norm_integral_le_integral_norm (f := fun y => D (x, y)) (μ := νm)
    rw [hDY, norm_mul] at h
    rwa [← div_eq_inv_mul, le_div_iff₀' (lt_of_le_of_ne (norm_nonneg _) hnorm.symm)]
  · apply (hprod.integral_norm_prod_right.const_mul ‖(m.factorial : ℂ)‖⁻¹).mono'
      (measurable_fredholmIntegrand BA hBAm m).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    have h := norm_integral_le_integral_norm (f := fun x => D (x, y)) (μ := μm)
    rw [hDX, norm_mul] at h
    rwa [← div_eq_inv_mul, le_div_iff₀' (lt_of_le_of_ne (norm_nonneg _) hnorm.symm)]
  · -- Both coefficients equal the product-space integral divided by the same factorial.
    have h : (∫ x, ∫ y, D (x, y) ∂νm ∂μm) = ∫ y, ∫ x, D (x, y) ∂μm ∂νm :=
      (integral_prod D hprod).symm.trans (integral_prod_symm D hprod)
    simp_rw [hDY, hDX, integral_const_mul] at h
    exact mul_left_cancel₀ hn h

private theorem analyticOnNhd_fredholmIntegrand (K : ℂ → ℂ → ℂ) {U : Set ℂ}
    (hK : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U)) (m : ℕ) :
    AnalyticOnNhd ℂ (fredholmIntegrand K m) (univ.pi fun _ => U) := by
  intro z hz
  have hentry (i j : Fin m) : AnalyticAt ℂ (fun x : Fin m → ℂ => K (x i) (x j)) z :=
    (hK (z i, z j) ⟨mem_univ_pi.mp hz i, mem_univ_pi.mp hz j⟩).comp₂
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt z)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).analyticAt z)
  change AnalyticAt ℂ (fun x => fredholmIntegrand K m x) z
  simp only [fredholmIntegrand, Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hentry (σ i) i)

private theorem contour_fredholmIntegrand_eq (K : ℂ → ℂ → ℂ) (γ : ℝ → ℂ) (m : ℕ)
    (x : Fin m → ℝ) :
    fredholmIntegrand (contourFredholmKernel K γ) m x =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹)^m *
        (fredholmIntegrand K m (fun i => γ (x i)) * ∏ i, deriv γ (x i)) := by
  -- Factor one oriented tangent and one normalization per matrix row.
  let c : ℂ := 2 * Real.pi * Complex.I
  have hmat : (Matrix.of fun i j => contourFredholmKernel K γ (x i) (x j)) =
      Matrix.diagonal (fun i => c⁻¹ * deriv γ (x i)) *
        (Matrix.of fun i j => K (γ (x i)) (γ (x j))) := by
    ext i j
    rw [Matrix.diagonal_mul]
    change K (γ (x i)) (γ (x j)) * deriv γ (x i) / c = _
    rw [Matrix.of_apply, div_eq_mul_inv]
    ring
  rw [fredholmIntegrand, hmat, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change c⁻¹^m * (∏ i, deriv γ (x i)) * fredholmIntegrand K m _ = _
  ring

private theorem fredholmSeries_contour (K : ℂ → ℂ → ℂ) (γ : ℝ → ℂ)
    (hc : ContinuousOn γ (Icc 0 1)) (hd : IntegrableOn (deriv γ) (Icc 0 1))
    (hK : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => K p.1 p.2)
      ((γ '' Icc 0 1) ×ˢ (γ '' Icc 0 1))) :
    FredholmSeries (volume.restrict (Icc 0 1)) (contourFredholmKernel K γ) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let C := γ '' Icc 0 1
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn hc
  obtain ⟨M, hM⟩ := (hC.prod hC).exists_bound_of_continuousOn hK.continuousOn
  let g (x : ℝ) := max M 0 * ‖deriv γ x‖ * ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖
  have hg : Integrable g μ := (hd.norm.const_mul _).mul_const _
  have hgn (x : ℝ) : 0 ≤ g x := by dsimp [g]; positivity
  have hi (m : ℕ) : Integrable (fredholmIntegrand (contourFredholmKernel K γ) m)
      (Measure.pi fun _ => μ) := by
    change Integrable (fun x => fredholmIntegrand (contourFredholmKernel K γ) m x) _
    simp_rw [contour_fredholmIntegrand_eq]
    exact (integrable_contour_product (fun _ : Fin m => γ) (fun _ => hc)
      (fun _ x hx => mem_image_of_mem _ hx) (fun _ => hd) _
      (analyticOnNhd_fredholmIntegrand K hK m).continuousOn).const_mul _
  -- The integrable tangent times a compact kernel bound is a row envelope.
  have hcoeff m := row_coefficient_le μ (contourFredholmKernel K γ) g hg hgn m
    (hi m).aestronglyMeasurable
    (show ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ => μ), ∀ i j,
        ‖contourFredholmKernel K γ (x i) (x j)‖ ≤ g (x i) from by
      have he : ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ => μ), ∀ i, x i ∈ Icc (0 : ℝ) 1 :=
        eventually_all.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually
          (ae_restrict_mem measurableSet_Icc)
      filter_upwards [he] with x hx i j
      rw [contourFredholmKernel, div_eq_mul_inv, norm_mul, norm_mul]
      have hij := hM (γ (x i), γ (x j)) ⟨mem_image_of_mem _ (hx i), mem_image_of_mem _ (hx j)⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hij.trans (le_max_left _ _)) (norm_nonneg _)) (norm_nonneg _))
  exact ⟨hi, (PathLaws.summable_fredholm_hadamard _ (integral_nonneg hgn)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun m => (hcoeff m).2)⟩

/-- BCF `TWprop1` cites `TW08b`, Proposition 1, for invariance under
closed contour deformation. The Lean derivation supplies local disc primitives,
straight connectors, and coordinate replacement; coefficient equality then
gives equality of the Fredholm determinants. -/
theorem fredholm_det_closed_contour_deformation (K : ℂ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (hγ : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hclosed : ∀ t ∈ Icc (0 : ℝ) 1, γ t 0 = γ t 1)
    (hsmooth : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (m : ℕ) (a : Fin (m + 2) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last (m + 1)) = 1 ∧
        ∀ i : Fin (m + 1), ContDiffOn ℝ 1 (γ t) (Icc (a i.castSucc) (a i.succ)))
    (hanalytic : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ => K p.1 p.2)
        ((γ t '' Icc 0 1) ×ˢ (γ t '' Icc 0 1))) :
    let μ : Measure ℝ := volume.restrict (Icc 0 1)
    ∃ h : ∀ t : Icc (0 : ℝ) 1, FredholmSeries μ (contourFredholmKernel K (γ t.1)),
      ∀ t : Icc (0 : ℝ) 1,
        fredholmDet μ (contourFredholmKernel K (γ t.1)) (h t) =
          fredholmDet μ (contourFredholmKernel K (γ 0)) (h ⟨0, by simp⟩) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let I := Icc (0 : ℝ) 1
  have hc (t : I) : ContinuousOn (γ t.1) I :=
    hγ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨t.2, hx⟩)
  have hd (t : I) : IntegrableOn (deriv (γ t.1)) I :=
    integrableOn_deriv_of_piecewise_contDiff _ (hsmooth t.1 t.2)
  let h := fun t : I => fredholmSeries_contour K (γ t.1) (hc t) (hd t) (hanalytic t.1 t.2)
  refine ⟨h, ?_⟩
  let D := fun t : I => fredholmDet μ (contourFredholmKernel K (γ t.1)) (h t)
  -- A local equality of coefficients gives local constancy on the connected parameter interval.
  have hD : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    let C := γ t.1 '' I
    have htC : IsCompact C := isCompact_Icc.image_of_continuousOn (hc t)
    obtain ⟨U₁, U₂, hU₁, hU₂, ht₁, ht₂, hU⟩ :=
      generalized_tube_lemma htC htC (isOpen_analyticAt ℂ (fun p : ℂ × ℂ => K p.1 p.2))
        (hanalytic t.1 t.2)
    let U := U₁ ∩ U₂
    have htU : C ⊆ U := fun _ hx => ⟨ht₁ hx, ht₂ hx⟩
    have hKU : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => K p.1 p.2) (U ×ˢ U) :=
      fun _ hp => hU ⟨hp.1.1, hp.2.2⟩
    obtain ⟨r, hr, hrU⟩ := htC.exists_thickening_subset_open (hU₁.inter hU₂) htU
    let ε := r / 2
    have hε : 0 < ε := half_pos hr
    have hball (x : ℝ) (hx : x ∈ I) : Metric.ball (γ t.1 x) (2 * ε) ⊆ U := by
      intro z hz
      have hrad : 2 * ε = r := by dsimp [ε]; ring
      rw [Metric.mem_ball, hrad] at hz
      exact hrU (Metric.mem_thickening_iff.mpr ⟨γ t.1 x, mem_image_of_mem _ hx, hz⟩)
    have hcont : Continuous (fun p : I × I => γ p.1.1 p.2.1) :=
      hγ.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.2, p.2.2⟩)
    obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hcont) ε hε
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hclose (x : ℝ) (hx : x ∈ I) : dist (γ s.1 x) (γ t.1 x) < ε := by
      apply hnear (a := (s, ⟨x, hx⟩)) (b := (t, ⟨x, hx⟩))
      simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : 0 ≤ dist s t)] using (Metric.mem_ball.mp hs)
    let Γ : Bool → ℝ → ℂ := fun b => if b then γ s.1 else γ t.1
    have hΓ (b : Bool) : MapsTo (Γ b) I U := by
      intro x hx
      cases b
      · exact htU (mem_image_of_mem _ hx)
      · exact hball x hx ((hclose x hx).trans (by linarith))
    have hline (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) :
        (∫ x, f (Γ true x) * deriv (Γ true) x ∂μ) =
          ∫ x, f (Γ false x) * deriv (Γ false) x ∂μ :=
      (integral_mul_deriv_eq_of_close_closed_contours (γ t.1) (γ s.1)
        (by intro g hg; rcases mem_insert_iff.mp hg with rfl | hg
            · exact hc t
            · rw [mem_singleton_iff.mp hg]; exact hc s)
        (by intro g hg; rcases mem_insert_iff.mp hg with rfl | hg
            · exact hclosed _ t.2
            · rw [mem_singleton_iff.mp hg]; exact hclosed _ s.2)
        (by intro g hg; rcases mem_insert_iff.mp hg with rfl | hg
            · exact hsmooth _ t.2
            · rw [mem_singleton_iff.mp hg]; exact hsmooth _ s.2)
        ε hε hball hclose f hf).2
    change fredholmDet μ _ (h s) = fredholmDet μ _ (h t)
    unfold fredholmDet
    congr 1
    funext m
    congr 1
    simp_rw [contour_fredholmIntegrand_eq, integral_const_mul]
    exact congrArg (_ * ·) (integral_contour_product_eq Γ
      (fun b => by cases b; exact hc t; exact hc s) hΓ
      (fun b => by cases b; exact hd t; exact hd s) hline
      (fredholmIntegrand K m) (analyticOnNhd_fredholmIntegrand K hKU m)).2
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Icc _ _).isPreconnected
  exact fun t => hD.apply_eq_of_preconnectedSpace t ⟨0, le_rfl, zero_le_one⟩

end

end KPZErgodicity.GridTail
