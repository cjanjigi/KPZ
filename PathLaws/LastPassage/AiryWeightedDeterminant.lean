module

public import PathLaws.LastPassage.AiryWeightedDeterminantDefs
public import PathLaws.Measure.ComplexFredholmSeries
import PathLaws.LastPassage.AiryWeightedDeterminantAux
import PathLaws.LastPassage.AiryFredholmTimeSeparation
import PathLaws.LastPassage.AiryOneTimeGram
import PathLaws.LastPassage.DVAiryTopClockTails
import PathLaws.LastPassage.DVAiryDiagonalGaussianNormalization
import PathLaws.LastPassage.DVAiryIntegratedDiagonal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Trace estimates for the Fermi-weighted equal-time Airy kernel. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
open PathLaws.Polymer.OCY

namespace KPZErgodicity.GridTail

noncomputable section

local notation "ρ₀" => fun x : ℝ => PathLaws.physicalAirySpectralKernel 0 x x

private theorem airyFermiWeight_nonneg (α : PositiveTime) (b x : ℝ) :
    0 ≤ airyFermiWeight α b x := by
  unfold airyFermiWeight
  positivity

private theorem airyFermiWeight_le_one (α : PositiveTime) (b x : ℝ) :
    airyFermiWeight α b x ≤ 1 := by
  rw [airyFermiWeight, inv_le_one_iff₀]
  exact Or.inr (le_add_of_nonneg_right (Real.exp_nonneg _))

private theorem airyFermiWeight_le_exp (α : PositiveTime) (b x : ℝ) :
    airyFermiWeight α b x ≤ Real.exp (α.1 * (x - b)) := by
  calc
    airyFermiWeight α b x ≤ (Real.exp (α.1 * (b - x)))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)
    _ = Real.exp (α.1 * (x - b)) := by rw [← Real.exp_neg, ← mul_neg, neg_sub]

private theorem half_le_airyFermiWeight (α : PositiveTime) {b x : ℝ} (hx : b ≤ x) :
    1 / 2 ≤ airyFermiWeight α b x := by
  have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos α.2.le (sub_nonpos.mpr hx))
  rw [one_div]
  exact inv_anti₀ (by positivity) (show 1 + Real.exp (α.1 * (b - x)) ≤ 2 by linarith only [h])

private theorem airyDiagonal_eq_integral_sq (x : ℝ) :
    IntegrableOn (fun u => PathLaws.physicalAiryProfile (x + u) ^ 2) (Ioi 0) ∧
    ρ₀ x = ∫ u in Ioi 0, PathLaws.physicalAiryProfile (x + u) ^ 2 := by
  refine ⟨(PathLaws.physical_airy_kernel_diagonal x).1, ?_⟩
  simp only [PathLaws.physicalAirySpectralKernel, lt_self_iff_false, ite_false,
    zero_mul, Real.exp_zero, one_mul, pow_two]

private theorem airyDiagonal_nonneg (x : ℝ) : 0 ≤ ρ₀ x := by
  rw [(airyDiagonal_eq_integral_sq x).2]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem continuous_airyDiagonal : Continuous ρ₀ := by
  have h : Continuous (fun x : ℝ => ρ₀ (-x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (PathLaws.hasDerivAt_physical_airy_diagonal_neg x).continuousAt
  simpa only [Function.comp_def, neg_neg] using h.comp continuous_neg

private theorem continuous_airyFermiWeight (α : PositiveTime) (b : ℝ) :
    Continuous (airyFermiWeight α b) := by
  unfold airyFermiWeight
  exact (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id)))).inv₀ fun x =>
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_nonneg (α.1 * (b - x)))).ne'

private theorem continuous_weightedAiryDiagonal (α : PositiveTime) (b : ℝ) :
    Continuous (weightedAiryDiagonal α b) :=
  (continuous_airyFermiWeight α b).mul continuous_airyDiagonal

private theorem weightedAiryDiagonal_nonneg (α : PositiveTime) (b x : ℝ) :
    0 ≤ weightedAiryDiagonal α b x :=
  mul_nonneg (airyFermiWeight_nonneg α b x) (airyDiagonal_nonneg x)

private theorem integrableOn_exp_mul_airyDiagonal (d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun x => Real.exp (d * x) * ρ₀ x) (Iic 0) := by
  -- Reflect the accepted exponentially weighted negative-axis estimate.
  let f (x : ℝ) := Real.exp (-d * x) * ρ₀ (-x)
  have hi : IntegrableOn f (Ioi (-(0 : ℝ))) := by
    rw [neg_zero]
    exact (PathLaws.physical_airy_negative_diagonal_gaussian_boundary d hd).1
  have hr : IntegrableOn (fun x => f (-x)) (Iio (0 : ℝ)) := hi.comp_neg_Iio
  have hc : IntegrableOn (fun x => f (-x)) (Iic (0 : ℝ)) :=
    (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr hr
  simpa only [f, neg_mul_neg, neg_neg] using hc

private theorem integrableOn_airyDiagonal_Ioi_zero : IntegrableOn ρ₀ (Ioi 0) :=
  (PathLaws.physical_airy_integral_diagonal_eq 0).1.mono_set
    (by rw [neg_zero]; exact Ioi_subset_Ici_self)

private theorem integrable_weightedAiryDiagonal (α : PositiveTime) (b : ℝ) :
    Integrable (weightedAiryDiagonal α b) := by
  -- On the negative half-line the Fermi weight contributes an exponential factor.
  have hneg : IntegrableOn (weightedAiryDiagonal α b) (Iic 0) := by
    refine ((integrableOn_exp_mul_airyDiagonal α.1 α.2).const_mul
      (Real.exp (-α.1 * b))).mono'
        (continuous_weightedAiryDiagonal α b).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (weightedAiryDiagonal_nonneg α b x), weightedAiryDiagonal]
    calc
      _ ≤ Real.exp (α.1 * (x - b)) * ρ₀ x :=
        mul_le_mul_of_nonneg_right (airyFermiWeight_le_exp α b x) (airyDiagonal_nonneg x)
      _ = Real.exp (-α.1 * b) * (Real.exp (α.1 * x) * ρ₀ x) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
  -- The weight is at most one and the unweighted diagonal is integrable on the positive ray.
  have hpos : IntegrableOn (weightedAiryDiagonal α b) (Ioi 0) := by
    refine integrableOn_airyDiagonal_Ioi_zero.mono'
      (continuous_weightedAiryDiagonal α b).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (weightedAiryDiagonal_nonneg α b x), weightedAiryDiagonal]
    exact mul_le_of_le_one_left (airyDiagonal_nonneg x) (airyFermiWeight_le_one α b x)
  simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

private theorem integrable_airyDiagonal_left_majorant :
    Integrable (fun x => min (Real.exp x) 1 * ρ₀ x) := by
  have hneg : IntegrableOn (fun x => min (Real.exp x) 1 * ρ₀ x) (Iic 0) := by
    have h := integrableOn_exp_mul_airyDiagonal 1 zero_lt_one
    refine h.congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp only
    rw [one_mul, min_eq_left (Real.exp_le_one_iff.mpr hx)]
  have hpos : IntegrableOn (fun x => min (Real.exp x) 1 * ρ₀ x) (Ioi 0) := by
    refine integrableOn_airyDiagonal_Ioi_zero.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [min_eq_right (Real.one_le_exp_iff.mpr (le_of_lt hx)), one_mul]
  simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

private theorem weighted_airy_right_trace_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : PositiveTime) (s : ℝ), 1 ≤ α.1 → 2 ≤ s →
      Integrable (weightedAiryDiagonal α s) ∧
      (∫ x, weightedAiryDiagonal α s x) ≤ C * Real.exp (-s / 3) := by
  obtain ⟨A, hA, hAbound⟩ := PathLaws.DL.physical_airy_positive_integral_tail_fixed
  let g (x : ℝ) := min (Real.exp x) 1 * ρ₀ x
  have hg : Integrable g := integrable_airyDiagonal_left_majorant
  have hgn (x : ℝ) : 0 ≤ g x :=
    mul_nonneg (le_min (Real.exp_nonneg _) zero_le_one) (airyDiagonal_nonneg x)
  refine ⟨(∫ x, g x) + A, add_pos_of_nonneg_of_pos (integral_nonneg hgn) hA, ?_⟩
  intro α s hα hs
  have hI := integrable_weightedAiryDiagonal α s
  refine ⟨hI, ?_⟩
  -- On the left of s/2, peel off exp(-s/2) and keep exp(x) on the negative axis.
  have hw (x : ℝ) (hx : x ∈ Iic (s / 2)) :
      airyFermiWeight α s x ≤ Real.exp (-s / 2) * min (Real.exp x) 1 := by
    have hx' : x ≤ s / 2 := hx
    have hxs : x - s ≤ 0 := by linarith only [hx', hs]
    have hαxs : α.1 * (x - s) ≤ x - s := mul_le_of_one_le_left hxs hα
    apply (airyFermiWeight_le_exp α s x).trans
    by_cases hx0 : x ≤ 0
    · rw [min_eq_left (Real.exp_le_one_iff.mpr hx0), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hαxs, hs])
    · rw [min_eq_right (Real.one_le_exp_iff.mpr (le_of_not_ge hx0)), mul_one]
      exact Real.exp_le_exp.mpr (by linarith only [hαxs, hx'])
  have hleft : (∫ x in Iic (s / 2), weightedAiryDiagonal α s x) ≤
      Real.exp (-s / 3) * ∫ x, g x := by
    calc
      _ ≤ ∫ x in Iic (s / 2), Real.exp (-s / 2) * g x := by
        refine setIntegral_mono_on hI.integrableOn (hg.const_mul _).integrableOn
          measurableSet_Iic fun x hx => ?_
        rw [weightedAiryDiagonal, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw x hx) (airyDiagonal_nonneg x)
      _ = Real.exp (-s / 2) * (∫ x in Iic (s / 2), g x) := integral_const_mul _ _
      _ ≤ Real.exp (-s / 2) * ∫ x, g x := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hg (Filter.Eventually.of_forall hgn)) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hs]))
        (integral_nonneg hgn)
  -- On the right, the unweighted diagonal already has an exponential tail.
  have hright : (∫ x in Ioi (s / 2), weightedAiryDiagonal α s x) ≤ A * Real.exp (-s / 3) := by
    have hx : 1 ≤ s / 2 := by linarith only [hs]
    obtain ⟨hi, ht⟩ := hAbound (s / 2) hx
    have hp : s / 2 ≤ (s / 2) ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 : ℝ) ≤ 3 / 2)
    calc
      _ ≤ ∫ x in Ioi (s / 2), ρ₀ x := by
        refine setIntegral_mono_on hI.integrableOn (hi.mono_set Ioi_subset_Ici_self)
          measurableSet_Ioi fun x _ => ?_
        exact mul_le_of_le_one_left (airyDiagonal_nonneg x) (airyFermiWeight_le_one α s x)
      _ = ∫ x in Ici (s / 2), ρ₀ x := integral_Ici_eq_integral_Ioi.symm
      _ ≤ A * Real.exp (-(2 / 3 : ℝ) * (s / 2) ^ (3 / 2 : ℝ)) := ht
      _ ≤ A * Real.exp (-s / 3) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hp])) hA.le
  have hsplit := integral_add_compl (s := Iic (s / 2)) measurableSet_Iic hI
  rw [compl_Iic] at hsplit
  rw [← hsplit, add_mul, mul_comm (∫ x, g x)]
  exact add_le_add hleft hright

private theorem weighted_airy_left_trace_bound :
    ∃ s₀ k : ℝ, 0 < s₀ ∧ 0 < k ∧
      ∀ (α : PositiveTime) (s : ℝ), s₀ ≤ s →
        Integrable (weightedAiryDiagonal α (-s)) ∧
        k * s ≤ ∫ x, weightedAiryDiagonal α (-s) x := by
  obtain ⟨B, _, hcount⟩ := PathLaws.physical_airy_integral_diagonal_error
  let A := (3 * Real.pi / 2) ^ ((2 : ℝ) / 3)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have h2A : 0 < 2 * A := by positivity
  refine ⟨max (2 * A) (4 * A * B), 1 / (8 * A), h2A.trans_le (le_max_left _ _),
    by positivity, ?_⟩
  intro α s hs
  have hI := integrable_weightedAiryDiagonal α (-s)
  refine ⟨hI, ?_⟩
  have hsA : 2 * A ≤ s := (le_max_left _ _).trans hs
  have hsB : 4 * A * B ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 ≤ s / 2 := by linarith only [hA, hsA]
  have hlarge : 1 ≤ (s / 2) / A :=
    (le_div_iff₀ hA).2 (by linarith only [hsA])
  -- The bounded count error leaves a linear lower bound on the Airy ray trace.
  obtain ⟨hρ₀, herr⟩ := hcount (s / 2)
  change |(∫ x in Ici (-(s / 2)), ρ₀ x) -
    (max (s / 2) 0 / A) ^ (3 / 2 : ℝ)| ≤ B at herr
  rw [max_eq_left hs0] at herr
  have hrpow : (s / 2) / A ≤ ((s / 2) / A) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlarge (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hBlinear : B ≤ s / (4 * A) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm B (4 * A)] using hsB)
  have hlinear : s / (4 * A) ≤ ∫ x in Ici (-(s / 2)), ρ₀ x := by
    have he := (abs_le.mp herr).1
    have hscale : (s / 2) / A = 2 * (s / (4 * A)) := by ring
    linarith only [hBlinear, he, hrpow, hscale]
  -- The Fermi weight is at least one half throughout that ray.
  calc
    1 / (8 * A) * s = (1 / 2) * (s / (4 * A)) := by ring
    _ ≤ (1 / 2) * ∫ x in Ici (-(s / 2)), ρ₀ x :=
      mul_le_mul_of_nonneg_left hlinear (by norm_num)
    _ ≤ ∫ x in Ici (-(s / 2)), weightedAiryDiagonal α (-s) x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hρ₀.const_mul _) hI.integrableOn measurableSet_Ici
        fun x hx => ?_
      have hx' : -(s / 2) ≤ x := hx
      exact mul_le_mul_of_nonneg_right
        (half_le_airyFermiWeight α (by linarith only [hx', hs0])) (airyDiagonal_nonneg x)
    _ ≤ ∫ x, weightedAiryDiagonal α (-s) x :=
      setIntegral_le_integral hI (Filter.Eventually.of_forall (weightedAiryDiagonal_nonneg α (-s)))

/-- The uniform trace rates for the Laplace tests in Duke `MostImportantTheorem`
and EJP `eq:UpBound`, using the approved trace specialization and
`PathLaws.physical_airy_integral_diagonal_error`. -/
theorem weighted_airy_trace_rates :
    ∃ s₀ k C : ℝ, 0 < s₀ ∧ 0 < k ∧ 0 < C ∧
      ∀ (α : PositiveTime) (s : ℝ), 1 ≤ α.1 → s₀ ≤ s →
        Integrable (weightedAiryDiagonal α (-s)) ∧ Integrable (weightedAiryDiagonal α s) ∧
        k * s ≤ (∫ x, weightedAiryDiagonal α (-s) x) ∧
        (∫ x, weightedAiryDiagonal α s x) ≤ C * Real.exp (-k * s) := by
  obtain ⟨s₀, k, _, hk, hleft⟩ := weighted_airy_left_trace_bound
  obtain ⟨C, hC, hright⟩ := weighted_airy_right_trace_bound
  -- Use one cutoff and one rate for both signs of the threshold.
  refine ⟨max s₀ 2, min k (1 / 3), C,
    (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _),
    lt_min hk (by norm_num), hC, ?_⟩
  intro α s hα hs
  have hs₂ : 2 ≤ s := (le_max_right _ _).trans hs
  have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hs
  obtain ⟨hIleft, hl⟩ := hleft α s hs₀
  obtain ⟨hIright, hr⟩ := hright α s hα hs₂
  have hsn : 0 ≤ s := by linarith only [hs₂]
  refine ⟨hIleft, hIright, (mul_le_mul_of_nonneg_right (min_le_left _ _) hsn).trans hl, ?_⟩
  refine hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  have hrate := mul_le_mul_of_nonneg_right (min_le_right k (1 / 3)) hsn
  linarith only [hrate]

private theorem airy_entry_abs_le_sqrt (x y : ℝ) :
    |PathLaws.physicalAirySpectralKernel 0 x y| ≤ Real.sqrt (ρ₀ x) * Real.sqrt (ρ₀ y) := by
  -- The two-point Gram determinant is the Cauchy–Schwarz inequality.
  have hK (u v : ℝ) :
      IntegrableOn (fun r => PathLaws.physicalAiryProfile (u + r) *
        PathLaws.physicalAiryProfile (v + r)) (Ioi 0) ∧
      PathLaws.physicalAirySpectralKernel 0 u v =
      ∫ r in Ioi 0, PathLaws.physicalAiryProfile (u + r) * PathLaws.physicalAiryProfile (v + r) := by
    refine ⟨(PathLaws.physical_airy_one_time_gram ![u, v]).2.1 u v, ?_⟩
    simp only [PathLaws.physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul]
  have hsym : PathLaws.physicalAirySpectralKernel 0 y x =
      PathLaws.physicalAirySpectralKernel 0 x y := by
    rw [(hK y x).2, (hK x y).2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have hdet : 0 ≤ (Matrix.of fun i j : Fin 2 =>
      PathLaws.physicalAirySpectralKernel 0 (![x, y] i) (![x, y] j)).det := by
    simp_rw [(hK _ _).2, PathLaws.physicalAiryProfile]
    exact (PathLaws.physical_airy_one_time_gram ![x, y]).2.2.2
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsym, ← pow_two] at hdet
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (airyDiagonal_nonneg x), Real.sq_sqrt (airyDiagonal_nonneg y)]
  exact sub_nonneg.mp hdet

private theorem weighted_airy_real_trace_bounds (α : PositiveTime) (b : ℝ) :
    let K (x y : ℝ) := Real.sqrt (airyFermiWeight α b x) *
      PathLaws.physicalAirySpectralKernel 0 x y * Real.sqrt (airyFermiWeight α b y)
    let a (m : ℕ) := (-1 : ℝ)^m / (m.factorial : ℝ) *
      ∫ x : Fin m → ℝ, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => volume)
    let D := ∑' m : ℕ, a m
    (∀ m, Integrable (fun x : Fin m → ℝ => (Matrix.of fun i j => K (x i) (x j)).det)
      (Measure.pi fun _ => volume)) ∧ Summable (fun m => |a m|) ∧
    Integrable (weightedAiryDiagonal α b) ∧
    0 ≤ D ∧ D ≤ Real.exp (-(∫ x, weightedAiryDiagonal α b x)) ∧
    1 - D ≤ ∫ x, weightedAiryDiagonal α b x := by
  classical
  intro K a D
  let w := airyFermiWeight α b
  let W (n : ℕ) := (Ici (-(n : ℝ))).indicator w
  let L (n : ℕ) (x y : ℝ) :=
    Real.sqrt (W n x) * PathLaws.physicalAirySpectralKernel 0 x y * Real.sqrt (W n y)
  let g (x : ℝ) := Real.sqrt (weightedAiryDiagonal α b x + Real.exp (-x ^ 2))
  have hw : Measurable w := (continuous_airyFermiWeight α b).measurable
  have hgpos (x : ℝ) : 0 < g x :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (weightedAiryDiagonal_nonneg α b x) (Real.exp_pos _))
  have hgm : Measurable g := by
    exact Real.continuous_sqrt.measurable.comp
      ((continuous_weightedAiryDiagonal α b).measurable.add
        (Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg))
  have hgi : Integrable (fun x => g x ^ 2) := by
    have hg (x : ℝ) : g x ^ 2 = weightedAiryDiagonal α b x + Real.exp (-x ^ 2) :=
      Real.sq_sqrt (add_nonneg (weightedAiryDiagonal_nonneg α b x) (Real.exp_nonneg _))
    simp_rw [hg]
    have hGauss := integrable_exp_neg_mul_sq (b := 1) zero_lt_one
    exact (integrable_weightedAiryDiagonal α b).add (by simpa only [neg_one_mul] using hGauss)
  have hroot (x : ℝ) : Real.sqrt (w x) * Real.sqrt (ρ₀ x) ≤ g x := by
    rw [← Real.sqrt_mul (airyFermiWeight_nonneg α b x)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.exp_nonneg _))
  have hmeas (v : ℝ → ℝ) (hv : Measurable v) :
      Measurable (fun p : ℝ × ℝ => Real.sqrt (v p.1) *
        PathLaws.physicalAirySpectralKernel 0 p.1 p.2 * Real.sqrt (v p.2)) :=
    (((Real.continuous_sqrt.measurable.comp hv).comp measurable_fst).mul
      (PathLaws.measurable_physicalAiry_entry (d := fun _ : ℝ × ℝ => 0)
        measurable_const measurable_fst measurable_snd)).mul
      ((Real.continuous_sqrt.measurable.comp hv).comp measurable_snd)
  -- Nonnegative cutoff weights are at most the original weights.
  have hb (n : ℕ) (x y : ℝ) : |L n x y| ≤ 1 * g x * g y := by
    have hv (z : ℝ) : Real.sqrt (W n z) ≤ Real.sqrt (w z) :=
      Real.sqrt_le_sqrt
        ((indicator_le' (s := Ici (-(n : ℝ))) (g := w) (fun _ _ => le_rfl)
          (fun z _ => airyFermiWeight_nonneg α b z)) z)
    have hr (z : ℝ) : Real.sqrt (W n z) * Real.sqrt (ρ₀ z) ≤ g z :=
      (mul_le_mul_of_nonneg_right (hv z) (Real.sqrt_nonneg _)).trans (hroot z)
    simp only [L, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
    calc
      _ ≤ Real.sqrt (W n x) * (Real.sqrt (ρ₀ x) * Real.sqrt (ρ₀ y)) * Real.sqrt (W n y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (airy_entry_abs_le_sqrt x y) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      _ = (Real.sqrt (W n x) * Real.sqrt (ρ₀ x)) * (Real.sqrt (W n y) * Real.sqrt (ρ₀ y)) := by ring
      _ ≤ _ := mul_le_mul (hr x) (hr y) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (hgpos x).le
  -- Each pair of coordinates eventually belongs to the growing ray.
  have hlim (x y : ℝ) : Tendsto (fun n => L n x y) atTop (𝓝 (K x y)) := by
    have hn (z : ℝ) : ∀ᶠ n : ℕ in atTop, z ∈ Ici (-(n : ℝ)) := by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-z)] with n h
      exact neg_le.mp h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn x, hn y] with n hx hy
    simp only [L, W, K, indicator_of_mem hx, indicator_of_mem hy, w]
  have hf (n : ℕ) :=
    weighted_airy_ray_trace_bounds (n : ℝ) (Nat.cast_nonneg n) w hw
      (airyFermiWeight_nonneg α b) (airyFermiWeight_le_one α b)
  -- Pass the diagonal and the Fredholm series to the full line together.
  have h := weighted_projection_trace_bounds_of_tendsto volume L K
    (fun n => hmeas (W n) (hw.indicator measurableSet_Ici)) (hmeas w hw)
    g hgpos hgm hgi 1 zero_le_one (Filter.Eventually.of_forall hb) hlim
    (Filter.Eventually.of_forall fun n =>
      ⟨(hf n).2.2.2.1, (hf n).2.2.2.2.1, (hf n).2.2.2.2.2⟩)
  have hdiag (x : ℝ) : K x x = weightedAiryDiagonal α b x := by
    rw [show K x x = (Real.sqrt (w x)) ^ 2 * ρ₀ x by dsimp only [K, w]; ring,
      Real.sq_sqrt (airyFermiWeight_nonneg α b x)]
    rfl
  simpa only [hdiag] using h

/-- The Fermi-weighted Airy determinant is real and lies between zero and
the exponential of minus its trace. Its deficit from one is bounded by the
trace. This is the approved Hermite and cutoff trace argument for Duke
`eq:AiryKernel`, using the guarded series of BCF `eqFredholm`. Duke
`lem.locadd` cites AGZ10, Proposition 4.2.30, for local admissibility and
goodness. -/
theorem weighted_airy_trace_bounds (α : PositiveTime) (b : ℝ) :
    ∃ h : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y),
      let D := fredholmDet volume (fun x y => -weightedAiryKernel α b x y) h
      let ρ := weightedAiryDiagonal α b
      Integrable ρ ∧ D.im = 0 ∧ 0 ≤ D.re ∧
      D.re ≤ Real.exp (-(∫ x, ρ x)) ∧ 1 - D.re ≤ ∫ x, ρ x := by
  classical
  let d := fredholmIntegrand (fun x y => -weightedAiryKernel α b x y)
  let a (m : ℕ) := (m.factorial : ℂ)⁻¹ * ∫ x, d m x ∂(Measure.pi fun _ => volume)
  let K (x y : ℝ) := Real.sqrt (airyFermiWeight α b x) *
    PathLaws.physicalAirySpectralKernel 0 x y * Real.sqrt (airyFermiWeight α b y)
  let q (m : ℕ) (x : Fin m → ℝ) := (Matrix.of fun i j => K (x i) (x j)).det
  let r (m : ℕ) := (-1 : ℝ)^m / (m.factorial : ℝ) *
    ∫ x, q m x ∂(Measure.pi fun _ => volume)
  have h : (∀ m, Integrable (q m) (Measure.pi fun _ => volume)) ∧
      Summable (fun m => |r m|) ∧ Integrable (weightedAiryDiagonal α b) ∧
      0 ≤ ∑' m, r m ∧
      (∑' m, r m) ≤ Real.exp (-(∫ x, weightedAiryDiagonal α b x)) ∧
      1 - (∑' m, r m) ≤ ∫ x, weightedAiryDiagonal α b x :=
    weighted_airy_real_trace_bounds α b
  obtain ⟨hRealIntegrable, hRealSummable, hDiagIntegrable, hNonneg, hExp, hDeficit⟩ := h
  -- The complex coefficient is the real coefficient cast to ℂ, with one minus sign per row.
  have hdet (m : ℕ) (x : Fin m → ℝ) : d m x = (↑((-1 : ℝ)^m * q m x) : ℂ) := by
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => K (x i) (x j)
    have hM : (Matrix.of fun i j => -weightedAiryKernel α b (x i) (x j)) =
        Complex.ofRealHom.mapMatrix (-M) := by
      ext i j
      change -(K (x i) (x j) : ℂ) = ((-K (x i) (x j) : ℝ) : ℂ)
      exact (Complex.ofReal_neg _).symm
    dsimp only [d, fredholmIntegrand]
    rw [hM, ← RingHom.map_det, Matrix.det_neg, Fintype.card_fin]
    rfl
  have ha (m : ℕ) : a m = (r m : ℂ) := by
    simp only [a, hdet, integral_complex_ofReal, integral_const_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, r, div_eq_mul_inv,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  -- The real coefficient estimates certify the guarded complex series.
  have hi (m : ℕ) : Integrable (d m) (Measure.pi fun _ => volume) := by
    change Integrable (fun x => d m x) (Measure.pi fun _ => volume)
    simp_rw [hdet]
    exact Complex.ofRealCLM.integrable_comp ((hRealIntegrable m).const_mul ((-1 : ℝ)^m))
  have hs : Summable (fun m => ‖a m‖) := by
    simpa only [ha, Complex.norm_real, Real.norm_eq_abs] using hRealSummable
  let hSeries : FredholmSeries volume (fun x y => -weightedAiryKernel α b x y) := ⟨hi, hs⟩
  refine ⟨hSeries, hDiagIntegrable, ?_⟩
  -- Sum the cast coefficients and transport the real bounds to the guarded determinant.
  have hD : fredholmDet volume (fun x y => -weightedAiryKernel α b x y) hSeries =
      Complex.ofReal (∑' m, r m) := by
    change (∑' m, a m) = _
    rw [Complex.ofReal_tsum]
    simp only [ha]
  rw [hD, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hNonneg, hExp, hDeficit⟩

end

end KPZErgodicity.GridTail
