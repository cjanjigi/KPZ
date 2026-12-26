module

public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPartitionWeight
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.MeasureTheory.MinkowskiIntegral
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.WalshChaos.ChaosSumMoment
import GreensCDRP.WalshChaos.HeatKernelTransforms
import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u

private theorem fourth_root_pow (a : ℝ≥0∞) : (a ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = a := by
  simpa using ENNReal.rpow_inv_natCast_pow (n := 4) (by decide) a

private theorem pow_fourth_root (a : ℝ≥0∞) : (a ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = a := by
  simpa using ENNReal.pow_rpow_inv_natCast (n := 4) (by decide) a

private theorem sq_root_pow (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  simpa using ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) a

private theorem minkowski_fourthMoment {α : Type*} {β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (ν : Measure β) [SFinite ν] (F : α → β → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ b, (∫⁻ a, F a b ∂μ) ^ (4 : ℕ) ∂ν) ≤
      (∫⁻ a, (∫⁻ b, F a b ^ (4 : ℕ) ∂ν) ^ (1 / 4 : ℝ) ∂μ) ^ (4 : ℕ) := by
  let H (a : α × α) (b : β) := F a.1 b * F a.2 b
  let w (a : α) := (∫⁻ b, F a b ^ (4 : ℕ) ∂ν) ^ (1 / 4 : ℝ)
  have hH : Measurable (Function.uncurry H) :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hw : Measurable w := (hF.pow_const 4).lintegral_prod_right'.pow_const _
  -- Expand the square over the product of the spatial measure with itself.
  have hsquare (b : β) : (∫⁻ a, H a b ∂μ.prod μ) = (∫⁻ a, F a b ∂μ) ^ 2 := by
    have hm := hF.comp (f := fun a => (a, b)) measurable_prodMk_right
    exact (lintegral_prod_mul hm.aemeasurable hm.aemeasurable).trans (pow_two _).symm
  have hpower (b : β) : (∫⁻ a, H a b ∂μ.prod μ) ^ (2 : ℕ) =
      (∫⁻ a, F a b ∂μ) ^ (4 : ℕ) := by
    rw [hsquare, ← pow_mul]
  -- Apply the accepted L² Minkowski inequality, then Cauchy–Schwarz to the product.
  have hsection (a : α × α) :
      (∫⁻ b, H a b ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) ≤ w a.1 * w a.2 := by
    have hm (c : α) : Measurable (F c) :=
      hF.comp (f := fun b => (c, b)) measurable_prodMk_left
    have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      ((hm a.1).pow_const (2 : ℕ)).aemeasurable ((hm a.2).pow_const (2 : ℕ)).aemeasurable
    have hc' := ENNReal.rpow_le_rpow hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [H, w]
    simp only [Pi.mul_apply, ENNReal.rpow_two, ← pow_mul] at hc'
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul] at hc'
    simpa only [mul_pow, show (2 : ℕ) * 2 = 4 by decide,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using hc'
  have hmink := (rpow_lintegral_sq_lintegral_le (μ.prod μ) ν H hH).trans
    (lintegral_mono hsection)
  rw [lintegral_prod_mul hw.aemeasurable hw.aemeasurable, ← pow_two] at hmink
  simp_rw [hpower] at hmink
  have hs := pow_le_pow_left₀ zero_le hmink 2
  rw [sq_root_pow, ← pow_mul] at hs
  exact hs

private theorem exp_mul_heat_lintegral (θ s y : ℝ) (hs : 0 < s) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (θ * z) * heat s (y - z))) =
      ENNReal.ofReal (Real.exp (θ * y + θ ^ 2 * s / 2)) := by
  -- Complete the square and integrate the translated Gaussian density.
  have hshear (z : ℝ) : Real.exp (θ * z) * heat s (y - z) =
      Real.exp (θ * y + θ ^ 2 * s / 2) * heat s (y + θ * s - z) := by
    rw [show y + θ * s - z = y - z + θ * s by ring, heat_shear,
      ← mul_assoc, ← Real.exp_add]
    apply congrArg (fun a : ℝ => Real.exp a * heat s (y - z))
    ring
  have hpdf (z : ℝ) : heat s (y + θ * s - z) =
      gaussianPDFReal (y + θ * s) (NNReal.mk s hs.le) z := by
    rw [heat_sub_comm, heat_eq_centered_gaussianPDFReal hs, gaussianPDFReal_sub, zero_add]
  simp_rw [hshear, ENNReal.ofReal_mul (Real.exp_pos _).le, hpdf]
  rw [lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal,
    lintegral_gaussianPDFReal_eq_one _ (ne_of_gt (show (0 : ℝ≥0) < (NNReal.mk s hs.le) from hs)), mul_one]

private theorem measurable_tiltedPartitionWeight {Ω : Type*} [MeasurableSpace Ω]
    (Z : Ω → NormalizedGreenFunction) (hZ : Measurable Z) (θ s y : ℝ) (hs : 0 < s) :
    Measurable (fun p : ℝ × Ω => tiltedPartitionWeight (Z p.2) θ s y hs p.1) := by
  have hz := (measurable_field_initialPoint Z hZ 0 s y 1 hs.le).comp measurable_swap
  have hh := (HeatKernel.continuous_heat_space s).measurable.comp
    ((measurable_const (a := y)).sub (measurable_fst : Measurable (Prod.fst : ℝ × Ω → ℝ)))
  simpa only [tiltedPartitionWeight, physicalGreen, greenFunction, normalizedGreen, sub_zero,
    Function.comp_def, Prod.swap, Pi.mul_def, Pi.sub_def]
    using ((measurable_const (a := θ)).mul measurable_fst).exp.mul (hh.mul hz)

/-- The full-line partition majorant in KS-E43 for `eq:stochtermconverges`.
Use `GreensCDRP.exists_chaos_sum_abs_moment_bound_uniform` to bound the Green field.
The spatial norm integral bounds the absolute tilted partition wherever the partition
is defined. -/
theorem tiltedPartitionWeight_fourthMoment_le (t : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ (Z : Ω → NormalizedGreenFunction) (s y : ℝ) (hs : 0 < s),
      IsNormalizedGreenField P W Z → s ≤ t →
      Measurable (fun p : ℝ × Ω => tiltedPartitionWeight (Z p.2) θ s y hs p.1) ∧
      (∫⁻ ω, (∫⁻ z, ENNReal.ofReal |tiltedPartitionWeight (Z ω) θ s y hs z|) ^ (4 : ℕ) ∂P)
        ≤ ENNReal.ofReal (C * Real.exp (4 * θ * y)) := by
  -- Choose the bounded-duration Green moment constant before the environment.
  obtain ⟨A, hA, hmoment⟩ := exists_chaos_sum_abs_moment_bound_uniform.{u} 4 (by norm_num)
  let K := A * Real.exp (A * t)
  refine ⟨K * Real.exp (2 * θ ^ 2 * t),
    mul_nonneg (mul_nonneg hA.le (Real.exp_nonneg _)) (Real.exp_nonneg _), ?_⟩
  intro Ω m P hP W hW Z s y hs hZ hst
  let F (z : ℝ) (ω : Ω) := ENNReal.ofReal |tiltedPartitionWeight (Z ω) θ s y hs z|
  let g (z : ℝ) := ENNReal.ofReal (Real.exp (θ * z) * heat s (y - z))
  have hm := measurable_tiltedPartitionWeight Z hZ.1 θ s y hs
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × Ω => ENNReal.ofReal |tiltedPartitionWeight (Z p.2) θ s y hs p.1|)
    simpa only [Real.norm_eq_abs] using hm.norm.ennreal_ofReal
  have hg : Measurable g := ((measurable_const.mul measurable_id).exp.mul
    ((HeatKernel.continuous_heat_space s).measurable.comp
      (measurable_const.sub measurable_id))).ennreal_ofReal
  refine ⟨hm, ?_⟩
  obtain ⟨_, I, hI, hfield⟩ := hZ
  -- At each starting point, transfer the chaos estimate through the field modification.
  have hpoint (z : ℝ) : (∫⁻ ω, F z ω ^ (4 : ℕ) ∂P) ≤ g z ^ (4 : ℕ) * ENNReal.ofReal K := by
    obtain ⟨V, hV, heq⟩ := (hfield 0 z s y 1 hs.le).1 hs
    have hb := hmoment Ω P W hW I hI 0 z s y 1 V hs.le hV
    have hc (ω : Ω) : F z ω = g z *
        ENNReal.ofReal |normalizedGreen (Z ω) 1 0 z s y hs.le| := by
      dsimp only [F, g, tiltedPartitionWeight, physicalGreen, greenFunction, sub_zero]
      rw [sub_zero]
      have hheat : 0 ≤ Real.exp (θ * z) * heat s (y - z) :=
        mul_nonneg (Real.exp_pos _).le (HeatKernel.heat_nonneg _ _)
      rw [← mul_assoc, abs_mul, abs_of_nonneg hheat, ENNReal.ofReal_mul hheat]
    calc
      _ = g z ^ (4 : ℕ) * ∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ (4 : ℝ) ∂P := by
        have hVmeas : AEMeasurable (fun ω => ENNReal.ofReal |1 + V ω| ^ (4 : ℝ)) P := by
          have hreal := ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1 : ℝ)) P).add
            (Lp.aestronglyMeasurable V)).aemeasurable
          simpa only [Real.norm_eq_abs, Pi.add_apply] using
            hreal.norm.ennreal_ofReal.pow_const (4 : ℝ)
        rw [← lintegral_const_mul'' _ hVmeas]
        apply lintegral_congr_ae
        filter_upwards [heq] with ω hω
        rw [hc, mul_pow, normalizedGreen, hω]
        rw [← ENNReal.rpow_natCast]
        norm_num
      _ ≤ g z ^ (4 : ℕ) * ENNReal.ofReal K := by
        refine mul_le_mul_right (hb.trans (ENNReal.ofReal_le_ofReal ?_)) _
        simp only [one_pow, mul_one, sub_zero, K]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hst hA.le)) hA.le
  have hroot (z : ℝ) : (∫⁻ ω, F z ω ^ (4 : ℕ) ∂P) ^ (1 / 4 : ℝ) ≤
      g z * ENNReal.ofReal K ^ (1 / 4 : ℝ) := by
    have h := ENNReal.rpow_le_rpow (hpoint z) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), pow_fourth_root] at h
  -- Integrate the pointwise L⁴ norms and evaluate the free heat convolution.
  have hi := lintegral_mono (μ := volume) hroot
  rw [lintegral_mul_const _ hg] at hi
  dsimp only [g] at hi
  rw [exp_mul_heat_lintegral θ s y hs] at hi
  refine (minkowski_fourthMoment volume P F hF).trans
    ((pow_le_pow_left₀ zero_le hi 4).trans ?_)
  rw [mul_pow, fourth_root_pow, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_nonneg _) 4), ← Real.exp_nat_mul, mul_comm _ K,
    mul_assoc K, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hA.le (Real.exp_nonneg _))
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hst (sq_nonneg θ)]

end PathLaws.KS

end
