module

public import PathLaws.Frozen.KS.BridgeReflection.GPlusEqReflection
public import PathLaws.Frozen.KS.HalfLineSHE.KilledInitialIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.KilledWalshIntegrand
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineSecondMomentBound
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineField
public import PathLaws.Frozen.KS.HalfLineSHE.HasHalfLineTraces
public import GaussianAnalysis.HeatKernel.ExponentialHalfLine
import GreensCDRP.Analysis.HeatMeasurable
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace PathLaws.KS
open GreensCDRP MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
private theorem heat_sq_eq_mul_half_time {r : ℝ} (hr : 0 < r) (z : ℝ) :
    heat r z ^ 2 = (2 * Real.sqrt Real.pi * Real.sqrt r)⁻¹ * heat (r / 2) z := by
  have hscale : 2 * Real.pi * (r / 2) = Real.pi * r := by ring
  have hexp : -(z ^ 2) / (2 * r) + -(z ^ 2) / (2 * r) =
      -(z ^ 2) / (2 * (r / 2)) := by ring
  rw [HeatKernel.heat_eq_of_pos hr, HeatKernel.heat_eq_of_pos (half_pos hr),
    mul_pow, sq (Real.exp _), ← Real.exp_add, hexp, hscale,
    ← mul_assoc]
  apply congrArg (· * Real.exp (-(z ^ 2) / (2 * (r / 2))))
  rw [inv_pow, ← mul_inv, Real.sq_sqrt (by positivity),
    mul_assoc (2 : ℝ) (Real.sqrt Real.pi) (Real.sqrt r), ← Real.sqrt_mul Real.pi_pos.le]
  congr 1
  calc
    2 * Real.pi * r = 2 * (Real.pi * r) := by ring
    _ = 2 * (Real.sqrt (Real.pi * r)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = 2 * Real.sqrt (Real.pi * r) * Real.sqrt (Real.pi * r) := by ring

/-- The reflected kernel in Dunlap–Sørensen `eq:Gepslimit` is nonnegative and
bounded by the free heat kernel as in `eq:Gestimate`. -/
theorem GPlus_nonneg_le_heat {t x s y : ℝ} (hst : s < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ GPlus t x s y hst ∧ GPlus t x s y hst ≤ heat (t - s) (x - y) := by
  rw [GPlus_eq_reflection, ite_eq_left ⟨hx, hy⟩, mul_one]
  let r := t - s
  have hr := sub_pos.mpr hst
  change 0 ≤ heat r (x - y) - heat r (x + y) ∧
    heat r (x - y) - heat r (x + y) ≤ heat r (x - y)
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (HeatKernel.heat_nonneg _ _)⟩
  rw [HeatKernel.heat_eq_of_pos hr, HeatKernel.heat_eq_of_pos hr]
  have hsq : (x - y) ^ 2 ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx hy]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
    (by positivity)

private theorem measurable_GPlus_space (t x s : ℝ) (hst : s < t) :
    Measurable (GPlus t x s · hst) := by
  have h₁ : Continuous (fun y : ℝ => heat (t - s) (x - y)) :=
    (HeatKernel.continuous_heat_space _).comp (continuous_const.sub continuous_id)
  have h₂ : Continuous (fun y : ℝ => heat (t - s) (x + y)) :=
    (HeatKernel.continuous_heat_space _).comp (continuous_const.add continuous_id)
  have hset : MeasurableSet {y : ℝ | 0 ≤ x ∧ 0 ≤ y} := by
    by_cases hx : 0 ≤ x
    · simp only [hx, true_and]
      exact measurableSet_Ici
    · simp [hx]
  have hm : Measurable (fun y : ℝ => if 0 ≤ x ∧ 0 ≤ y then (1 : ℝ) else 0) :=
    Measurable.ite hset measurable_const measurable_const
  have h := (h₁.sub h₂).measurable.mul hm
  change Measurable (fun y : ℝ => (heat (t - s) (x - y) - heat (t - s) (x + y)) *
    (if 0 ≤ x ∧ 0 ≤ y then 1 else 0)) at h
  simpa only [GPlus_eq_reflection, G] using h

/-- The initial term in the signed mild formula of Dunlap–Sørensen,
`eq:hlSHE-ic` and `eq:dettermconverges`, is integrable and bounded by
the full Gaussian exponential moment. Use `GPlus_eq_reflection` and
`GaussianAnalysis.integral_gaussianPDFReal_sub_mul_exp`. -/
theorem killedInitialIntegrand_integrableOn_and_integral_le
    (σ : HalfLineSign) (θ : ℝ) (p : halfLineInterior σ) :
    IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
    (∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y) ≤
      Real.exp (σ.1 * θ * p.1.1.2 + p.1.1.1 * (σ.1 * θ) ^ 2 / 2) := by
  let t := p.1.1.1
  let x := p.1.1.2
  let a := σ.1 * θ
  have ht : 0 < t := p.2.1
  let v : ℝ≥0 := ⟨t, ht.le⟩
  have hv : v ≠ 0 := fun h => ht.ne' (congrArg NNReal.toReal h)
  -- Reflecting both endpoints preserves the free heat kernel.
  have hsym (y : ℝ) : heat t (σ.1 * x - σ.1 * y) = heat t (x - y) := by
    rcases σ.2 with hσ | hσ
    · rw [hσ, one_mul, one_mul]
    · rw [hσ, neg_one_mul, neg_one_mul, neg_sub_neg, heat_sub_comm]
  obtain ⟨hfree, hmoment⟩ := GaussianAnalysis.integral_gaussianPDFReal_sub_mul_exp v hv a x
  have hm : Measurable (killedInitialIntegrand σ θ p) :=
    ((measurable_GPlus_space t (σ.1 * x) 0 ht).comp (measurable_const.mul measurable_id)).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hset : MeasurableSet {y : ℝ | 0 < σ.1 * y} :=
    (continuous_const.mul continuous_id).measurable measurableSet_Ioi
  have hbound (y : ℝ) (hy : y ∈ {y | 0 < σ.1 * y}) :
      0 ≤ killedInitialIntegrand σ θ p y ∧
        killedInitialIntegrand σ θ p y ≤ gaussianPDFReal 0 v (x - y) * Real.exp (a * y) := by
    have hy' : 0 < σ.1 * y := hy
    have h := GPlus_nonneg_le_heat ht p.2.2.le hy'.le
    rw [sub_zero, hsym, heat_eq_centered_gaussianPDFReal ht] at h
    exact ⟨mul_nonneg h.1 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right h.2 (Real.exp_pos _).le⟩
  -- Restrict the Gaussian envelope to the sign domain before comparing integrals.
  have hle : killedInitialIntegrand σ θ p ≤ᵐ[volume.restrict {y | 0 < σ.1 * y}]
      (fun y => gaussianPDFReal 0 v (x - y) * Real.exp (a * y)) := by
    filter_upwards [ae_restrict_mem (μ := volume) hset] with y hy using (hbound y hy).2
  have hint : IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} := by
    refine hfree.integrableOn.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) hset, hle] with y hy hle_y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hbound y hy).1] using hle_y
  refine ⟨hint, (integral_mono_ae hint hfree.integrableOn hle).trans ?_⟩
  exact (setIntegral_le_integral hfree (ae_of_all _ fun _ =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)).trans_eq hmoment

/-- The weighted spatial square estimate for Dunlap–Sørensen
`eq:secondmomentintegrals` (KS-E43). Use `GPlus_eq_reflection`
for domination by the free kernel and
`GaussianAnalysis.integral_gaussianPDFReal_sub_mul_exp` at half duration. -/
theorem GPlus_weighted_square_integral_le (a T : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t s x : ℝ) (hst : s < t), t - s ≤ T → 0 ≤ x →
        IntegrableOn (fun y => GPlus t x s y hst ^ 2 * Real.exp (a * y)) (Ioi 0) ∧
        (∫ y in Ioi (0 : ℝ), GPlus t x s y hst ^ 2 * Real.exp (a * y)) ≤
          C * Real.exp (a * x) / Real.sqrt (t - s) := by
  refine ⟨Real.exp (T * a ^ 2 / 4) / (2 * Real.sqrt Real.pi), by positivity, ?_⟩
  intro t s x hst hT hx
  let r := t - s
  have hr : 0 < r := sub_pos.mpr hst
  -- The squared free density is a scaled Gaussian at half the time gap.
  let v : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hv : v ≠ 0 := by
    intro h
    have hz : r / 2 = 0 := congrArg NNReal.toReal h
    linarith
  have hfree (y : ℝ) :
      heat r (x - y) ^ 2 * Real.exp (a * y) =
        (2 * Real.sqrt Real.pi * Real.sqrt r)⁻¹ *
          (gaussianPDFReal 0 v (x - y) * Real.exp (a * y)) := by
    have hhalf : heat (r / 2) (x - y) = gaussianPDFReal 0 v (x - y) :=
      heat_eq_centered_gaussianPDFReal (half_pos hr) (x - y)
    rw [heat_sq_eq_mul_half_time hr, hhalf, mul_assoc]
  obtain ⟨htilt, hmoment⟩ := GaussianAnalysis.integral_gaussianPDFReal_sub_mul_exp v hv a x
  have hfree_int : Integrable (fun y => heat r (x - y) ^ 2 * Real.exp (a * y)) := by
    simpa only [hfree] using htilt.const_mul (2 * Real.sqrt Real.pi * Real.sqrt r)⁻¹
  have hmeas : AEStronglyMeasurable (fun y => GPlus t x s y hst ^ 2 * Real.exp (a * y))
      (volume.restrict (Ioi 0)) :=
    (((measurable_GPlus_space t x s hst).pow_const 2).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hle : (fun y => GPlus t x s y hst ^ 2 * Real.exp (a * y)) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun y => heat r (x - y) ^ 2 * Real.exp (a * y)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    obtain ⟨hpos, hbound⟩ := GPlus_nonneg_le_heat hst hx (mem_Ioi.mp hy).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hbound _) (Real.exp_pos _).le
  have hint : IntegrableOn (fun y => GPlus t x s y hst ^ 2 * Real.exp (a * y)) (Ioi 0) := by
    refine hfree_int.integrableOn.mono' hmeas ?_
    filter_upwards [hle] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      using hy
  refine ⟨hint, ?_⟩
  -- Enlarge the spatial integration region and bound the time factor uniformly.
  calc
    _ ≤ ∫ y in Ioi (0 : ℝ), heat r (x - y) ^ 2 * Real.exp (a * y) :=
      integral_mono_ae hint hfree_int.integrableOn hle
    _ ≤ ∫ y : ℝ, heat r (x - y) ^ 2 * Real.exp (a * y) :=
      setIntegral_le_integral hfree_int
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    _ = (2 * Real.sqrt Real.pi * Real.sqrt r)⁻¹ * Real.exp (a * x + r * a ^ 2 / 4) := by
      simp only [hfree, integral_const_mul, hmoment]
      change _ * Real.exp (a * x + r / 2 * a ^ 2 / 2) = _
      ring_nf
    _ ≤ Real.exp (T * a ^ 2 / 4) / (2 * Real.sqrt Real.pi) *
        Real.exp (a * x) / Real.sqrt r := by
      rw [Real.exp_add]
      have htime : Real.exp (r * a ^ 2 / 4) ≤ Real.exp (T * a ^ 2 / 4) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hT (sq_nonneg a)) (by norm_num))
      convert mul_le_mul_of_nonneg_left htime
        (show 0 ≤ (2 * Real.sqrt Real.pi * Real.sqrt r)⁻¹ * Real.exp (a * x) by positivity) using 1
      · ring
      · simp only [div_eq_mul_inv, mul_inv]
        ring

/-- The integrand of Dunlap–Sørensen `eq:stochtermconverges` is jointly
measurable by `GPlus_eq_reflection` and joint measurability of the field. -/
theorem measurable_killedWalshIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {σ : HalfLineSign} {U : halfLineDomain σ → Ω → ℝ}
    (hU : Measurable (fun q : Ω × halfLineDomain σ => U q.2 q.1))
    (p : halfLineInterior σ) :
    Measurable (killedWalshIntegrand σ U p) := by
  let A : Set (Ω × (ℝ × ℝ)) :=
    {q | q.2.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2.2}
  have hA : MeasurableSet A :=
    (measurableSet_Ioo.preimage (measurable_fst.comp measurable_snd)).inter
      (measurableSet_Ioi.preimage (measurable_const.mul (measurable_snd.comp measurable_snd)))
  have ht (q : A) : q.1.2.1 < p.1.1.1 := q.2.1.2
  have hy (q : A) : 0 ≤ σ.1 * q.1.2.2 := q.2.2.le
  have ht0 (q : A) : 0 < q.1.2.1 := q.2.1.1
  let read (q : A) : halfLineDomain σ :=
    ⟨q.1.2, (ht0 q).le, hy q, fun e => (ht0 q).ne' (congrArg Prod.fst e)⟩
  have hr : Measurable read := (measurable_snd.comp measurable_subtype_coe).subtype_mk
  let x := σ.1 * p.1.1.2
  let t := p.1.1.1
  have hK : Measurable (fun q : A => GPlus t x q.1.2.1 (σ.1 * q.1.2.2) (ht q)) := by
    have heq (q : A) : GPlus t x q.1.2.1 (σ.1 * q.1.2.2) (ht q) =
        heat (t - q.1.2.1) (x - σ.1 * q.1.2.2) -
          heat (t - q.1.2.1) (x + σ.1 * q.1.2.2) := by
      rw [GPlus_eq_reflection, ite_eq_left ⟨p.2.2.le, hy q⟩, mul_one]
    simp only [heq]
    exact (measurable_heat.comp (f := fun q : A => (t - q.1.2.1, x - σ.1 * q.1.2.2))
      (by fun_prop)).sub (measurable_heat.comp
        (f := fun q : A => (t - q.1.2.1, x + σ.1 * q.1.2.2)) (by fun_prop))
  have h := (hK.mul (hU.comp ((measurable_fst.comp measurable_subtype_coe).prodMk hr))).dite
    (g := fun _ => (0 : ℝ)) measurable_const hA
  exact h

/-- The spatial majorant of KS-E43 for `eq:secondmomentintegrals` in the
coordinates of either signed half-line. -/
theorem GPlus_signed_weighted_square {a T : ℝ} {C : ℝ}
    (hC : ∀ (t s x : ℝ) (hst : s < t), t - s ≤ T → 0 ≤ x →
      IntegrableOn (fun y => GPlus t x s y hst ^ 2 * Real.exp (a * y)) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), GPlus t x s y hst ^ 2 * Real.exp (a * y)) ≤
        C * Real.exp (a * x) / Real.sqrt (t - s))
    (σ : HalfLineSign) {t s x : ℝ} (hst : s < t) (hT : t - s ≤ T) (hx : 0 ≤ σ.1 * x) :
    IntegrableOn
      (fun y => GPlus t (σ.1 * x) s (σ.1 * y) hst ^ 2 * Real.exp (a * (σ.1 * y)))
      {y | 0 < σ.1 * y} ∧
    (∫ y in {y | 0 < σ.1 * y},
      GPlus t (σ.1 * x) s (σ.1 * y) hst ^ 2 * Real.exp (a * (σ.1 * y))) ≤
        C * Real.exp (a * (σ.1 * x)) / Real.sqrt (t - s) := by
  obtain ⟨hint, hbound⟩ := hC t s (σ.1 * x) hst hT hx
  rcases σ.2 with hσ | hσ
  · simp only [hσ, one_mul] at hint hbound ⊢
    exact ⟨hint, hbound⟩
  · let f := fun y => GPlus t (σ.1 * x) s y hst ^ 2 * Real.exp (a * y)
    have hp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hi := (hp.integrableOn_comp_preimage measurableEmbedding_neg (f := f)
      (s := Ioi 0)).mpr hint
    have he := hp.setIntegral_preimage_emb measurableEmbedding_neg f (Ioi 0)
    have hb := he.trans_le hbound
    simp only [f, hσ, neg_one_mul] at hi hb ⊢
    exact ⟨hi, hb⟩

/-- The time majorant in KS-E43 and Dunlap–Sørensen `eq:secondmomentintegrals`. -/
theorem integrableOn_and_integral_inv_sqrt_gap {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s => (Real.sqrt (t - s))⁻¹) (Ioo 0 t) ∧
      (∫ s in Ioo (0 : ℝ) t, (Real.sqrt (t - s))⁻¹) = 2 * Real.sqrt t := by
  have hr := (intervalIntegral.integrableOn_Ioo_rpow_iff ht (s := -(1 / 2 : ℝ))).mpr
    (by norm_num)
  have hpre : (fun s => t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left t
  have hemb := (MeasurableEquiv.subLeft t).measurableEmbedding
  have hc := hmp.integrableOn_comp_preimage hemb
    (f := fun s => s ^ (-(1 / 2) : ℝ)) (s := Ioo 0 t)
  rw [hpre] at hc
  have he : ((fun s => s ^ (-(1 / 2) : ℝ)) ∘ (fun s => t - s)) =ᵐ[volume.restrict (Ioo 0 t)]
      fun s => (Real.sqrt (t - s))⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    rw [Function.comp_apply, Real.rpow_neg (sub_nonneg.mpr hs.2.le), Real.sqrt_eq_rpow]
  have h_int := hmp.setIntegral_preimage_emb hemb (fun s => s ^ (-(1 / 2) : ℝ)) (Ioo 0 t)
  rw [hpre] at h_int
  refine ⟨(hc.mpr hr).congr he, (integral_congr_ae he.symm).trans (h_int.trans ?_)⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
  norm_num [Real.zero_rpow]
  ring

/-- The square-integrability estimate for the killed Walsh term in
Dunlap–Sørensen, `eq:secondmomentintegrals` (KS-E43), using
`GPlus_weighted_square_integral_le`. -/
theorem killedWalshIntegrand_sq_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σ : HalfLineSign) (θ T : ℝ) :
    ∃ K > (0 : ℝ), ∀ (U : halfLineDomain σ → Ω → ℝ),
      Measurable (fun q : Ω × halfLineDomain σ => U q.2 q.1) →
      ∀ b : ℝ → ℝ, Measurable b → (∃ C : ℝ, ∀ s ∈ Ioc 0 T, 0 ≤ b s ∧ b s ≤ C) →
      (∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        Integrable (fun ω => |U p.1 ω| ^ 2) P ∧
        (∫ ω, |U p.1 ω| ^ 2 ∂P) ≤ b p.1.1.1 * Real.exp (2 * σ.1 * θ * p.1.1.2)) →
      ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        IntegrableOn (fun s => b s / Real.sqrt (p.1.1.1 - s)) (Ioo 0 p.1.1.1) ∧
        Integrable (fun z => killedWalshIntegrand σ U p z ^ 2) (P.prod (volume : Measure (ℝ × ℝ))) ∧
        (∫ z, killedWalshIntegrand σ U p z ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ≤
          K * Real.exp (2 * σ.1 * θ * p.1.1.2) *
            (∫ s in Ioo 0 p.1.1.1, b s / Real.sqrt (p.1.1.1 - s)) := by
  let a := 2 * θ
  obtain ⟨K, hKpos, hK⟩ := GPlus_weighted_square_integral_le a T
  refine ⟨K, hKpos, ?_⟩
  rintro U hU b hb ⟨C, hC⟩ hm p hp
  let t := p.1.1.1
  let x := p.1.1.2
  let F := killedWalshIntegrand σ U p
  let Q : Measure (ℝ × ℝ) := volume
  let M := fun q : ℝ × ℝ => ∫ ω, F (ω, q) ^ 2 ∂P
  have hF2 : Measurable (fun z => F z ^ 2) := (measurable_killedWalshIntegrand hU p).pow_const 2
  have hM : Measurable M := hF2.stronglyMeasurable.integral_prod_left.measurable
  have hMpos q : 0 ≤ M q := integral_nonneg fun _ => sq_nonneg _
  -- Pointwise second moments control the spatial sections of the squared integrand.
  have hsection (q : ℝ × ℝ) :
      Integrable (fun ω => F (ω, q) ^ 2) P ∧
        M q ≤ if h : q.1 ∈ Ioo 0 t ∧ 0 < σ.1 * q.2 then
          b q.1 * (GPlus t (σ.1 * x) q.1 (σ.1 * q.2) h.1.2 ^ 2 *
            Real.exp (a * (σ.1 * q.2))) else 0 := by
    by_cases h : q.1 ∈ Ioo 0 t ∧ 0 < σ.1 * q.2
    · let r : halfLineInterior σ :=
        ⟨⟨q, h.1.1.le, h.2.le, fun e => h.1.1.ne' (congrArg Prod.fst e)⟩, h.1.1, h.2⟩
      obtain ⟨hi, hbound⟩ := hm r (h.1.2.le.trans hp)
      simp only [sq_abs] at hi hbound
      let k := GPlus t (σ.1 * x) q.1 (σ.1 * q.2) h.1.2
      have he : (fun ω => F (ω, q) ^ 2) = fun ω => k ^ 2 * U r.1 ω ^ 2 := by
        funext ω
        unfold F killedWalshIntegrand
        rw [dite_eq_left h, mul_pow]
      rw [he, dite_eq_left h]
      refine ⟨hi.const_mul _, ?_⟩
      change (∫ ω, F (ω, q) ^ 2 ∂P) ≤ _
      rw [he, integral_const_mul]
      have hes : a * (σ.1 * q.2) = 2 * σ.1 * θ * r.1.1.2 := by
        dsimp only [a, r]
        ring
      rw [hes]
      exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans_eq (by dsimp only [k, r]; ring)
    · have he : (fun ω => F (ω, q) ^ 2) = fun _ => (0 : ℝ) := by
        funext ω
        unfold F killedWalshIntegrand
        rw [dite_eq_right h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [dite_eq_right h]
      simp [M, he]
  -- Integrate the spatial bound and then the inverse square-root time envelope.
  have hspace (s : ℝ) : Integrable (fun y => M (s, y)) ∧
      (∫ y : ℝ, M (s, y)) ≤
        (Ioo 0 t).indicator (fun r => K * Real.exp (a * (σ.1 * x)) * (b r / Real.sqrt (t - r))) s := by
    by_cases hs : s ∈ Ioo 0 t
    · let B : Set ℝ := {y | 0 < σ.1 * y}
      have hB : MeasurableSet B :=
        measurableSet_Ioi.preimage (measurable_const.mul measurable_id)
      let major := fun y => GPlus t (σ.1 * x) s (σ.1 * y) hs.2 ^ 2 *
        Real.exp (a * (σ.1 * y))
      obtain ⟨hi, hb⟩ := GPlus_signed_weighted_square hK σ hs.2
        (by linarith [hs.1, show t ≤ T from hp]) p.2.2.le
      have hi' : Integrable (B.indicator (fun y => b s * major y)) :=
        (integrable_indicator_iff hB).mpr (hi.const_mul _)
      have hle (y : ℝ) : M (s, y) ≤ B.indicator (fun y => b s * major y) y := by
        by_cases hy : y ∈ B
        · have h : (s, y).1 ∈ Ioo 0 t ∧ 0 < σ.1 * (s, y).2 := ⟨hs, hy⟩
          simpa only [Set.indicator_of_mem hy, dite_eq_left h] using (hsection (s, y)).2
        · have h : ¬ ((s, y).1 ∈ Ioo 0 t ∧ 0 < σ.1 * (s, y).2) := fun hg => hy hg.2
          simpa only [Set.indicator_of_notMem hy, dite_eq_right h] using (hsection (s, y)).2
      have hMi : Integrable (fun y => M (s, y)) :=
        hi'.mono' (hM.comp measurable_prodMk_left).aestronglyMeasurable
          (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hMpos _)] using hle y)
      refine ⟨hMi, (integral_mono hMi hi' hle).trans ?_⟩
      rw [integral_indicator hB, integral_const_mul, Set.indicator_of_mem hs]
      calc
        _ ≤ b s * (K * Real.exp (a * (σ.1 * x)) / Real.sqrt (t - s)) :=
          mul_le_mul_of_nonneg_left hb (hC s ⟨hs.1, hs.2.le.trans hp⟩).1
        _ = _ := by ring
    · have he : (fun y => M (s, y)) = fun _ => (0 : ℝ) := by
        funext y
        have hl := (hsection (s, y)).2
        rw [dite_eq_right (fun h => hs h.1)] at hl
        exact le_antisymm hl (hMpos (s, y))
      simp [he, hs]
  have hgap : IntegrableOn (fun s => b s / Real.sqrt (t - s)) (Ioo 0 t) := by
    refine ((integrableOn_and_integral_inv_sqrt_gap p.2.1).1.const_mul C).mono'
      (hb.div (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    obtain ⟨hs0, hsC⟩ := hC s ⟨hs.1, hs.2.le.trans hp⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b s / Real.sqrt (t - s)), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hsC (Real.sqrt_nonneg _)
  let A := K * Real.exp (a * (σ.1 * x))
  have hmaj := (integrable_indicator_iff measurableSet_Ioo).mpr (hgap.const_mul A)
  have htime : Integrable (fun s => ∫ y : ℝ, M (s, y)) := by
    refine hmaj.mono'
      (hM.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    have hnonneg : 0 ≤ ∫ y : ℝ, M (s, y) := integral_nonneg fun y => hMpos (s, y)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using (hspace s).2
  have hMQ : Integrable M ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (integrable_prod_iff hM.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => (hspace s).1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hMpos _)] using htime
  have hint : Integrable (fun z => F z ^ 2) (P.prod Q) := by
    refine (integrable_prod_iff' hF2.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun q => (hsection q).1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F _)), M, Q, Measure.volume_eq_prod ℝ ℝ] using hMQ
  refine ⟨hgap, hint, ?_⟩
  change (∫ z, F z ^ 2 ∂(P.prod Q)) ≤ _
  rw [integral_prod_symm _ hint]
  change (∫ q, M q ∂Q) ≤ _
  rw [show Q = (volume : Measure ℝ).prod (volume : Measure ℝ) from Measure.volume_eq_prod ℝ ℝ,
    integral_prod _ hMQ]
  calc
    _ ≤ ∫ s, (Ioo 0 t).indicator (fun r => A * (b r / Real.sqrt (t - r))) s :=
      integral_mono htime hmaj fun s => (hspace s).2
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo, integral_const_mul]
      congr 3
      dsimp only [A, a, x]; congr 2; ring

/-- The killed Walsh integrand of `eq:secondmomentintegrals` belongs to
product L² by `killedWalshIntegrand_sq_integral_le`. -/
theorem memLp_killedWalshIntegrand {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (σ : HalfLineSign) (θ : ℝ) (U : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineField P W σ U) (hmoment : HasHalfLineSecondMomentBound P σ θ U)
    (p : halfLineInterior σ) :
    MemLp (killedWalshIntegrand σ U p) 2 (P.prod (volume : Measure (ℝ × ℝ))) := by
  obtain ⟨_, _, hK⟩ := killedWalshIntegrand_sq_integral_le P σ θ p.1.1.1
  obtain ⟨C, hC⟩ := hmoment p.1.1.1 p.2.1
  exact (memLp_two_iff_integrable_sq
    (measurable_killedWalshIntegrand hU.1 p).aestronglyMeasurable).mpr
    (hK U hU.1 (fun _ => max C 0) measurable_const
      ⟨max C 0, fun _ _ => ⟨le_max_right _ _, le_rfl⟩⟩ (fun q hq =>
        ⟨(hC q hq).1, (hC q hq).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩) p le_rfl).2.1

/-- The Picard seed uses the initial convolution in Dunlap–Sørensen
`eq:dettermconverges` and the prescribed values in `eq:hlSHE-ic` and
`eq:hlSHE-bc`. Its second moments have a finite-horizon exponential bound. -/
theorem exists_halfLinePicardInitial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (σ : HalfLineSign) (θ : ℝ) :
    ∃ U : halfLineDomain σ → Ω → ℝ,
      IsHalfLineField P W σ U ∧ HasHalfLineSecondMomentBound P σ θ U ∧
      HasHalfLineTraces σ θ U ∧ ∀ (p : halfLineInterior σ) (ω : Ω),
        IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧
        U p.1 ω = ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y := by
  classical
  let B : Set ℝ := {y | 0 < σ.1 * y}
  let S : Set (halfLineDomain σ) := {p | 0 < p.1.1 ∧ 0 < σ.1 * p.1.2}
  let Initial := fun p : halfLineInterior σ => ∫ y in B, killedInitialIntegrand σ θ p y
  let value := fun p : halfLineDomain σ =>
    if h : p ∈ S then Initial ⟨p, h⟩ else
      if p.1.1 = 0 then Real.exp (σ.1 * θ * p.1.2) else 0
  have hS : MeasurableSet S :=
    (measurableSet_Ioi.preimage (measurable_fst.comp measurable_subtype_coe)).inter
      (measurableSet_Ioi.preimage (measurable_const.mul (measurable_snd.comp measurable_subtype_coe)))
  have ht0 : MeasurableSet {p : halfLineDomain σ | p.1.1 = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage (measurable_fst.comp measurable_subtype_coe)
  -- Measurability of the initial term follows by the measurable reflected-kernel formula.
  have hIni : Measurable Initial := by
    have he (z : halfLineInterior σ × ℝ) :
        killedInitialIntegrand σ θ z.1 z.2 =
          (heat z.1.1.1.1 (σ.1 * z.1.1.1.2 - σ.1 * z.2) -
            heat z.1.1.1.1 (σ.1 * z.1.1.1.2 + σ.1 * z.2)) *
            (if 0 ≤ σ.1 * z.2 then 1 else 0) * Real.exp (σ.1 * θ * z.2) := by
      unfold killedInitialIntegrand
      simp only [GPlus_eq_reflection, G, sub_zero, z.1.2.2.le, true_and]
    have hkernel : Measurable (fun z : halfLineInterior σ × ℝ =>
        killedInitialIntegrand σ θ z.1 z.2) := by
      simp only [he]
      have hcut : Measurable (fun z : halfLineInterior σ × ℝ =>
          if 0 ≤ σ.1 * z.2 then (1 : ℝ) else 0) := by
        apply Measurable.ite _ measurable_const measurable_const
        exact measurableSet_Ici.preimage (measurable_const.mul measurable_snd)
      exact (((measurable_heat.comp (f := fun z : halfLineInterior σ × ℝ =>
        (z.1.1.1.1, σ.1 * z.1.1.1.2 - σ.1 * z.2)) (by fun_prop)).sub
        (measurable_heat.comp (f := fun z : halfLineInterior σ × ℝ =>
          (z.1.1.1.1, σ.1 * z.1.1.1.2 + σ.1 * z.2)) (by fun_prop))).mul hcut).mul
        (Real.continuous_exp.measurable.comp (by fun_prop))
    exact (hkernel.stronglyMeasurable.integral_prod_right' (ν := volume.restrict B)).measurable
  have hval : Measurable value :=
    hIni.dite (s := S) (g := fun p : (Sᶜ : Set (halfLineDomain σ)) =>
      if p.1.1.1 = 0 then Real.exp (σ.1 * θ * p.1.1.2) else 0)
      (Measurable.ite (ht0.preimage measurable_subtype_coe)
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd.comp
            (measurable_subtype_coe.comp measurable_subtype_coe)))) measurable_const) hS
  refine ⟨fun p _ => value p, ⟨hval.comp measurable_snd, fun _ => measurable_const⟩, ?_, ?_, ?_⟩
  · intro T hT
    refine ⟨Real.exp (T * (σ.1 * θ) ^ 2), ?_⟩
    intro p hp
    have hpS : p.1 ∈ S := p.2
    have hv : value p.1 = Initial p := by unfold value; rw [dite_eq_left hpS]
    have hpositive : 0 ≤ Initial p := by
      apply integral_nonneg_of_ae
      have hB : MeasurableSet B :=
        measurableSet_Ioi.preimage (measurable_const.mul (measurable_id : Measurable (id : ℝ → ℝ)))
      filter_upwards [ae_restrict_mem (μ := volume) hB] with y hy
      have hy' : 0 < σ.1 * y := hy
      exact mul_nonneg (GPlus_nonneg_le_heat p.2.1 p.2.2.le hy'.le).1 (Real.exp_pos _).le
    have hbound := (killedInitialIntegrand_integrableOn_and_integral_le σ θ p).2
    refine ⟨integrable_const _, ?_⟩
    simp only [sq_abs, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hv]
    calc
      _ ≤ Real.exp (σ.1 * θ * p.1.1.2 + p.1.1.1 * (σ.1 * θ) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ hpositive hbound _
      _ = Real.exp (p.1.1.1 * (σ.1 * θ) ^ 2) * Real.exp (2 * σ.1 * θ * p.1.1.2) := by
        rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp (sq_nonneg _))) (Real.exp_pos _).le
  · intro p _
    constructor
    · intro ht
      have hn : p ∉ S := fun h => h.1.ne' ht
      simp only [value, dite_eq_right hn, ite_eq_left ht]
    · intro hx
      have hn : p ∉ S := fun h => h.2.ne' (by rw [hx, mul_zero])
      have ht : p.1.1 ≠ 0 := by
        intro he
        exact p.2.2.2 (Prod.ext he hx)
      simp only [value, dite_eq_right hn, ite_eq_right ht]
  · intro p _
    have hp : p.1 ∈ S := p.2
    exact ⟨(killedInitialIntegrand_integrableOn_and_integral_le σ θ p).1,
      by change value p.1 = Initial p; unfold value; rw [dite_eq_left hp]⟩

private theorem tendsto_toLp_of_dominated {A B : Type*} [MeasurableSpace B]
    {μ : Measure B} {l : Filter A} [l.IsCountablyGenerated]
    {f : A → B → ℝ} {g bound : B → ℝ} (hf : ∀ a, MemLp (f a) 2 μ) (hg : MemLp g 2 μ)
    (hb : Integrable (fun z => bound z ^ 2) μ)
    (hbound : ∀ a, ∀ᵐ z ∂μ, ‖f a z - g z‖ ≤ bound z)
    (hlim : ∀ᵐ z ∂μ, Tendsto (fun a => f a z) l (𝓝 (g z))) :
    Tendsto (fun a => (hf a).toLp (f a)) l (𝓝 (hg.toLp g)) := by
  have hnorm (a : A) : dist ((hf a).toLp (f a)) (hg.toLp g) =
      Real.sqrt (∫ z, (f a z - g z) ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [(hf a).coeFn_toLp, hg.coeFn_toLp, Lp.coeFn_sub ((hf a).toLp (f a)) (hg.toLp g)]
      with z hz hw hsub
    simp only [hsub, Pi.sub_apply, hz, hw, Real.inner_apply, pow_two]
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  simp only [hnorm]
  have h := tendsto_integral_filter_of_dominated_convergence (l := l)
    (F := fun a z => (f a z - g z) ^ 2) (f := fun _ : B => (0 : ℝ)) (fun z => bound z ^ 2)
    (.of_forall fun a => (((hf a).sub hg).aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable)
    (.of_forall fun a => (hbound a).mono fun z hz => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f a z - g z)), sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) hz 2)
    hb (hlim.mono fun z hz => by simpa using (hz.sub (tendsto_const_nhds (x := g z))).pow 2)
  simpa only [Function.comp_def, integral_zero, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto _).comp h

/-- Truncation and dominated convergence give strong measurability of the square-integrable
sections. This supplies the L²-valued kernel family for `eq:secondmomentintegrals`. -/
theorem stronglyMeasurable_toLp_of_continuousAt_ae {A B : Type*}
    [TopologicalSpace A] [FirstCountableTopology A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] {μ : Measure B} [SigmaFinite μ]
    {f : A → B → ℝ} (hm : ∀ a, Measurable (f a)) (hf : ∀ a, MemLp (f a) 2 μ)
    (hc : ∀ a, ∀ᵐ z ∂μ, ContinuousAt (fun b => f b z) a) :
    StronglyMeasurable (fun a => (hf a).toLp (f a)) := by
  classical
  let S := spanningSets μ
  let clip := fun (n : ℕ) (r : ℝ) => max (-(n : ℝ)) (min (n : ℝ) r)
  let F := fun n a => (S n).indicator (fun z => clip n (f a z))
  have hclip (n : ℕ) (a : A) (z : B) :
      ‖F n a z‖ ≤ (S n).indicator (fun _ => (n : ℝ)) z ∧ ‖F n a z‖ ≤ ‖f a z‖ := by
    by_cases hz : z ∈ S n
    · simp only [F, indicator_of_mem hz, Real.norm_eq_abs, abs_le]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      exact ⟨⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩,
        ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (f a z)]) (neg_abs_le _)),
          max_le (by linarith [abs_nonneg (f a z)]) ((min_le_right ..).trans (le_abs_self _))⟩⟩
    · simp [F, hz]
  have hb (n : ℕ) : MemLp ((S n).indicator (fun _ : B => (n : ℝ))) 2 μ :=
    memLp_indicator_const _ (measurableSet_spanningSets μ n) _ (.inr (measure_spanningSets_lt_top μ n).ne)
  have hF (n : ℕ) (a : A) : MemLp (F n a) 2 μ := by
    have hmF : Measurable (F n a) := by
      dsimp only [F, clip]
      refine Measurable.indicator ?_ (measurableSet_spanningSets μ n)
      exact (measurable_const (a := -(n : ℝ))).max (measurable_const.min (hm a))
    exact (hb n).of_le hmF.aestronglyMeasurable (.of_forall fun z => ((hclip n a z).1).trans (le_abs_self _))
  -- On a finite-measure set, the clipped sections have a common square-integrable bound.
  have hcont (n : ℕ) : Continuous (fun a => (hF n a).toLp (F n a)) := by
    refine continuous_iff_continuousAt.mpr fun a => tendsto_toLp_of_dominated
      (hF n) (hF n a) (bound := fun z => 2 * (S n).indicator (fun _ => (n : ℝ)) z) ?_ ?_ ?_
    · simpa only [mul_pow] using
        ((memLp_two_iff_integrable_sq (hb n).aestronglyMeasurable).1 (hb n)).const_mul ((2 : ℝ) ^ 2)
    · exact fun b => .of_forall fun z => (norm_sub_le _ _).trans
        (by linarith [(hclip n b z).1, (hclip n a z).1])
    · filter_upwards [hc a] with z hz
      by_cases hzS : z ∈ S n
      · simpa only [F, indicator_of_mem hzS] using (continuousAt_const.max
          (continuousAt_const.min hz) : ContinuousAt (fun b => clip n (f b z)) a)
      · simp only [F, indicator_of_notMem hzS, tendsto_const_nhds]
  -- Remove the truncation using the original section at each terminal point.
  refine stronglyMeasurable_of_tendsto atTop (fun n => (hcont n).stronglyMeasurable) ?_
  rw [tendsto_pi_nhds]
  intro a
  refine tendsto_toLp_of_dominated (fun n => hF n a) (hf a)
    (bound := fun z => 2 * ‖f a z‖) ?_ ?_ ?_
  · simpa only [mul_pow, Real.norm_eq_abs, sq_abs] using
      ((memLp_two_iff_integrable_sq (hf a).aestronglyMeasurable).1 (hf a)).const_mul ((2 : ℝ) ^ 2)
  · exact fun n => .of_forall fun z => (norm_sub_le _ _).trans (by linarith [(hclip n a z).2])
  · refine .of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_spanningSets μ z,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖f a z‖] with n hz hn
    have h := abs_le.mp (show |f a z| ≤ (n : ℝ) from hn)
    simp only [F, indicator_of_mem (show z ∈ S n from hz), clip, min_eq_right h.2, max_eq_right h.1]
end PathLaws.KS
end
