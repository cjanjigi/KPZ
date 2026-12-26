module

public import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionMeasurableAux2
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.MeasureTheory.MomentKernelFibers
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import GaussianAnalysis.Frozen.BI.A3JointRepresentative.ExistsJointlyMeasurableRepresentative
import PathLaws.Frozen.KS.HalfLineSHE.HalfLineMildSolutionExists
import GreensCDRP.Analysis.HeatMeasurable
import KPZInvariance.Chaos.KernelGapIntegrals
import PathLaws.Frozen.BI.P8KilledHalfLine.KilledHalfLineDensitySubprobability
import PathLaws.Frozen.KS.BridgeReflection.GPlusEqReflection
import GreensCDRP.Walsh.Defs
import PathLaws.Frozen.KS.HalfLineSHE.KilledInitialIntegrand

/-! The killed-kernel bounds, half-kernel mass bound, and norm conversions overlap
with the uniqueness and existence providers. Those providers cannot be imported
under the provider rule; this duplication is logged for cleanup. -/

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set Topology
open scoped ENNReal

local notation "Q" => (volume : Measure (ℝ × ℝ))

private theorem enorm_sq (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

private theorem lintegral_enorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num) hf).symm

private theorem killed_kernel_bounds (σ : HalfLineSign) (t x s y : ℝ) (hst : s < t)
    (hx : 0 ≤ σ.1 * x) (hy : 0 ≤ σ.1 * y) :
    0 ≤ GPlus t (σ.1 * x) s (σ.1 * y) hst ∧
      GPlus t (σ.1 * x) s (σ.1 * y) hst ≤ heat (t - s) (x - y) := by
  refine ⟨(PathLaws.killedHalfLineDensity_subprobability _ _).1 _, ?_⟩
  rw [GPlus_eq_reflection, ite_eq_left ⟨hx, hy⟩, mul_one]
  have hsym : heat (t - s) (σ.1 * x - σ.1 * y) = heat (t - s) (x - y) := by
    rcases σ.2 with hσ | hσ
    · simp only [hσ, one_mul]
    · simp only [hσ, neg_one_mul]
      rw [show -x - -y = y - x by ring, heat_sub_comm]
  change heat (t - s) (σ.1 * x - σ.1 * y) -
    heat (t - s) (σ.1 * x + σ.1 * y) ≤ _
  rw [hsym]
  exact sub_le_self _ (HeatKernel.heat_nonneg _ _)

private theorem half_kernel_mass (t : ℝ) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal
      ((2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ * Real.exp (-(t - s)))) ≤ 1 / 2 := by
  let k : ℝ → ℝ := fun u => (2 * Real.sqrt Real.pi)⁻¹ *
    (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))
  have hk (u : ℝ) (hu : 0 < u) :
      (2 * Real.sqrt Real.pi * Real.sqrt u)⁻¹ * Real.exp (-u) = k u := by
    simp only [k, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, mul_inv, mul_assoc]
  have hi : IntegrableOn k (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := -(1 / 2 : ℝ)) (p := 1) (b := 1) (by norm_num) one_pos one_pos
    simp only [Real.rpow_one, neg_one_mul] at h
    exact h.const_mul _
  have hv : (∫ u in Ioi (0 : ℝ), k u) = 1 / 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1)
      (by norm_num) one_pos
    norm_num [Real.Gamma_one_half_eq] at h
    change (∫ u in Ioi (0 : ℝ), (2 * Real.sqrt Real.pi)⁻¹ *
      (u ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) = 1 / 2
    rw [integral_const_mul, h]
    field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
  calc
    _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (k (t - s)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs => congrArg ENNReal.ofReal
        (hk _ (sub_pos.mpr hs.2))
    _ ≤ ∫⁻ s in (fun s : ℝ => t - s) ⁻¹' Ioi 0, ENNReal.ofReal (k (t - s)) :=
      lintegral_mono_set fun s hs => sub_pos.mpr hs.2
    _ = ∫⁻ u in Ioi 0, ENNReal.ofReal (k u) :=
      (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage_emb
        (Homeomorph.subLeft t).measurableEmbedding (fun u => ENNReal.ofReal (k u)) (Ioi 0)
    _ = 1 / 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi, hv]
      · norm_num [ENNReal.ofReal_div_of_pos]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)

private noncomputable def picardWeight (a : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((a ^ 2 / 4 + 1) * q.1 + a * q.2))

-- The square of the majorizing heat kernel has weighted time mass at most one half.
private theorem weighted_heat_square (a t x : ℝ) :
    (∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) *
      picardWeight a (s, y)) ≤ (1 / 2) * picardWeight a (t, x) := by
  have hspace (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * picardWeight a (s, y)) =
        picardWeight a (t, x) * ENNReal.ofReal
          ((2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ * Real.exp (-(t - s))) := by
    let r := a ^ 2 / 4 + 1
    obtain ⟨hi, hv⟩ := KPZInvariance.heat_sq_integral_exp (t - s) x a (sub_pos.mpr hs.2)
    calc
      _ = ENNReal.ofReal (Real.exp (r * s)) *
          (∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2 * Real.exp (a * y))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        simp only [picardWeight, r, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_mul (sq_nonneg _)]
        ac_rfl
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity), hv,
          Real.sqrt_mul Real.pi_pos.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          picardWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        have hcoef : (2 * (Real.sqrt Real.pi * Real.sqrt (t - s)))⁻¹ =
            (2 * Real.sqrt Real.pi * Real.sqrt (t - s))⁻¹ := by rw [mul_assoc]
        rw [hcoef, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        conv_rhs => rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [r]
        ring
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hspace),
    lintegral_const_mul' _ _ (by unfold picardWeight; exact ENNReal.ofReal_ne_top), mul_comm]
  exact mul_le_mul' (half_kernel_mass t) le_rfl

-- The deterministic factor of the killed Walsh integrand, extended by zero off its support.
private noncomputable def picardKernel (σ : HalfLineSign) (p : halfLineInterior σ)
    (q : ℝ × ℝ) : ℝ :=
  if h : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2 then
    GPlus p.1.1.1 (σ.1 * p.1.1.2) q.1 (σ.1 * q.2) h.1.2 else 0

private theorem measurable_picardKernel (σ : HalfLineSign) :
    Measurable (fun z : halfLineInterior σ × (ℝ × ℝ) => picardKernel σ z.1 z.2) := by
  let A : Set (halfLineInterior σ × (ℝ × ℝ)) :=
    {z | z.2.1 ∈ Ioo 0 z.1.1.1.1 ∧ 0 < σ.1 * z.2.2}
  have htime : Measurable (fun z : halfLineInterior σ × (ℝ × ℝ) => z.1.1.1.1) := by fun_prop
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst htime) |>.inter
        (measurableSet_lt measurable_const (measurable_snd.snd.const_mul _))
  let k (z : A) :=
    GPlus z.1.1.1.1.1 (σ.1 * z.1.1.1.1.2) z.1.2.1 (σ.1 * z.1.2.2) z.2.1.2
  have hk : Measurable k := by
    have he (z : A) : k z =
        heat (z.1.1.1.1.1 - z.1.2.1) (σ.1 * z.1.1.1.1.2 - σ.1 * z.1.2.2) -
        heat (z.1.1.1.1.1 - z.1.2.1) (σ.1 * z.1.1.1.1.2 + σ.1 * z.1.2.2) := by
      dsimp only [k]
      rw [GPlus_eq_reflection, ite_eq_left ⟨z.1.1.2.2.le, z.2.2.le⟩, mul_one]
    simp only [show k = _ from funext he]
    exact (measurable_heat.comp
      (f := fun z : A => (z.1.1.1.1.1 - z.1.2.1, σ.1 * z.1.1.1.1.2 - σ.1 * z.1.2.2)) (by fun_prop)).sub
      (measurable_heat.comp
        (f := fun z : A => (z.1.1.1.1.1 - z.1.2.1, σ.1 * z.1.1.1.1.2 + σ.1 * z.1.2.2)) (by fun_prop))
  exact hk.dite (g := fun _ => (0 : ℝ)) measurable_const hA

private theorem weighted_picard_kernel (σ : HalfLineSign) (a : ℝ) (p : halfLineInterior σ) :
    (∫⁻ q, ‖picardKernel σ p q‖ₑ ^ 2 * picardWeight a q ∂Q) ≤
      (1 / 2) * picardWeight a p.1.1 := by
  let t := p.1.1.1
  let x := p.1.1.2
  let H (q : ℝ × ℝ) := ENNReal.ofReal (heat (t - q.1) (x - q.2) ^ 2) * picardWeight a q
  have hm : Measurable H := by
    have hh : Measurable (fun q : ℝ × ℝ => heat (t - q.1) (x - q.2)) :=
      measurable_heat.comp (f := fun q : ℝ × ℝ => (t - q.1, x - q.2)) (by fun_prop)
    exact (hh.pow_const 2).ennreal_ofReal.mul (by unfold picardWeight; fun_prop)
  calc
    _ ≤ ∫⁻ q, (Prod.fst ⁻¹' Ioo 0 t).indicator H q ∂Q := by
      apply lintegral_mono
      intro q
      dsimp only
      by_cases h : q.1 ∈ Ioo 0 t ∧ 0 < σ.1 * q.2
      · unfold picardKernel
        rw [dite_eq_left h, indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioo 0 t from h.1), enorm_sq]
        obtain ⟨h₀, h₁⟩ := killed_kernel_bounds σ t x q.1 q.2 h.1.2 p.2.2.le h.2.le
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h₀ h₁ 2)) le_rfl
      · unfold picardKernel
        rw [dite_eq_right h]
        simp only [enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_le]
    _ ≤ _ := by
      rw [Measure.volume_eq_prod,
        lintegral_prod _ (hm.indicator (measurable_fst measurableSet_Ioo)).aemeasurable]
      have he (s : ℝ) :
          (∫⁻ y, (Prod.fst ⁻¹' Ioo 0 t).indicator H (s, y)) =
            (Ioo 0 t).indicator (fun s => ∫⁻ y, H (s, y)) s := by
        by_cases hs : s ∈ Ioo 0 t <;> simp [hs]
      rw [show (fun s => ∫⁻ y, (Prod.fst ⁻¹' Ioo 0 t).indicator H (s, y)) = _ from funext he,
        lintegral_indicator measurableSet_Ioo]
      exact weighted_heat_square a t x

private theorem mul_fiber_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (D : Ω × (ℝ × ℝ) → ℝ) (hD : Measurable D)
    (k : ℝ × ℝ → ℝ) (hk : Measurable k) :
    (∫⁻ z, ‖k z.2 * D z‖ₑ ^ 2 ∂P.prod Q) =
      ∫⁻ q, ‖k q‖ₑ ^ 2 * (∫⁻ ω, ‖D (ω, q)‖ₑ ^ 2 ∂P) ∂Q := by
  rw [lintegral_prod_symm' (fun z => ‖k z.2 * D z‖ₑ ^ 2) (((hk.comp measurable_snd).mul hD).enorm.pow_const 2)]
  simp_rw [enorm_mul, mul_pow]
  exact lintegral_congr fun q => lintegral_const_mul _ ((hD.comp measurable_prodMk_right).enorm.pow_const 2)

-- Multiplication by the random field pulls deterministic kernel classes into the product L².
private theorem stronglyMeasurable_mul_fibers {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (P : Measure Ω) [SFinite P]
    (D : Ω × (ℝ × ℝ) → ℝ) (hD : Measurable D)
    (hfin : ∀ q, (∫⁻ ω, ‖D (ω, q)‖ₑ ^ 2 ∂P) ≠ ∞)
    (K : A × (ℝ × ℝ) → ℝ) (hK : Measurable K)
    (h : ∀ p, MemLp (fun z => K (p, z.2) * D z) 2 (P.prod Q)) :
    StronglyMeasurable (fun p => (h p).toLp (fun z => K (p, z.2) * D z)) := by
  let m (q : ℝ × ℝ) := ∫⁻ ω, ‖D (ω, q)‖ₑ ^ 2 ∂P
  have hm : Measurable m := (hD.enorm.pow_const 2).lintegral_prod_left'
  -- Use the field’s coordinate second moments as the deterministic reference density.
  let ν := (Q).withDensity m
  have : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' hfin
  have hnorm (k : ℝ × ℝ → ℝ) (hk : Measurable k) :
      eLpNorm (fun z => k z.2 * D z) 2 (P.prod Q) = eLpNorm k 2 ν := by
    apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
    simp only [ENNReal.rpow_ofNat]
    have hkm : Measurable (fun z => k z.2 * D z) := (hk.comp measurable_snd).mul hD
    rw [← lintegral_enorm_sq _ hkm.aestronglyMeasurable,
      ← lintegral_enorm_sq _ hk.aestronglyMeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hm (hk.enorm.pow_const 2), mul_fiber_lintegral P D hD k hk]
    exact lintegral_congr fun _ => mul_comm _ _
  have hν (p : A) : MemLp (fun q => K (p, q)) 2 ν := by
    change eLpNorm (fun q => K (p, q)) 2 ν < ∞
    have hk : Measurable (fun q => K (p, q)) := hK.comp measurable_prodMk_left
    exact (hnorm _ hk).symm.trans_lt (h p)
  let pull (k : Lp ℝ 2 ν) : Lp ℝ 2 (P.prod Q) :=
    MemLp.toLp (fun z => k z.2 * D z)
      (by
        have hk := (Lp.stronglyMeasurable k).measurable
        exact (hnorm _ hk).trans_lt (Lp.memLp k))
  have hpull (k : Lp ℝ 2 ν) : pull k =ᵐ[P.prod Q] fun z => k z.2 * D z :=
    MemLp.coeFn_toLp ..
  have hiso : Isometry pull := by
    intro k l
    rw [Lp.edist_def, Lp.edist_def, ← hnorm _ ((Lp.stronglyMeasurable k).measurable.sub
      (Lp.stronglyMeasurable l).measurable)]
    apply eLpNorm_congr_ae
    filter_upwards [hpull k, hpull l] with z hk hl
    simp only [Pi.sub_apply, hk, hl, sub_mul]
  have he (p : A) : pull ((hν p).toLp (fun q => K (p, q))) = (h p).toLp _ := by
    apply Lp.ext
    refine (hpull _).trans ?_
    have hκ := (ae_withDensity_iff hm).mp (hν p).coeFn_toLp
    have hd (q : ℝ × ℝ) (hq : m q = 0) : ∀ᵐ ω ∂P, D (ω, q) = 0 := by
      filter_upwards [(lintegral_eq_zero_iff ((hD.comp measurable_prodMk_right).enorm.pow_const 2)).mp hq]
        with ω hω
      simpa using hω
    refine EventuallyEq.trans ?_ (h p).coeFn_toLp.symm
    have hset : MeasurableSet {z : Ω × (ℝ × ℝ) | ((hν p).toLp _) z.2 * D z =
        K (p, z.2) * D z} :=
      measurableSet_eq_fun (((Lp.stronglyMeasurable _).measurable.comp measurable_snd).mul hD)
        ((hK.comp (measurable_const.prodMk measurable_snd)).mul hD)
    refine (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm hset).2 ?_)
    filter_upwards [hκ] with q hq
    by_cases hz : m q = 0
    · filter_upwards [hd q hz] with ω hω
      simp only [hω, mul_zero]
    · exact .of_forall fun ω => congrArg (fun k : ℝ => k * D (ω, q)) (hq hz)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  simpa only [Function.comp_def, he] using hiso.continuous.comp_stronglyMeasurable
    (stronglyMeasurable_toLp_fibers ν K hK hν)

private theorem exists_joint_readout {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (Y : A → Lp ℝ 2 P) (hY : StronglyMeasurable Y) :
    ∃ V : A × Ω → ℝ, Measurable V ∧ ∀ a, (fun ω => V (a, ω)) =ᵐ[P] Y a := by
  borelize ↥(Lp ℝ 2 P)
  let E := Submodule.span ℝ (range Y)
  have : TopologicalSpace.SeparableSpace E := (hY.isSeparable_range.span (R := ℝ)).separableSpace
  let y : A → E := fun a => ⟨Y a, Submodule.subset_span (mem_range_self a)⟩
  have hy : Measurable y := hY.measurable.subtype_mk
  obtain ⟨r, hr, he⟩ := GaussianAnalysis.exists_jointly_measurable_representative P E.subtypeL
  exact ⟨fun z => r (y z.1, z.2), hr.measurable.comp
    ((hy.comp measurable_fst).prodMk measurable_snd), fun a => he (y a)⟩

private theorem picard_field {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 Q → Ω → ℝ) (σ : HalfLineSign)
    (B : halfLineDomain σ → Ω → ℝ) (hB : IsHalfLineField P W σ B)
    (g : halfLineInterior σ × Ω → ℝ) (hg : Measurable g)
    (hga : ∀ p : halfLineInterior σ, Measurable[noiseFiltration P W 0 p.1.1.1 p.2.1.le]
      (fun ω => g (p, ω))) :
    IsHalfLineField P W σ (fun p ω =>
      if h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2 then g (⟨p, h⟩, ω) else B p ω) := by
  let S : Set (Ω × halfLineDomain σ) := {z | 0 < z.2.1.1 ∧ 0 < σ.1 * z.2.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_subtype_coe |>.comp measurable_snd)).inter
      (measurableSet_lt measurable_const
        ((measurable_snd.comp measurable_subtype_coe |>.comp measurable_snd).const_mul _))
  refine ⟨?_, fun p => ?_⟩
  · have he : Measurable (fun z : S => g (⟨z.1.2, z.2⟩, z.1.1)) :=
      hg.comp (((measurable_snd.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_fst.comp measurable_subtype_coe))
    exact he.dite (hB.1.comp measurable_subtype_coe) hS
  · by_cases h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2
    · simpa only [dite_eq_left h] using hga ⟨p, h⟩
    · simpa only [dite_eq_right h] using hB.2 p

private theorem walsh_fiber_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 Q → Ω → ℝ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (X : walshDomain P 0 (noiseFiltration P W 0)) :
    (∫⁻ ω, ‖J X ω‖ₑ ^ 2 ∂P) = ∫⁻ z, ‖(X : Lp ℝ 2 (P.prod Q)) z‖ₑ ^ 2 ∂P.prod Q := by
  rw [lintegral_enorm_sq _ (Lp.aestronglyMeasurable _),
    lintegral_enorm_sq _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def, ← Lp.enorm_def,
    LinearIsometry.enorm_map]
  rfl

private theorem picard_fibers {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 Q → Ω → ℝ) (σ : HalfLineSign) (a : ℝ)
    (D : halfLineDomain σ → Ω → ℝ) (hD : IsHalfLineField P W σ D)
    (C : (T : ℝ) → 0 < T → ℝ≥0∞) (hC : ∀ T hT, C T hT ≠ ∞)
    (hb : ∀ T (hT : 0 < T), ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
      (∫⁻ ω, ‖D p.1 ω‖ₑ ^ 2 ∂P) ≤ C T hT * picardWeight a p.1.1) :
    ∃ X : halfLineInterior σ → walshDomain P 0 (noiseFiltration P W 0),
      StronglyMeasurable X ∧ (∀ p,
        ((X p : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] killedWalshIntegrand σ D p) ∧
      ∀ T (hT : 0 < T), ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
        (∫⁻ z, ‖(X p : Lp ℝ 2 (P.prod Q)) z‖ₑ ^ 2 ∂P.prod Q) ≤
          (C T hT * (1 / 2)) * picardWeight a p.1.1 := by
  let S : Set (Ω × (ℝ × ℝ)) := {z | 0 < z.2.1 ∧ 0 < σ.1 * z.2.2}
  let b (z : S) : halfLineDomain σ :=
    ⟨z.1.2, z.2.1.le, z.2.2.le, fun e => z.2.1.ne' (congrArg Prod.fst e)⟩
  let E (z : Ω × (ℝ × ℝ)) := if hz : z ∈ S then D (b ⟨z, hz⟩) z.1 else 0
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_lt measurable_const (measurable_snd.snd.const_mul _))
  have hE : Measurable E := by
    have he : Measurable (fun z : S => D (b z) z.1.1) :=
      hD.1.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
    exact he.dite (g := fun _ => (0 : ℝ)) measurable_const hS
  have hEq (p) (z : Ω × (ℝ × ℝ)) :
      killedWalshIntegrand σ D p z = picardKernel σ p z.2 * E z := by
    unfold killedWalshIntegrand picardKernel E
    split
    · rename_i h
      rw [dite_eq_left (show z ∈ S from ⟨h.1.1, h.2⟩)]
    · rw [zero_mul]
  have hm (p) : Measurable (killedWalshIntegrand σ D p) := by
    rw [show killedWalshIntegrand σ D p = _ from funext (hEq p)]
    exact ((measurable_picardKernel σ).comp (measurable_const.prodMk measurable_snd)).mul hE
  have hbd T hT (p : halfLineInterior σ) (hp : p.1.1.1 ≤ T) :
      (∫⁻ z, ‖killedWalshIntegrand σ D p z‖ₑ ^ 2 ∂P.prod Q) ≤
        (C T hT * (1 / 2)) * picardWeight a p.1.1 := by
    rw [show killedWalshIntegrand σ D p = _ from funext (hEq p)]
    have hkm : Measurable (picardKernel σ p) :=
      (measurable_picardKernel σ).comp (measurable_prodMk_left (x := p))
    rw [mul_fiber_lintegral P E hE (picardKernel σ p) hkm]
    refine (lintegral_mono (g := fun q => C T hT * (‖picardKernel σ p q‖ₑ ^ 2 *
      picardWeight a q)) fun q => ?_).trans ?_
    · by_cases hq : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2
      · let r : halfLineInterior σ :=
          ⟨⟨q, hq.1.1.le, hq.2.le, fun e => hq.1.1.ne' (congrArg Prod.fst e)⟩, hq.1.1, hq.2⟩
        have he (ω : Ω) : E (ω, q) = D r.1 ω := dite_eq_left ⟨hq.1.1, hq.2⟩
        simp_rw [he, mul_left_comm (C T hT)]
        exact mul_le_mul' le_rfl (hb T hT r (hq.1.2.le.trans hp))
      · unfold picardKernel
        rw [dite_eq_right hq]
        simp only [enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_le]
    · rw [lintegral_const_mul' _ _ (hC T hT), mul_assoc]
      exact mul_le_mul' le_rfl (weighted_picard_kernel σ a p)
  -- The weighted bound gives a square-integrable fiber at every interior point.
  have hLp (p : halfLineInterior σ) : MemLp (killedWalshIntegrand σ D p) 2 (P.prod Q) := by
    change eLpNorm (killedWalshIntegrand σ D p) 2 (P.prod Q) < ∞
    have hfin := (hbd _ p.2.1 p le_rfl).trans_lt (by
      unfold picardWeight
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hC _ p.2.1))
        (by norm_num)) ENNReal.ofReal_lt_top)
    rw [lintegral_enorm_sq _ (hm p).aestronglyMeasurable] at hfin
    exact lt_top_iff_ne_top.mpr fun hn => by simp [hn] at hfin
  have hadapt (p : halfLineInterior σ) (q : ℝ × ℝ) (hq : 0 ≤ q.1) :
      Measurable[noiseFiltration P W 0 q.1 hq] (fun ω => killedWalshIntegrand σ D p (ω, q)) := by
    by_cases hq' : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2
    · let r : halfLineDomain σ := ⟨q, hq, hq'.2.le, fun e => hq'.1.1.ne' (congrArg Prod.fst e)⟩
      have he (ω : Ω) : killedWalshIntegrand σ D p (ω, q) =
          GPlus p.1.1.1 (σ.1 * p.1.1.2) q.1 (σ.1 * q.2) hq'.1.2 * D r ω :=
        dite_eq_left hq'
      simp only [he]
      exact measurable_const.mul (hD.2 r)
    · simp only [killedWalshIntegrand, dite_eq_right hq', measurable_const]
  -- Adapted approximation puts the fibers in the Walsh domain.
  choose X hX using fun p => exists_picardWalshDomain_of_adapted P (noiseFiltration P W 0)
    (killedWalshIntegrand σ D p) (hm p) (hLp p) (hadapt p)
    (fun q hq ω => dite_eq_right fun h => hq.not_gt h.1.1)
  refine ⟨X, ?_, hX, fun T hT p hp => ?_⟩
  · have hEqAE (p) : killedWalshIntegrand σ D p =ᵐ[P.prod Q]
        fun z => picardKernel σ p z.2 * E z := Eventually.of_forall (hEq p)
    have hLp' (p) : MemLp (fun z => picardKernel σ p z.2 * E z) 2 (P.prod Q) :=
      (memLp_congr_ae (hEqAE p)).mp (hLp p)
    have he' (p) : (X p : Lp ℝ 2 (P.prod Q)) = (hLp' p).toLp _ :=
      Lp.ext ((hX p).trans ((hEqAE p).trans (hLp' p).coeFn_toLp.symm))
    apply (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp
    have hfin (q : ℝ × ℝ) : (∫⁻ ω, ‖E (ω, q)‖ₑ ^ 2 ∂P) ≠ ∞ := by
      by_cases hq : 0 < q.1 ∧ 0 < σ.1 * q.2
      · let r : halfLineInterior σ :=
          ⟨⟨q, hq.1.le, hq.2.le, fun e => hq.1.ne' (congrArg Prod.fst e)⟩, hq.1, hq.2⟩
        have he (ω : Ω) : E (ω, q) = D r.1 ω := dite_eq_left hq
        simp only [he]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hC _ hq.1) ENNReal.ofReal_ne_top)
          (hb _ hq.1 r le_rfl)
      · have he (ω : Ω) : E (ω, q) = 0 := dite_eq_right hq
        simp [he]
    simpa only [Function.comp_def, he'] using
      stronglyMeasurable_mul_fibers P E hE hfin _ (measurable_picardKernel σ) hLp'
  · exact (lintegral_congr_ae ((hX p).mono fun z hz => congrArg (fun r : ℝ => ‖r‖ₑ ^ 2) hz)).le.trans
      (hbd T hT p hp)

private theorem ae_tendsto_of_geometric_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℕ → Ω → ℝ) (f : Ω → ℝ) (hu : ∀ n, Measurable (u n)) (hf : Measurable f)
    (B : ℝ≥0∞) (hB : B ≠ ∞)
    (h : ∀ n, (∫⁻ ω, ‖u n ω - f ω‖ₑ ^ 2 ∂P) ≤ B * (2⁻¹ : ℝ≥0∞)^n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => u n ω) atTop (𝓝 (f ω)) := by
  let e (n : ℕ) (ω : Ω) := ‖u n ω - f ω‖ₑ ^ 2
  have hm (n) : Measurable (e n) := ((hu n).sub hf).enorm.pow_const 2
  -- Summable second moments give an almost-sure summable sequence of squared errors.
  have hsum : (∫⁻ ω, ∑' n, e n ω ∂P) < ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    refine (ENNReal.tsum_le_tsum h).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top hB.lt_top (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum hm) hsum.ne] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have ht' := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp ht
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  simpa only [Function.comp_def, e, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using ht'

/-- In the well-posedness argument for Dunlap–Sørensen `cor:phipmmeasurable`,
the local killed Picard iterates converge at each coordinate of the solution from
`halfLineMildSolution_exists`. The reflected kernel in `eq:Gepslimit` and the
Walsh isometry in `eq:secondmomentintegrals` give a geometric second-moment bound.
The coordinate limits have representatives for the raw signed-quadrant noise. -/
theorem exists_halfLineMildSolution_raw_coordinate_versions
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (θ : ℝ) (σ : HalfLineSign) :
    ∃ F : halfLineDomain σ → Ω → ℝ, IsHalfLineContinuousMildSolution P W σ θ F ∧
      ∀ p : halfLineDomain σ, ∃ f : Ω → ℝ,
        Measurable[halfLineRawNoiseSigma W σ] f ∧ F p =ᵐ[P] f := by
  classical
  -- Start with the sealed continuous solution and keep its noise and Walsh operator.
  obtain ⟨F, hF⟩ := halfLineMildSolution_exists P W hW θ σ
  obtain ⟨hfield, htr, J, hJ, hmild⟩ := hF.1
  choose c hc using hF.2.1
  let a := 2 * σ.1 * θ
  let C (T : ℝ) (hT : 0 < T) := ENNReal.ofReal (max (c T hT) 0)
  -- Absorb the moment-class bound into the exponential space-time weight.
  have hFC T hT (p : halfLineInterior σ) (hp : p.1.1.1 ≤ T) :
      (∫⁻ ω, ‖F p.1 ω‖ₑ ^ 2 ∂P) ≤ C T hT * picardWeight a p.1.1 := by
    have ⟨hi, hb⟩ := hc T hT p hp
    simp_rw [sq_abs] at hi hb
    simp_rw [enorm_sq, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    dsimp only [C]
    rw [picardWeight, ← ENNReal.ofReal_mul (le_max_right _ _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left _ (0 : ℝ)) (Real.exp_pos _).le).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [a]; nlinarith [sq_nonneg a, p.2.1]))
      (le_max_right _ _)
  obtain ⟨XF, hXFm, hXF, hboundF⟩ := picard_fibers P W σ a F hfield C
    (fun _ _ => ENNReal.ofReal_ne_top) hFC
  let init (p : halfLineInterior σ) := ∫ y in {y | 0 < σ.1 * y}, killedInitialIntegrand σ θ p y
  have hFeq (p : halfLineInterior σ) : F p.1 =ᵐ[P] fun ω => init p + J (XF p) ω := by
    obtain ⟨X, hX, he⟩ := (hmild p).2
    have heq : X = XF p := Subtype.ext (Lp.ext (hX.trans (hXF p).symm))
    exact heq ▸ he
  -- The difference is almost surely the deterministic initial term. Integrating its
  -- jointly measurable representative proves that the seed is measurable.
  obtain ⟨gF, hgF, hgeF⟩ := exists_joint_readout P _ (J.continuous.comp_stronglyMeasurable hXFm)
  have hinit : Measurable init := by
    have he (p) : (∫ ω, (F p.1 ω - gF (p, ω)) ∂P) = init p := by
      rw [integral_congr_ae (g := fun _ => init p) ?_]
      · simp
      · filter_upwards [hFeq p, hgeF p] with ω hw hg
        rw [hw, hg, add_sub_cancel_right]
    rw [← show (fun p => ∫ ω, (F p.1 ω - gF (p, ω)) ∂P) = init from funext he]
    exact ((hfield.1.comp (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))).sub
      hgF).stronglyMeasurable.integral_prod_right'.measurable
  let seed (p : halfLineDomain σ) (ω : Ω) :=
    if h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2 then init ⟨p, h⟩ else F p ω
  have hseed := picard_field P W σ F hfield (fun z => init z.1)
    (hinit.comp measurable_fst) (fun p => @measurable_const ℝ Ω _ (noiseFiltration P W 0 p.1.1.1 p.2.1.le) (init p))
  have hseedEq (p : halfLineInterior σ) (ω : Ω) :
      IntegrableOn (killedInitialIntegrand σ θ p) {y | 0 < σ.1 * y} ∧ seed p.1 ω = init p :=
    ⟨(hmild p).1, dite_eq_left p.2⟩
  have htrace (V : halfLineDomain σ → Ω → ℝ)
      (hV : ∀ p ω, (¬ (0 < p.1.1 ∧ 0 < σ.1 * p.1.2)) → V p ω = F p ω) :
      HasHalfLineTraces σ θ V := by
    intro p ω
    exact ⟨fun ht => (hV p ω (fun h => h.1.ne' ht)).trans ((htr p ω).1 ht),
      fun hx => (hV p ω (fun h => h.2.ne' (by rw [hx, mul_zero]))).trans ((htr p ω).2 hx)⟩
  let Bound (n : ℕ) (u : halfLineDomain σ → Ω → ℝ) := ∀ T (hT : 0 < T),
    ∀ p : halfLineInterior σ, p.1.1.1 ≤ T →
      (∫⁻ ω, ‖u p.1 ω - F p.1 ω‖ₑ ^ 2 ∂P) ≤
        C T hT * (1 / 2 : ℝ≥0∞) ^ n * picardWeight a p.1.1
  have hbase : Bound 0 seed := by
    intro T hT p hp
    calc
      _ = ∫⁻ ω, ‖J (XF p) ω‖ₑ ^ 2 ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hFeq p] with ω hω
        rw [(hseedEq p ω).2, hω, sub_add_cancel_left, enorm_neg]
      _ ≤ _ := by
        rw [walsh_fiber_moment P W]
        refine (hboundF T hT p hp).trans ?_
        simpa only [pow_zero, mul_one] using
          mul_le_mul' (mul_le_of_le_one_right' (show (1 / 2 : ℝ≥0∞) ≤ 1 by norm_num)) (le_refl (picardWeight a p.1.1))
  let Field (n : ℕ) := {u : halfLineDomain σ → Ω → ℝ //
    IsHalfLineField P W σ u ∧ HasHalfLineTraces σ θ u ∧ Bound n u}
  -- Subtract the mild identity before estimating each Picard step.
  have hstep (n : ℕ) (u : Field n) : ∃ v : Field (n + 1), ∀ p : halfLineInterior σ,
      ∃ X : walshDomain P 0 (noiseFiltration P W 0),
        ((X : Lp ℝ 2 (P.prod Q)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod Q] killedWalshIntegrand σ u.1 p ∧
        v.1 p.1 =ᵐ[P] fun ω => seed p.1 ω + J X ω := by
    let D := fun p ω => u.1 p ω - F p ω
    have hD : IsHalfLineField P W σ D := ⟨u.2.1.1.sub hfield.1, fun p => (u.2.1.2 p).sub (hfield.2 p)⟩
    obtain ⟨X, hXm, hX, hbd⟩ := picard_fibers P W σ a D hD (fun T hT => C T hT * (1 / 2) ^ n)
      (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)) u.2.2.2
    obtain ⟨g, hg, hge⟩ := exists_joint_readout P _ (J.continuous.comp_stronglyMeasurable hXm)
    let v (p : halfLineDomain σ) (ω : Ω) :=
      if h : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2 then F p ω + g (⟨p, h⟩, ω) else F p ω
    have hv : IsHalfLineField P W σ v := by
      refine picard_field P W σ F hfield (fun z => F z.1.1 z.2 + g z) ?_ ?_
      · exact (hfield.1.comp (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))).add hg
      · intro p
        apply (hfield.2 p.1).add
        have hJm := measurable_walsh_readout_at_time P W hW _ p.2.1 J hJ (X p) (by
          filter_upwards [hX p] with z hz ht
          rw [hz, killedWalshIntegrand, dite_eq_right (fun h => ht.not_gt h.1.2)])
        exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P
          ((nullSigmaAlgebra_le_noiseSigma P W _ _ (EReal.coe_lt_coe_iff.2 p.2.1)).trans
            (noiseSigma_le_noiseFiltration P W 0 _ p.2.1))
          hJm (hg.comp measurable_prodMk_left) (hge p)
    have hvEq (p : halfLineInterior σ) : v p.1 =ᵐ[P] fun ω => F p.1 ω + J (X p) ω := by
      filter_upwards [hge p] with ω hω
      rw [show v p.1 ω = F p.1 ω + g (p, ω) from dite_eq_left p.2, hω]
    refine ⟨⟨v, hv, htrace v (fun _ _ h => dite_eq_right h), ?_⟩, fun p => ?_⟩
    · intro T hT p hp
      rw [lintegral_congr_ae ((hvEq p).mono fun ω hw => by rw [hw, add_sub_cancel_left]),
        walsh_fiber_moment P W, pow_succ, ← mul_assoc]
      exact hbd T hT p hp
    · refine ⟨XF p + X p, ?_, ?_⟩
      · filter_upwards [Lp.coeFn_add (XF p : Lp ℝ 2 (P.prod Q)) (X p : Lp ℝ 2 (P.prod Q)),
          hXF p, hX p] with z hsum hFz hDz
        change ((XF p : Lp ℝ 2 (P.prod Q)) + (X p : Lp ℝ 2 (P.prod Q))) z = _
        rw [hsum, Pi.add_apply, hFz, hDz]
        unfold killedWalshIntegrand
        split
        · dsimp only [D]
          ring
        · simp only [add_zero]
      · rw [map_add]
        filter_upwards [hvEq p, hFeq p, Lp.coeFn_add (J (XF p)) (J (X p))] with ω hw hfw hsum
        rw [hw, hfw, hsum, Pi.add_apply, (hseedEq p ω).2, add_assoc]
  choose next hnext using hstep
  let u : (n : ℕ) → Field n := Nat.rec ⟨seed, hseed, htrace seed (fun _ _ h => dite_eq_right h), hbase⟩ next
  -- The geometric moment bound gives convergence at each interior coordinate.
  -- On the two faces, every iterate has the prescribed trace.
  have hlim (p : halfLineDomain σ) : ∀ᵐ ω ∂P,
      Tendsto (fun n => (u n).1 p ω) atTop (𝓝 (F p ω)) := by
    by_cases hp : 0 < p.1.1 ∧ 0 < σ.1 * p.1.2
    · let r : halfLineInterior σ := ⟨p, hp⟩
      refine ae_tendsto_of_geometric_error P (fun n => (u n).1 p) (F p)
        (fun n => (u n).2.1.1.comp measurable_prodMk_right) (hfield.1.comp measurable_prodMk_right)
        (C p.1.1 hp.1 * picardWeight a p.1) (by unfold C picardWeight; finiteness) fun n => ?_
      simpa only [one_div, mul_right_comm] using (u n).2.2.2 p.1.1 hp.1 r le_rfl
    · exact .of_forall fun ω => by
        apply tendsto_const_nhds.congr
        intro n
        by_cases ht : p.1.1 = 0
        · exact ((htr p ω).1 ht).trans (((u n).2.2.1 p ω).1 ht).symm
        · have hx : σ.1 * p.1.2 = 0 :=
            le_antisymm (not_lt.mp fun h => hp ⟨p.2.1.lt_of_ne' ht, h⟩) p.2.2.1
          have hx0 : p.1.2 = 0 := (mul_eq_zero.mp hx).resolve_left (by
            rcases σ.2 with h | h <;> rw [h] <;> norm_num)
          exact ((htr p ω).2 hx0).trans (((u n).2.2.1 p ω).2 hx0).symm
  -- Apply locality to the same recursion, then identify its limsup with F.
  have hraw := (halfLinePicard_raw_coordinate_versions P W hW θ σ J hJ (fun n => (u n).1)
    (fun n => ⟨(u n).2.1, (u n).2.2.1⟩) hseedEq (fun n => hnext n (u n))).2
  refine ⟨F, hF, fun p => ?_⟩
  obtain ⟨f, hf, he⟩ := hraw p
  exact ⟨f, hf, (hlim p).mp (he.mono fun _ h hlim => hlim.limsup_eq.symm.trans h)⟩

end PathLaws.KS

end
