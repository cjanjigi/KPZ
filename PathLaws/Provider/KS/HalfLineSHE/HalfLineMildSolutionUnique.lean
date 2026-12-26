module

public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
import PathLaws.Frozen.KS.BridgeReflection.GPlusEqReflection
import PathLaws.Frozen.BI.P8KilledHalfLine.KilledHalfLineDensitySubprobability
import PathLaws.Provider.KS.HalfLineSHE.HalfLineMildSolutionUniqueAux
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Walsh.IntegralUnique

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal

private theorem lintegral_enorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (by norm_num) hf).symm

private theorem enorm_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

private theorem killedKernel_bounds (σ : HalfLineSign) (t x s y : ℝ) (hst : s < t)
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

private def interiorPoint (σ : HalfLineSign) (q : ℝ × ℝ)
    (ht : 0 < q.1) (hx : 0 < σ.1 * q.2) : halfLineInterior σ :=
  ⟨⟨q, ht.le, hx.le, fun e => ht.ne' (congrArg Prod.fst e)⟩, ht, hx⟩

private theorem secondMoment_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V : Ω → ℝ) (hU : Measurable U) (hV : Measurable V)
    (hiU : Integrable (fun ω => |U ω| ^ 2) P)
    (hiV : Integrable (fun ω => |V ω| ^ 2) P)
    {cU cV w : ℝ} (hUbd : (∫ ω, |U ω| ^ 2 ∂P) ≤ cU * w)
    (hVbd : (∫ ω, |V ω| ^ 2 ∂P) ≤ cV * w) :
    (∫⁻ ω, ‖U ω - V ω‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal (2 * (cU + cV) * w) := by
  have hmoment {f : Ω → ℝ} (hf : Integrable (fun ω => |f ω| ^ 2) P) :
      (∫⁻ ω, ENNReal.ofReal (|f ω| ^ 2) ∂P) = ENNReal.ofReal (∫ ω, |f ω| ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)).symm
  calc
    _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) * (ENNReal.ofReal (|U ω| ^ 2) + ENNReal.ofReal (|V ω| ^ 2)) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [enorm_sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        sq_abs, sq_abs]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (U ω + V ω)])
    _ ≤ _ := by
      simp only [sq_abs]
      have hm : Measurable (fun ω => ENNReal.ofReal (U ω ^ 2) + ENNReal.ofReal (V ω ^ 2)) :=
        (hU.pow_const 2).ennreal_ofReal.add (hV.pow_const 2).ennreal_ofReal
      have hUi := hmoment hiU
      have hVi := hmoment hiV
      simp only [sq_abs] at hUi hVi hUbd hVbd
      rw [lintegral_const_mul 2 hm, lintegral_add_left (hU.pow_const 2).ennreal_ofReal
          (fun ω => ENNReal.ofReal (V ω ^ 2)), hUi, hVi,
        ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
          (integral_nonneg fun _ => sq_nonneg _),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem halfLineMildSolution_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (θ : ℝ) (σ : HalfLineSign)
    (U V : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineContinuousMildSolution P W σ θ U)
    (hV : IsHalfLineContinuousMildSolution P W σ θ V) (p : halfLineInterior σ) :
    U p.1 =ᵐ[P] V p.1 := by
  classical
  obtain ⟨⟨hUm, -, J, hJ, hUeq⟩, hUb, -⟩ := hU
  obtain ⟨⟨hVm, -, K, hK, hVeq⟩, hVb, -⟩ := hV
  have hJK := walshIntegral_unique P W 0 (noiseFiltration P W 0) K J hK hJ
  rw [hJK] at hVeq
  -- Extend the difference by zero off the open half-line for spatial integration.
  let interior : Set (Ω × (ℝ × ℝ)) := {q | 0 < q.2.1 ∧ 0 < σ.1 * q.2.2}
  let D : Ω × (ℝ × ℝ) → ℝ := fun q => if h : q ∈ interior then
    U (interiorPoint σ q.2 h.1 h.2).1 q.1 - V (interiorPoint σ q.2 h.1 h.2).1 q.1 else 0
  have hDm : Measurable D := by
    have hs : MeasurableSet interior :=
      (measurableSet_lt measurable_const measurable_snd.fst).inter
        (measurableSet_lt measurable_const (measurable_snd.snd.const_mul _))
    have hm : Measurable fun q : interior =>
        (q.1.1, (interiorPoint σ q.1.2 q.2.1 q.2.2).1) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
    exact ((hUm.1.comp hm).sub (hVm.1.comp hm)).dite measurable_const hs
  let f (q : ℝ × ℝ) := ∫⁻ ω, ‖D (ω, q)‖ₑ ^ 2 ∂P
  have hfm : Measurable f := (hDm.enorm.pow_const 2).lintegral_prod_left'
  -- Subtract the two mild identities and transfer the second moment by the Walsh isometry.
  have hvol (t x : ℝ) (ht : 0 < t) :
      f (t, x) ≤ ∫⁻ s in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * f (s, y) := by
    by_cases hx : 0 < σ.1 * x
    · let q := interiorPoint σ (t, x) ht hx
      obtain ⟨-, X, hX, hUX⟩ := hUeq q
      obtain ⟨-, Y, hY, hVY⟩ := hVeq q
      let Z := X - Y
      let μ := P.prod (volume : Measure (ℝ × ℝ))
      let Zlp : Lp ℝ 2 μ := Z
      have hdiff : (fun ω => D (ω, (t, x))) =ᵐ[P] (J Z : Ω → ℝ) := by
        rw [show Z = X - Y from rfl, map_sub]
        filter_upwards [hUX, hVY, Lp.coeFn_sub (J X) (J Y)] with ω h1 h2 h3
        rw [show D (ω, (t, x)) = U q.1 ω - V q.1 ω from dite_eq_left ⟨ht, hx⟩,
          h1, h2, h3, Pi.sub_apply]
        ring
      have hiso : f (t, x) = ∫⁻ z, ‖Zlp z‖ₑ ^ 2 ∂μ := by
        calc
          _ = ∫⁻ ω, ‖(J Z : Ω → ℝ) ω‖ₑ ^ 2 ∂P :=
            lintegral_congr_ae (hdiff.mono fun _ h => congrArg (fun b : ℝ => ‖b‖ₑ ^ 2) h)
          _ = _ := by
            rw [lintegral_enorm_sq _ (Lp.aestronglyMeasurable _),
              lintegral_enorm_sq _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def, ← Lp.enorm_def,
              LinearIsometry.enorm_map]
            rfl
      -- Dominate the killed integrand by the free heat kernel and apply Tonelli.
      let A : ℝ × ℝ → ℝ≥0∞ := fun z => (Ioo 0 t).indicator (fun _ => (1 : ℝ≥0∞)) z.1 *
        ENNReal.ofReal (heat (t - z.1) (x - z.2) ^ 2)
      have hAm : Measurable A := by
        apply Measurable.mul
        · exact (measurable_const.indicator measurableSet_Ioo).comp measurable_fst
        · exact ((measurable_heat.comp ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))).pow_const 2).ennreal_ofReal
      have hZ : (Zlp : Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ]
          (fun z => killedWalshIntegrand σ U q z - killedWalshIntegrand σ V q z) := by
        exact (Lp.coeFn_sub (X : Lp ℝ 2 μ) (Y : Lp ℝ 2 μ)).trans (hX.sub hY)
      have hle : ∀ᵐ z ∂μ, ‖Zlp z‖ₑ ^ 2 ≤ A z.2 * ‖D z‖ₑ ^ 2 := by
        filter_upwards [hZ] with z hz
        rw [hz]
        by_cases hs : z.2.1 ∈ Ioo 0 t ∧ 0 < σ.1 * z.2.2
        · have hq : z.2.1 ∈ Ioo 0 q.1.1.1 ∧ 0 < σ.1 * z.2.2 := hs
          have hd : z ∈ interior := ⟨hs.1.1, hs.2⟩
          have ⟨h0, h1⟩ := killedKernel_bounds σ t x z.2.1 z.2.2 hs.1.2 hx.le hs.2.le
          rw [killedWalshIntegrand, dite_eq_left hq, killedWalshIntegrand, dite_eq_left hq]
          rw [← mul_sub, enorm_mul, mul_pow, enorm_sq]
          dsimp only [A]
          rw [indicator_of_mem hs.1, one_mul]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h1 2))
            (by rw [show D z = _ from dite_eq_left hd]; exact le_rfl)
        · have hq : ¬ (z.2.1 ∈ Ioo 0 q.1.1.1 ∧ 0 < σ.1 * z.2.2) := hs
          simp only [killedWalshIntegrand, dite_eq_right hq, sub_self, enorm_zero, zero_pow
            (by decide : (2 : ℕ) ≠ 0), zero_le]
      rw [hiso]
      refine (lintegral_mono_ae hle).trans_eq ?_
      rw [lintegral_prod_symm' (fun z : Ω × (ℝ × ℝ) => A z.2 * ‖D z‖ₑ ^ 2)
        ((hAm.comp measurable_snd).mul (hDm.enorm.pow_const 2))]
      have hinner (z : ℝ × ℝ) : (∫⁻ ω, A z * ‖D (ω, z)‖ₑ ^ 2 ∂P) = A z * f z :=
        lintegral_const_mul _ ((hDm.comp measurable_prodMk_right).enorm.pow_const 2)
      simp only [hinner]
      rw [Measure.volume_eq_prod, lintegral_prod (fun z : ℝ × ℝ => A z * f z) (hAm.mul hfm).aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Ioo 0 t
      · simp only [A, indicator_of_mem hs, one_mul]
      · simp only [A, indicator_of_notMem hs, zero_mul, lintegral_zero]
    · have hd (ω : Ω) : (ω, (t, x)) ∉ interior := fun h => hx h.2
      simp only [f, D, dite_eq_right (hd _), enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        lintegral_zero, zero_le]
  -- The growth assumptions supply the initial bound for the Volterra iteration.
  let T := p.1.1.1
  obtain ⟨cU, hcU⟩ := hUb T p.2.1
  obtain ⟨cV, hcV⟩ := hVb T p.2.1
  have hb (s : ℝ) (hs : s ∈ Ioc 0 T) (y : ℝ) :
      f (s, y) ≤ ENNReal.ofReal
        (max (2 * (cU + cV)) 0 * Real.exp ((2 * σ.1 * θ) * y)) := by
    by_cases hy : 0 < σ.1 * y
    · let q := interiorPoint σ (s, y) hs.1 hy
      obtain ⟨hiU, hvU⟩ := hcU q hs.2
      obtain ⟨hiV, hvV⟩ := hcV q hs.2
      have hmU : Measurable (U q.1) := hUm.1.comp measurable_prodMk_right
      have hmV : Measurable (V q.1) := hVm.1.comp measurable_prodMk_right
      have hd (ω : Ω) : D (ω, (s, y)) = U q.1 ω - V q.1 ω := dite_eq_left ⟨hs.1, hy⟩
      simp only [f, hd]
      exact (secondMoment_sub_le P _ _ hmU hmV hiU hiV hvU hvV).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · have hd (ω : Ω) : (ω, (s, y)) ∉ interior := fun h => hy h.2
      simp only [f, D, dite_eq_right (hd _), enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        lintegral_zero, zero_le]
  have hz := halfLineDifferenceMoment_eq_zero (2 * σ.1 * θ) T _ (le_max_right _ _) f hb
    (fun t ht x => hvol t x ht.1) T ⟨p.2.1, le_rfl⟩ p.1.1.2
  have he := (lintegral_eq_zero_iff
    ((hDm.comp (measurable_prodMk_right (y := p.1.1))).enorm.pow_const 2)).mp hz
  filter_upwards [he] with ω hω
  have hd : D (ω, p.1.1) = U p.1 ω - V p.1 ω := dite_eq_left p.2
  change ‖D (ω, p.1.1)‖ₑ ^ 2 = 0 at hω
  simpa [hd, sub_eq_zero] using hω

/-- Continuous Dirichlet mild solutions driven by the same noise are indistinguishable,
the uniqueness input invoked without proof by Dunlap–Sørensen lines 1714–1716.
The Walsh-isometry and weighted Volterra proof here is the formalization’s own, for the
controller-chosen solution class. -/
theorem halfLineMildSolution_unique_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (θ : ℝ) (σ : HalfLineSign)
    (U V : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineContinuousMildSolution P W σ θ U)
    (hV : IsHalfLineContinuousMildSolution P W σ θ V) :
    ∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U p ω = V p ω := by
  -- The initial and boundary traces give pointwise equality on the two axes.
  have hpoint (p : halfLineDomain σ) : U p =ᵐ[P] V p := by
    by_cases ht : p.1.1 = 0
    · exact ae_of_all _ fun ω => ((hU.1.2.1 p ω).1 ht).trans ((hV.1.2.1 p ω).1 ht).symm
    by_cases hx : p.1.2 = 0
    · exact ae_of_all _ fun ω => ((hU.1.2.1 p ω).2 hx).trans ((hV.1.2.1 p ω).2 hx).symm
    have hσ (h : σ.1 * p.1.2 = 0) : False := (mul_eq_zero.mp h).elim
      (fun e => σ.2.elim (fun es => one_ne_zero (es.symm.trans e))
        (fun es => neg_ne_zero.mpr one_ne_zero (es.symm.trans e))) hx
    exact halfLineMildSolution_pointwise P W θ σ U V hU hV
      ⟨p, lt_of_le_of_ne p.2.1 (Ne.symm ht), lt_of_le_of_ne p.2.2.1 (Ne.symm hσ)⟩
  -- Intersect the pointwise events over a countable dense set and use both continuities.
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense (halfLineDomain σ)
  have : Countable S := hSc.to_subtype
  have hS : ∀ᵐ ω ∂P, ∀ p : S, U p.1 ω = V p.1 ω :=
    ae_all_iff.mpr fun p => hpoint p.1
  filter_upwards [hS, hU.2.2, hV.2.2] with ω heq hUc hVc
  have h : EqOn (fun p => U p ω) (fun p => V p ω) S :=
    fun p hp => heq ⟨p, hp⟩
  have hc := h.closure hUc hVc
  rw [hSd.closure_eq] at hc
  exact fun p => hc (mem_univ p)

end PathLaws.KS

end
