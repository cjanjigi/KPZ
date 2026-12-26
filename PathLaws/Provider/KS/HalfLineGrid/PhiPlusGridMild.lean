module

public import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridMildAux3
public import PathLaws.Provider.KS.HalfLineGrid.PhiPlusGridMildAux2
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedPolymerQdef
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.MildSolutions.RestartDatum
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.MeasureTheory.MinkowskiIntegral
import GreensCDRP.Mild.FieldMeasurable
import GreensCDRP.Mild.SecondMoment
import GreensCDRP.Noise.RestartCompatible
import GreensCDRP.Walsh.Defs
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.Walsh.RestartLocality
import GreensCDRP.WalshChaos.HeatKernelTransforms
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The whole-line pre-cut version for `eq:phiepsmild` with KS-E41.
The conull event and polymer law come from the sealed `phiPlusGrid_eq_cylinder`,
which uses the tilted law of `eq:Qdef`. -/
theorem exists_phiPrecutGrid_version {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (ε : Ioi (0 : ℝ)) (θ : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t,
      (∀ t x, Measurable (Q t x)) ∧
    ∃ hD : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
    ∃ hDpos : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω),
    ∃ hQ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω),
    ∃ Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1) ∧
      (∀ (t : Ioi (0 : ℝ)) (x : ℝ), Measurable[noiseFiltration P W 0 t t.2.le] (Φ t x)) ∧
      ∃ hΦ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        IntegrableOn (gridGreenWeight ε (Z ω) θ t x t.2) (positiveOrthant _),
      ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        Φ t x ω = gridCylinderIntegral ε (Z ω) θ t x t.2 (hΦ t x ω) ∧
        Φ t x ω = phiPrecutGrid ε (Z ω) θ t x t.2
          (hD t x ω) (hDpos t x ω) ⟨Q t x ω, hQ t x ω⟩ ∧
        (0 < x → phiPlusGrid ε (Z ω) θ t x t.2
          (hD t x ω) (hDpos t x ω) ⟨Q t x ω, hQ t x ω⟩ = Φ t x ω) := by
  -- Use one common event for all endpoints, then specialize the tilted law.
  obtain ⟨E, hE, hEae, Q, hQmeas, hcyl⟩ := phiPlusGrid_eq_cylinder P W hW Z hZ
  have hendpoint (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E) := hcyl ω θ t t.2 x
  choose hD hDpos hQ hI hpre hclosed using hendpoint
  -- The same cylinder integral reads out the pre-cut and positive-endpoint laws.
  obtain ⟨Φ, hΦmeas, hΦadapted, hΦeq⟩ := exists_adapted_gridCylinderIntegral P W Z hZ ε θ
  exact ⟨E, hE, hEae, fun t x => Q θ t t.2 x, fun t x => hQmeas θ t t.2 x,
    hD, hDpos, hQ, Φ, hΦmeas, hΦadapted, fun t x ω => hI t x ω ε,
    fun t x ω => ⟨hΦeq t x ω (hI t x ω ε),
      (hΦeq t x ω (hI t x ω ε)).trans (hpre t x ω ε).symm,
      fun hx => (hclosed t x ω ε hx).trans (hΦeq t x ω (hI t x ω ε)).symm⟩⟩

/-- The cylinder integral in `eq:phiepsdef` is positive on a positive Green realization. -/
theorem gridCylinderIntegral_pos (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ x : ℝ) (t : Ioi (0 : ℝ))
    (hz : ∀ s y r x (h : s < r), 0 < physicalGreen z r x s y h)
    (h : IntegrableOn (gridGreenWeight ε z θ t x t.2) (positiveOrthant _)) :
    0 < gridCylinderIntegral ε z θ t x t.2 h := by
  let n := (interiorMeshIndices ε 0 t).card + 1
  let w := gridGreenWeight ε z θ t x t.2
  have hp (q : Fin n → ℝ) : 0 < w q :=
    mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => hz _ _ _ _ _)
  have hs : Function.support w = univ := by
    ext q
    simp [Function.mem_support, (hp q).ne']
  have ho : IsOpen (positiveOrthant n) := by
    have he : positiveOrthant n = ⋂ i : Fin n, (fun q => q i) ⁻¹' Ioi (0 : ℝ) := by
      ext q
      simp [positiveOrthant]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  change 0 < ∫ q in positiveOrthant _, w q
  rw [integral_pos_iff_support_of_nonneg (fun q => (hp q).le) h, hs, Measure.restrict_apply_univ]
  exact ho.measure_pos volume ⟨fun _ => 1, fun _ => one_pos⟩

/-- The pre-cut partition in `eq:phiepsdef` is bounded by its unconditioned
partition from `eq:Qdef`, since the restricted polymer event has probability at most one. -/
theorem phiPrecutGrid_le_tiltedPartition (ε : Ioi (0 : ℝ)) (z : NormalizedGreenFunction)
    (θ x : ℝ) (t : Ioi (0 : ℝ)) (hD : Integrable (tiltedPartitionWeight z θ t x t.2))
    (hDpos : 0 < tiltedPartition z θ t x t.2 hD)
    (Q : {Q : PathLaw 0 t // IsTiltedPolymer z θ t x t.2 hD hDpos Q}) :
    phiPrecutGrid ε z θ t x t.2 hD hDpos Q ≤ tiltedPartition z θ t x t.2 hD :=
  mul_le_of_le_one_left hDpos.le measureReal_le_one

/-- The second-moment majorant for the grid argument in `eq:secondmomentintegrals`
with KS-E43, using the bound of `GreensCDRP.exists_field_secondMoment_bound`
and Minkowski's integral inequality for the full-line tilted partition. -/
theorem exists_tiltedPartition_secondMoment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) (θ : ℝ) :
    ∃ K : ℝ → ℝ≥0∞, Monotone K ∧ (∀ t, K t < ⊤) ∧
      ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (V : Ω → ℝ),
        (∀ᵐ ω ∂P, ∃ h : Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
          0 ≤ V ω ∧ V ω ≤ tiltedPartition (Z ω) θ t x t.2 h) →
        (∫⁻ ω, ENNReal.ofReal (V ω ^ 2) ∂P) ≤
          ENNReal.ofReal (Real.exp (θ * x + θ ^ 2 * (t : ℝ) / 2) ^ 2) * K t := by
  obtain ⟨K, hKm, hKf, hK⟩ := exists_field_secondMoment_bound P W hW 1
  refine ⟨K, hKm, hKf, fun t x V hV => ?_⟩
  let A := Real.exp (θ * x + θ ^ 2 * (t : ℝ) / 2)
  let R (y : ℝ) (ω : Ω) := ENNReal.ofReal |tiltedPartitionWeight (Z ω) θ t x t.2 y|
  have hm : Measurable (Function.uncurry R) := by
    change Measurable (fun p : ℝ × Ω => R p.1 p.2)
    have hz := measurable_continuousMap_orderedQuad_eval Z hZ.1
    have ha : Measurable (fun p : ℝ × Ω => (p.2, ((⟨((0 : ℝ), p.1, t, x), t.2.le⟩ :
        ↥timeOrderedQuadruples), (1 : ℝ)))) :=
      measurable_snd.prodMk ((measurable_const.prodMk (measurable_fst.prodMk
        (measurable_const.prodMk measurable_const))).subtype_mk.prodMk measurable_const)
    have hh : Measurable (fun p : ℝ × Ω => heat (t : ℝ) (x - p.1)) :=
      measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_fst))
    simpa only [R, tiltedPartitionWeight, physicalGreen, greenFunction,
      normalizedGreen, sub_zero, Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply] using
      (((measurable_const (a := θ)).mul measurable_fst).exp.mul (hh.mul (hz.comp ha))).norm.ennreal_ofReal
  have hR (y : ℝ) :
      (∫⁻ ω, R y ω ^ 2 ∂P) ≤ ENNReal.ofReal ((Real.exp (θ * y) * heat (t : ℝ) (x - y)) ^ 2) * K t := by
    have he (ω : Ω) : R y ω ^ 2 = ENNReal.ofReal (Real.exp (θ * y) ^ 2) *
        ENNReal.ofReal (physicalGreen (Z ω) t x 0 y t.2 ^ 2) := by
      unfold R tiltedPartitionWeight
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [he]
    have hz := (ContinuousMap.measurable_eval
      ((⟨((0 : ℝ), y, t, x), t.2.le⟩ : ↥timeOrderedQuadruples), (1 : ℝ))).comp hZ.1
    rw [lintegral_const_mul _ (by simpa only [physicalGreen, greenFunction, normalizedGreen, sub_zero, Pi.mul_apply, Function.comp_apply]
      using ((measurable_const.mul hz).pow_const 2).ennreal_ofReal)]
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    exact mul_le_mul_right (show _ ≤ ENNReal.ofReal (heat (t : ℝ) (x - y) ^ 2) * K t from
      by simpa only [sub_zero, physicalGreen, greenFunction, normalizedGreen] using (hK Z hZ 0 y t x t.2).1) _
  have hs (y : ℝ) : Real.exp (θ * y) * heat (t : ℝ) (x - y) =
      A * heat (t : ℝ) (x + θ * (t : ℝ) - y) := by
    rw [show x + θ * (t : ℝ) - y = x - y + θ * (t : ℝ) by ring, heat_shear,
      ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmass : (∫⁻ y, ENNReal.ofReal (heat (t : ℝ) (x + θ * (t : ℝ) - y))) = 1 := by
    simpa only [heat_sub_comm (t : ℝ) (x + θ * (t : ℝ))] using
      lintegral_heat_datum t.2 (x + θ * (t : ℝ))
  have hroot (y : ℝ) : (∫⁻ ω, R y ω ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (heat (t : ℝ) (x + θ * (t : ℝ) - y)) * (ENNReal.ofReal A * K t ^ (1 / 2 : ℝ)) := by
    have hh := ENNReal.rpow_le_rpow (hR y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hs, mul_pow, ENNReal.ofReal_mul (sq_nonneg A), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow (show 0 ≤ A from (Real.exp_pos _).le),
      ENNReal.ofReal_pow (HeatKernel.heat_nonneg _ _)] at hh
    have hroot_sq (b : ℝ≥0∞) : (b ^ 2) ^ (1 / 2 : ℝ) = b := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
    simpa only [hroot_sq, mul_left_comm, mul_assoc] using hh
  have hmom := (rpow_lintegral_sq_lintegral_le volume P R hm).trans (lintegral_mono hroot)
  rw [lintegral_mul_const _ (by
    exact (measurable_heat.comp (measurable_const.prodMk
      (measurable_const.sub measurable_id))).ennreal_ofReal), hmass, one_mul] at hmom
  have hsq := pow_le_pow_left₀ zero_le hmom 2
  have hsq_root (b : ℝ≥0∞) : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  rw [hsq_root, mul_pow, hsq_root, ← ENNReal.ofReal_pow (show 0 ≤ A from (Real.exp_pos _).le)] at hsq
  refine (lintegral_mono_ae (hV.mono fun ω ⟨h, hV0, hVD⟩ => ?_)).trans hsq
  have hle : ENNReal.ofReal (V ω) ≤ ∫⁻ y, R y ω := by
    apply (ENNReal.ofReal_le_ofReal hVD).trans
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by
      simpa only [tiltedPartition, R, Real.enorm_eq_ofReal_abs] using enorm_integral_le_lintegral_enorm
        (μ := (volume : Measure ℝ)) (tiltedPartitionWeight (Z ω) θ t x t.2))
  rw [ENNReal.ofReal_pow hV0]
  exact pow_le_pow_left₀ zero_le hle 2

/-- The restart equation on one mesh interval in the proof of `eq:phiepsmild` with KS-E41. -/
theorem gridCylinder_mild_restart {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (ε : Ioi (0 : ℝ)) (θ : ℝ)
    (Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ)
    (hadapt : ∀ (t : Ioi (0 : ℝ)) x, Measurable[noiseFiltration P W 0 t t.2.le] (Φ t x))
    (hcyl : ∀ᵐ ω ∂P, ∀ (t : Ioi (0 : ℝ)) x, ∃ h : IntegrableOn
      (gridGreenWeight ε (Z ω) θ t x t.2) (positiveOrthant _),
      Φ t x ω = gridCylinderIntegral ε (Z ω) θ t x t.2 h)
    (k : ℤ) (hk : 0 < (k : ℝ) * ε) :
    let c : Ioi (0 : ℝ) := ⟨(k : ℝ) * ε, hk⟩
    (∀ᵐ ω ∂P, ∀ (t : Ioi (c : ℝ)) (x : ℝ),
      IntegrableOn (fun y => heat ((t : ℝ) - c) (x - y) * Φ c y ω) (Ioi 0)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution P W c (fun t ht => noiseFiltration P W 0 t (hk.le.trans ht)) 1
        (fun t x ω => ∫ y in Ioi 0, heat (t - c) (x - y) * Φ c y ω) U ∧
      ∀ᵐ ω ∂P, ∀ (t : Ioi (c : ℝ)), (t : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * ε → ∀ x,
        Φ ⟨t, hk.trans t.2⟩ x ω = U t x ω := by
  intro c
  obtain ⟨F, hF, hFmatch, hFicm⟩ := exists_gridCylinder_cutDatum P W hW Z hZ ε θ c (Φ c)
    (hadapt c) (hcyl.mono fun _ h y => h c y)
  -- Compare the cylinder against the full tilted partition on the common cylinder event.
  obtain ⟨E, _, hEae, Q, _, hE⟩ := phiPlusGrid_eq_cylinder P W hW Z hZ
  have hbound : ∀ᵐ ω ∂P, ∀ x, ∃ h : Integrable (tiltedPartitionWeight (Z ω) θ c x c.2),
      0 < F ω x ∧ F ω x ≤ tiltedPartition (Z ω) θ c x c.2 h := by
    filter_upwards [hcyl, hFmatch, hEae, isRnField_ae_positive Ω P W hW Z hZ] with ω hb hf hω hz x
    obtain ⟨hi, he⟩ := hb c x
    obtain ⟨hD, hDpos, hQ, hgrid⟩ := hE ⟨ω, hω⟩ θ c c.2 x
    obtain ⟨_, hpre, _⟩ := hgrid ε
    rw [hf x, he]
    exact ⟨hD, gridCylinderIntegral_pos ε (Z ω) θ x c
      (fun s y t x h => mul_pos (HeatKernel.heat_pos (sub_pos.2 h) _) (hz s y t x 1 h.le)) hi,
      hpre ▸ phiPrecutGrid_le_tiltedPartition ε (Z ω) θ x c hD hDpos ⟨Q θ c c.2 x ⟨ω, hω⟩, hQ⟩⟩
  obtain ⟨K, _, hKf, hK⟩ := exists_tiltedPartition_secondMoment_bound P W hW Z hZ θ
  let a := 2 * |θ| + 1
  have hBG : ∃ a : ℝ, 0 < a ∧
      (⨆ y : ℝ, ENNReal.ofReal (Real.exp (-(a * |y|))) *
        ∫⁻ ω, ‖F ω y‖ₑ ^ (2 : ℝ) ∂P) < ⊤ := by
    refine ⟨a, by dsimp [a]; positivity, lt_of_le_of_lt (iSup_le fun y => ?_)
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := Real.exp (θ ^ 2 * (c : ℝ)))) (hKf c))⟩
    have heq : (∫⁻ ω, ‖F ω y‖ₑ ^ (2 : ℝ) ∂P) = ∫⁻ ω, ENNReal.ofReal (F ω y ^ 2) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq]
    have hm := hK c y (fun ω => F ω y) (hbound.mono fun ω h => by
      obtain ⟨hi, hp, hl⟩ := h y
      exact ⟨hi, hp.le, hl⟩)
    refine (mul_le_mul_right hm _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' ?_ le_rfl
    rw [pow_two (Real.exp (θ * y + θ ^ 2 * (c : ℝ) / 2)), ← Real.exp_add, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hy : θ * y ≤ |θ| * |y| := by
      rw [← abs_mul]
      exact le_abs_self _
    dsimp [a]
    nlinarith only [hy, abs_nonneg y]
  obtain ⟨hdet, U, hU, hread⟩ := isMildSolution_positiveCut P W hW Z hZ c hk.le F hF
    (hbound.mono fun ω h x => (h x).2.1) hFicm hBG
  have hmatch (t x : ℝ) :
      (fun ω => ∫ y in Ioi 0, heat (t - c) (x - y) * F ω y) =ᵐ[P]
        (fun ω => ∫ y in Ioi 0, heat (t - c) (x - y) * Φ c y ω) := by
    filter_upwards [hFmatch] with ω hω
    simp_rw [hω]
  refine ⟨?_, U, ?_, ?_⟩
  · filter_upwards [hdet, hFmatch] with ω hw hω t x
    simpa only [hω] using hw t x
  · obtain ⟨hm, ha, J, hJ, hsol⟩ := hU
    refine ⟨hm, ha, J, hJ, fun t ht x => ?_⟩
    obtain ⟨X, hX, he⟩ := hsol t ht x
    exact ⟨X, hX, he.trans ((hmatch t x).add EventuallyEq.rfl)⟩
  · filter_upwards [hcyl, hFmatch, hread] with ω hω hFω hUω t ht x
    obtain ⟨hfull, he⟩ := hω ⟨t, hk.trans t.2⟩ x
    choose hleft hleft_eq using hω c
    have hsplit := (gridCylinderIntegral_lastMesh ε (Z ω) θ x ⟨t, hk.trans t.2⟩ k hk t.2 ht
      hfull hleft).2
    rw [he, hsplit, (hUω t x).2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change physicalGreen (Z ω) t x c y t.2 * gridCylinderIntegral ε (Z ω) θ c y c.2 (hleft y) =
      physicalGreen (Z ω) t x c y t.2 * F ω y
    rw [← hleft_eq y, hFω y]

/-- The grid mild formula of `eq:phiepsmild` with the initial and pre-cut corrections of KS-E41. -/
theorem phiPlusGrid_mild_provider {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → NormalizedGreenFunction)
    (hZ : IsNormalizedGreenField P W Z) (ε : Ioi (0 : ℝ)) (θ : ℝ) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧
    ∃ Q : (t : Ioi (0 : ℝ)) → ℝ → E → PathLaw 0 t,
      (∀ t x, Measurable (Q t x)) ∧
    ∃ hD : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        Integrable (tiltedPartitionWeight (Z ω) θ t x t.2),
    ∃ hDpos : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        0 < tiltedPartition (Z ω) θ t x t.2 (hD t x ω),
    ∃ hQ : ∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        IsTiltedPolymer (Z ω) θ t x t.2 (hD t x ω) (hDpos t x ω) (Q t x ω),
    ∃ hGrid : ∀ (t x s y : ℝ) (hst : s < t),
        IntegrableOn (gridHeatWeight ε s ⟨t, hst⟩ y x) (positiveOrthant _),
    ∃ Φ : Ioi (0 : ℝ) → ℝ → Ω → ℝ,
      Measurable (fun p : Ω × Ioi (0 : ℝ) × ℝ => Φ p.2.1 p.2.2 p.1) ∧
      (∀ (t : Ioi (0 : ℝ)) (x : ℝ), Measurable[noiseFiltration P W 0 t t.2.le] (Φ t x)) ∧
      (∀ (t : Ioi (0 : ℝ)) (x : ℝ) (ω : E),
        Φ t x ω = phiPrecutGrid ε (Z ω) θ t x t.2
          (hD t x ω) (hDpos t x ω) ⟨Q t x ω, hQ t x ω⟩) ∧
      ∃ J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P,
        IsWalshIntegral P W 0 (noiseFiltration P W 0) J ∧
        ∀ (t : Ioi (0 : ℝ)) (x : ℝ), 0 < x →
          let f := gridInitialIntegrand ε θ t x t.2 (fun y => hGrid t x 0 y t.2)
          IntegrableOn f (Ioi 0) ∧
          ∃ X : walshDomain P 0 (noiseFiltration P W 0),
            ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
              =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
              gridWalshIntegrand ε Φ t x (hGrid t x) ∧
            ∀ᵐ ω ∂P, ∃ hω : ω ∈ E,
              let e : E := ⟨ω, hω⟩
              phiPlusGrid ε (Z ω) θ t x t.2
                (hD t x e) (hDpos t x e) ⟨Q t x e, hQ t x e⟩ =
                (∫ y in Ioi 0, f y) + (J X : Ω → ℝ) ω := by
  classical
  obtain ⟨E, hE, hEae, Q, hQmeas, hD, hDpos, hQ, Φ, hm, hadapt, hI, hread⟩ :=
    exists_phiPrecutGrid_version P W hW Z hZ ε θ
  let hGrid (t x s y : ℝ) (hst : s < t) :=
    Classical.choose (gridHeatWeight_integrableOn_and_bounds ε t x s y hst)
  let j (t : Ioi (0 : ℝ)) (x : ℝ) :=
    gridInitialIntegrand ε θ t x t.2 (fun z => hGrid t x 0 z t.2)
  obtain ⟨hheat, U, hmild, hUread⟩ := exists_mildSolution_positiveExponential P W hW Z hZ θ
  obtain ⟨_, _, J, hJ, hsol⟩ := hmild
  have hcyl : ∀ᵐ ω ∂P, ∀ (t : Ioi (0 : ℝ)) x, ∃ hΦ : IntegrableOn
      (gridGreenWeight ε (Z ω) θ t x t.2) (positiveOrthant _),
      Φ t x ω = gridCylinderIntegral ε (Z ω) θ t x t.2 hΦ :=
    hEae.mono fun ω hω t x => ⟨hI t x ⟨ω, hω⟩, (hread t x ⟨ω, hω⟩).1⟩
  obtain ⟨K, hKm, hKf, hK⟩ := exists_tiltedPartition_secondMoment_bound P W hW Z hZ θ
  have hmoment (s : Ioi (0 : ℝ)) (y : ℝ) :
      (∫⁻ ω, ENNReal.ofReal (Φ s y ω ^ 2) ∂P) ≤
        ENNReal.ofReal (Real.exp (θ * y + θ ^ 2 * (s : ℝ) / 2) ^ 2) * K s := by
    apply hK s y (Φ s y)
    filter_upwards [hEae, isRnField_ae_positive Ω P W hW Z hZ] with ω hω hz
    let e : E := ⟨ω, hω⟩
    refine ⟨hD s y e, ?_, ?_⟩
    · rw [(hread s y e).1]
      exact (gridCylinderIntegral_pos ε (Z ω) θ y s
        (fun a b c d h => mul_pos (HeatKernel.heat_pos (sub_pos.2 h) _) (hz a b c d 1 h.le)) (hI s y e)).le
    · rw [(hread s y e).2.1]
      exact phiPrecutGrid_le_tiltedPartition ε (Z ω) θ y s
        (hD s y e) (hDpos s y e) ⟨Q s y e, hQ s y e⟩
  let Goal (t : Ioi (0 : ℝ)) (x : ℝ) :=
    IntegrableOn (j t x) (Ioi 0) ∧
    ∃ X : walshDomain P 0 (noiseFiltration P W 0),
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] gridWalshIntegrand ε Φ t x (hGrid t x) ∧
      Φ t x =ᵐ[P] fun ω => (∫ y in Ioi 0, j t x y) + (J X : Ω → ℝ) ω
  -- On the first interval, use the free heat solution with the positive initial cutoff.
  have hbase : ∀ t : Ioi (0 : ℝ), (t : ℝ) ≤ ε → ∀ x, Goal t x := by
    have hmatch : ∀ᵐ ω ∂P, ∀ (s : Ioi (0 : ℝ)), (s : ℝ) ≤ ε → ∀ y, Φ s y ω = U s y ω := by
      filter_upwards [hcyl, hUread] with ω hω hU s hs y
      obtain ⟨hi, he⟩ := hω s y
      exact (he.trans (gridCylinderIntegral_firstMesh ε (Z ω) θ s y hs hi).2).trans (hU s y).2.symm
    intro t ht x
    have hf (y : ℝ) : j t x y = Real.exp (θ * y) * heat (t : ℝ) (x - y) := by
      change gridInitialIntegrand ε θ t x t.2 (fun y => hGrid t x 0 y t.2) y = _
      unfold gridInitialIntegrand
      rw [GPlusGrid_firstMesh ε 0 t x y le_rfl ht, sub_zero, mul_comm]
    obtain ⟨X, hX, hval⟩ := hsol t t.2 x
    refine ⟨(hheat t x).congr (ae_of_all _ fun y => (hf y).symm), X, ?_, ?_⟩
    · filter_upwards [hX, Measure.quasiMeasurePreserving_fst.ae hmatch] with p hp hω
      rw [hp]
      by_cases hs : p.2.1 ∈ Ioo 0 (t : ℝ)
      · rw [indicator_of_mem hs, one_mul, gridWalshIntegrand, dite_eq_left hs,
          GPlusGrid_firstMesh ε p.2.1 ⟨t, hs.2⟩ x p.2.2 hs.1.le ht,
          hω ⟨p.2.1, hs.1⟩ (hs.2.le.trans ht) p.2.2]
      · rw [indicator_of_notMem hs, zero_mul, zero_mul, gridWalshIntegrand, dite_eq_right hs]
    · filter_upwards [hmatch, hval] with ω hω hv
      rw [hω t ht x]
      simpa only [hf, one_mul] using hv
  -- At each positive mesh cut, carry the pre-cut solution forward to the next slab.
  have hind (n : ℕ) : ∀ t : Ioi (0 : ℝ), (t : ℝ) ≤ ((n : ℝ) + 1) * ε → ∀ x, Goal t x := by
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      intro t ht x
      by_cases hs : (t : ℝ) ≤ ((n : ℝ) + 1) * ε
      · exact ih t hs x
      let k : ℤ := (n : ℤ) + 1
      have hk : (k : ℝ) = (n : ℝ) + 1 := by simp [k]
      have hkc : 0 < (k : ℝ) * ε := by rw [hk]; exact mul_pos (by positivity) ε.2
      let c : Ioi (0 : ℝ) := ⟨(k : ℝ) * ε, hkc⟩
      have hct : (c : ℝ) < t := by change (k : ℝ) * ε < t; rw [hk]; exact lt_of_not_ge hs
      have htt : (t : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * ε := by simpa [hk, Nat.cast_succ] using ht
      have hprev (y : ℝ) : Goal c y := ih c (by change (k : ℝ) * ε ≤ _; rw [hk]) y
      let B := ENNReal.ofReal (Real.exp (θ ^ 2 * (c : ℝ))) * K c
      have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hKf c)
      have hBΦ (s : Ioi (0 : ℝ)) (hsc : (s : ℝ) < c) (y : ℝ) :
          (∫⁻ ω, ENNReal.ofReal (Φ s y ω ^ 2) ∂P) ≤ B * ENNReal.ofReal (Real.exp (2 * θ * y)) := by
        refine (hmoment s y).trans ?_
        rw [pow_two (Real.exp _), ← Real.exp_add,
          show θ * y + θ ^ 2 * (s : ℝ) / 2 + (θ * y + θ ^ 2 * (s : ℝ) / 2) =
            2 * θ * y + θ ^ 2 * (s : ℝ) by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        have hle := mul_le_mul_of_nonneg_left hsc.le (sq_nonneg θ)
        exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)))
          (hKm hsc.le)).trans_eq (by unfold B; ac_rfl)
      -- Compose the early noise at the restart time using weighted stochastic Fubini.
      let d (y : ℝ) : ℝ := ∫ z in Ioi 0, j c y z
      let D (y : ℝ) (ω : Ω) := Φ c y ω - d y
      let A (y : ℝ) := GPlusGrid ε t x c y hct (hGrid t x c y hct)
      have hdm : Measurable d := by
        have hjm : Measurable (fun p : ℝ × ℝ => j c p.1 p.2) :=
          ((measurable_gridHeat_endpoints ε 0 c (fun z y => hGrid c y 0 z hkc)).comp measurable_swap).mul
            ((measurable_const.mul measurable_snd).exp)
        exact (hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
      have hDm : Measurable (Function.uncurry D) :=
        (hm.comp (f := fun p : ℝ × Ω => (p.2, c, p.1))
          (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).sub
          (hdm.comp measurable_fst)
      have hweight : IntegrableOn (fun y =>
          heat ((t : ℝ) - c) (x - y) * Real.exp (θ * y)) (Ioi 0) :=
        (hheat ⟨(t : ℝ) - c, sub_pos.2 hct⟩ x).congr (ae_of_all _ fun _ => mul_comm _ _)
      obtain ⟨X, hX, hXval⟩ := earlyGridWalsh_comp P W ε θ x t k hkc hct Φ hm hGrid J
        hweight B hB hBΦ D hDm (fun y _ => by
          obtain ⟨X, hX, hXv⟩ := (hprev y).2
          refine ⟨X, hX, hXv.mono fun ω hω => ?_⟩
          change (J X : Ω → ℝ) ω = Φ c y ω - d y
          linarith only [hω])
      obtain ⟨hint, hdint, hdeq⟩ := gridInitialIntegrand_comp_atCut ε θ x t k hkc hct hGrid (hheat t x)
      have hXeval : ∀ᵐ ω ∂P,
          IntegrableOn (fun y => A y * Φ c y ω) (Ioi 0) ∧
          (∫ y in Ioi 0, A y * Φ c y ω) = (∫ z in Ioi 0, j t x z) + (J X : Ω → ℝ) ω := by
        filter_upwards [hXval] with ω hω
        have he y : A y * D y ω + A y * d y = A y * Φ c y ω := by dsimp [D]; ring
        refine ⟨(hω.1.add hdint).congr (ae_of_all _ he), ?_⟩
        calc
          _ = ∫ y in Ioi (0 : ℝ), (A y * D y ω + A y * d y) := integral_congr_ae (ae_of_all _ fun y => (he y).symm)
          _ = _ := by rw [integral_add hω.1 hdint, ← hω.2, hdeq, add_comm]
      -- Restart on the current slab and identify its Walsh map by uniqueness.
      obtain ⟨_, Uc, hUc, hUc_read⟩ :=
        gridCylinder_mild_restart P W hW Z hZ ε θ Φ hadapt hcyl k hkc
      obtain ⟨_, _, Jc, hJc, hUcsol⟩ := hUc
      obtain ⟨Y, hY, hYval⟩ := hUcsol t hct x
      obtain ⟨J', hJ', hJ_eq⟩ := exists_isWalshIntegral_restart_eq Ω P W 0 c hkc.le J hJ
      have hcompat := isNoiseCompatible_noiseFiltration_restart Ω P W hW 0 c hkc.le
      obtain ⟨J₀, _, hu⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW c _ hcompat
      have heJ : Jc = J' := (hu Jc hJc).trans (hu J' hJ').symm
      let Y' : walshDomain P 0 (noiseFiltration P W 0) :=
        ⟨Y, walshDomain_noiseFiltration_restart_le Ω P W 0 c hkc.le Y.2⟩
      have hYY : J Y' = Jc Y := (hJ_eq Y' Y rfl).trans (congrArg (fun f => f Y) heJ.symm)
      have hmY : ((Y' : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
          =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
          fun p => if p.2.1 ∈ Ioo (c : ℝ) (t : ℝ) then gridWalshIntegrand ε Φ t x (hGrid t x) p else 0 := by
        filter_upwards [hY, Measure.quasiMeasurePreserving_fst.ae hUc_read] with p hp hω
        change ((Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) p = _
        rw [hp]
        by_cases hs' : p.2.1 ∈ Ioo (c : ℝ) (t : ℝ)
        · have hs0 : p.2.1 ∈ Ioo 0 (t : ℝ) := ⟨hkc.trans hs'.1, hs'.2⟩
          rw [indicator_of_mem hs', one_mul, ite_eq_left hs', gridWalshIntegrand, dite_eq_left hs0,
            GPlusGrid_meshInterval ε p.2.1 (⟨t, hs'.2⟩ : Ioi p.2.1) x p.2.2 k hs'.1.le htt,
            hω ⟨p.2.1, hs'.1⟩ (hs'.2.le.trans htt) p.2.2]
        · rw [indicator_of_notMem hs', zero_mul, zero_mul, ite_eq_right hs']
      -- The separating time has zero product measure, so the two representatives sum.
      have hnull : ∀ᵐ p : Ω × (ℝ × ℝ) ∂(P.prod (volume : Measure (ℝ × ℝ))), p.2.1 ≠ (c : ℝ) := by
        have hnull' : ∀ᵐ s : ℝ ∂volume, s ≠ (c : ℝ) := by
          rw [ae_iff]
          simp
        have hp : ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), q.1 ≠ (c : ℝ) := by
          rw [Measure.volume_eq_prod]
          exact Measure.quasiMeasurePreserving_fst.ae hnull'
        exact Measure.quasiMeasurePreserving_snd.ae hp
      refine ⟨hint, X + Y', ?_, ?_⟩
      · let ν := P.prod (volume : Measure (ℝ × ℝ))
        have hi := Lp.coeFn_add (X : Lp ℝ 2 ν) (Y' : Lp ℝ 2 ν)
        filter_upwards [hi, hX, hmY, hnull] with p hp hx hy hne
        change ((X : Lp ℝ 2 ν) + (Y' : Lp ℝ 2 ν)) p = _
        rw [hp]
        change (X : Lp ℝ 2 ν) p + (Y' : Lp ℝ 2 ν) p = _
        rw [hx, hy]
        by_cases hst : p.2.1 ∈ Ioo 0 (t : ℝ)
        · rcases lt_or_gt_of_ne hne with hl | hl
          · rw [ite_eq_left (show p.2.1 ∈ Ioo 0 (c : ℝ) from ⟨hst.1, hl⟩),
              ite_eq_right (show p.2.1 ∉ Ioo (c : ℝ) (t : ℝ) from fun h => hl.not_gt h.1), add_zero]
          · rw [ite_eq_right (show p.2.1 ∉ Ioo 0 (c : ℝ) from fun h => hl.not_gt h.2),
              ite_eq_left (show p.2.1 ∈ Ioo (c : ℝ) (t : ℝ) from ⟨hl, hst.2⟩), zero_add]
        · rw [ite_eq_right (fun h : p.2.1 ∈ Ioo 0 (c : ℝ) => hst ⟨h.1, h.2.trans hct⟩),
            ite_eq_right (fun h : p.2.1 ∈ Ioo (c : ℝ) (t : ℝ) => hst ⟨hkc.trans h.1, h.2⟩),
            add_zero, gridWalshIntegrand, dite_eq_right hst]
      · rw [map_add]
        filter_upwards [Lp.coeFn_add (J X) (J Y'), hXeval, hYval, hUc_read] with ω ha hx hy huω
        rw [huω ⟨t, hct⟩ htt x, hy, one_mul, ha, hYY]
        have heq (y : ℝ) :
            heat ((t : ℝ) - c) (x - y) = GPlusGrid ε t x c y hct (hGrid t x c y hct) :=
          (GPlusGrid_meshInterval ε c ⟨t, hct⟩ x y k le_rfl htt _).symm
        have hconv : (∫ y in Ioi (0 : ℝ), heat ((t : ℝ) - c) (x - y) * Φ c y ω) =
            (∫ y in Ioi (0 : ℝ), A y * Φ c y ω) :=
          integral_congr_ae (ae_of_all _ fun y => congrArg (· * Φ c y ω) (heq y))
        rw [hconv, hx.2, add_assoc]
        rfl
  refine ⟨E, hE, hEae, Q, hQmeas, hD, hDpos, hQ, hGrid, Φ, hm, hadapt,
    fun t x ω => (hread t x ω).2.1, J, hJ, fun t x hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / ε)
  have ht : (t : ℝ) ≤ ((n : ℝ) + 1) * ε :=
    (div_le_iff₀ ε.2).1 (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨hi, X, hX, hv⟩ := hind n t ht x
  exact ⟨hi, X, hX, (hEae.and hv).mono fun ω ⟨hω, he⟩ =>
    ⟨hω, ((hread t x ⟨ω, hω⟩).2.2 hx).trans he⟩⟩

end PathLaws.KS

end
