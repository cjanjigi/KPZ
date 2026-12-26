module

public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineNoiseSigma
public import PathLaws.Frozen.KS.HalfLineSHE.HalfLineRawNoiseSigma
public import PathLaws.Frozen.KS.HalfLineSHE.IsHalfLineContinuousMildSolution
import PathLaws.Frozen.KS.HalfLineSHE.HalfLineMildSolutionUnique
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Walsh.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

namespace PathLaws.KS

open Filter GreensCDRP MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal

private theorem halfLineRawNoiseSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (σ : HalfLineSign) : halfLineRawNoiseSigma W σ ≤ mΩ := by
  unfold halfLineRawNoiseSigma
  exact iSup_le fun A => (hW.1 _).comap_le

private theorem halfLineRawNoiseSigma_le_halfLineNoiseSigma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (σ : HalfLineSign) :
    halfLineRawNoiseSigma W σ ≤ halfLineNoiseSigma P W σ := by
  unfold halfLineRawNoiseSigma halfLineNoiseSigma
  refine iSup_le fun A => le_sup_of_le_left (le_iSup_of_le A ?_)
  exact le_iSup_of_le (W (indicatorConstLp 2 A.2.2.1 A.2.2.2 1))
    (le_iSup_of_le ⟨hW.1 _, Filter.EventuallyEq.rfl⟩ le_rfl)

/-- S, `cor:phipmmeasurable`, names the restricted noise sigma-algebra. Lean's
`halfLineNoiseSigma` is its join with the ambient measurable null events. This
augmentation is the formalization's device for transferring measurability to the
original version; the reconstructed version is measurable for the raw restriction.
Changing an increment's representative preserves the augmented sigma-algebra by
`GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le`. -/
theorem halfLineNoiseSigma_eq_raw_sup_null
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign) :
    halfLineNoiseSigma P W σ = halfLineRawNoiseSigma W σ ⊔ nullSigmaAlgebra P := by
  refine le_antisymm ?_ (sup_le (halfLineRawNoiseSigma_le_halfLineNoiseSigma P W hW σ) le_sup_right)
  unfold halfLineNoiseSigma
  refine sup_le (iSup_le fun A => iSup_le fun f => iSup_le fun hf => ?_) le_sup_right
  have hA : Measurable[halfLineRawNoiseSigma W σ] (W (indicatorConstLp 2 A.2.2.1 A.2.2.2 1)) :=
    (comap_measurable _).mono (le_iSup_of_le A le_rfl) le_rfl
  exact (measurable_of_ae_eq_of_nullSigmaAlgebra_le P le_sup_right
    (hA.mono le_sup_left le_rfl) hf.1 hf.2).comap_le

private theorem aestronglyMeasurable_of_measurable_sup_null
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (m : MeasurableSpace Ω)
    (f : Ω → ℝ) (hf : Measurable[m ⊔ (@nullSigmaAlgebra Ω mΩ P)] f) :
    AEStronglyMeasurable[m] f P := by
  classical
  -- Use the sigma-algebra of raw events modulo ambient almost-everywhere equality.
  have hm : m ⊔ (@nullSigmaAlgebra Ω mΩ P) ≤ eventuallyMeasurableSpace m (ae P) := by
    refine sup_le le_eventuallyMeasurableSpace ?_
    unfold nullSigmaAlgebra
    exact MeasurableSpace.generateFrom_le fun A hA =>
      ⟨∅, @MeasurableSet.empty Ω m, ae_eq_empty.2 hA.2⟩
  -- The countably many rational strict superlevel sets determine the value.
  choose B hB hEq using fun q : ℚ => hm _ (hf (measurableSet_Ioi (a := (q : ℝ))))
  let v (q : ℚ) (ω : Ω) : EReal := if ω ∈ B q then ((q : ℝ) : EReal) else ⊥
  have hv (q : ℚ) : Measurable[m] (v q) := by
    let _ : MeasurableSpace Ω := m
    exact measurable_const.ite (hB q) measurable_const
  let g (ω : Ω) := (⨆ q : ℚ, v q ω).toReal
  have hg : Measurable[m] g := by
    let _ : MeasurableSpace Ω := m
    exact measurable_ereal_toReal.comp (Measurable.iSup hv)
  refine ⟨g, hg.stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr hEq] with ω hω
  have hval : (⨆ q : ℚ, v q ω) = (f ω : EReal) := by
    refine le_antisymm (iSup_le fun q => ?_) (le_of_not_gt fun hlt => ?_)
    · by_cases hq : ω ∈ B q
      · have hfq : (q : ℝ) < f ω := (hω q).mpr hq
        rw [show v q ω = (q : ℝ) from ite_eq_left hq]
        exact EReal.coe_le_coe_iff.mpr hfq.le
      · rw [show v q ω = ⊥ from ite_eq_right hq]
        exact bot_le
    · obtain ⟨q, hl, hu⟩ := EReal.exists_rat_btwn_of_lt hlt
      have hq : ω ∈ B q := (hω q).mp (EReal.coe_lt_coe_iff.mp hu)
      have hle := le_iSup (fun r => v r ω) q
      rw [show v q ω = (q : ℝ) from ite_eq_left hq] at hle
      exact (not_lt_of_ge hle) hl
  rw [show g ω = (⨆ q : ℚ, v q ω).toReal from rfl, hval, EReal.toReal_coe]

private theorem exists_walsh_cut
    {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (A H : Set ℝ) (hA : MeasurableSet A) (hH : MeasurableSet H)
    (cap : ℝ → ℝ) (hcap : ∀ a b, Ioc a (cap b) = Ioc a b ∩ A)
    (hm : m ≤ mΩ)
    (G : (a : ℝ) → 0 ≤ a → MeasurableSpace Ω)
    (hG : ∀ a ha, G a ha ≤ (@noiseFiltration Ω mΩ P W) 0 a ha)
    (hYm : ∀ a b ha, a < cap b → ∀ Y : Ω → ℝ, Measurable[G a ha] Y → AEStronglyMeasurable[m] Y P)
    (hWm : ∀ a b, 0 ≤ a → a < cap b → ∀ B : Set ℝ,
      ∀ hB : MeasurableSet B, ∀ hBf : volume B ≠ ∞, B ⊆ H →
        Measurable[m] (W (indicatorConstLp 2 (measurableSet_Ioc.prod hB)
          (volume_Ioc_prod_ne_top a (cap b) hBf) 1)))
    (J : @walshDomain Ω mΩ P 0 ((@noiseFiltration Ω mΩ P W) 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : @IsWalshIntegral Ω mΩ P W 0 ((@noiseFiltration Ω mΩ P W) 0) J) (X : @walshDomain Ω mΩ P 0 G) :
    ∃ Y : @walshDomain Ω mΩ P 0 ((@noiseFiltration Ω mΩ P W) 0),
      ((Y : Lp ℝ 2 (P.prod volume)) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[P.prod volume]
        (fun q => (A ×ˢ H).indicator (fun _ => (1 : ℝ)) q.2 *
          (X : Lp ℝ 2 (P.prod volume)) q) ∧
      ∃ g : Ω → ℝ, Measurable[m] g ∧ (J Y : Ω → ℝ) =ᵐ[P] g := by
  classical
  let _ambient : MeasurableSpace Ω := mΩ
  let μ := P.prod (volume : Measure (ℝ × ℝ))
  let c (q : Ω × (ℝ × ℝ)) := (A ×ˢ H).indicator (fun _ => (1 : ℝ)) q.2
  have hc : MemLp c ∞ μ := by
    refine memLp_top_of_bound
      (((measurable_const.indicator (hA.prod hH)).comp measurable_snd).aestronglyMeasurable)
      1 (ae_of_all _ fun q => ?_)
    by_cases hq : q.2 ∈ A ×ˢ H
    · simp only [c, indicator_of_mem hq, norm_one, le_refl]
    · simp only [c, indicator_of_notMem hq, norm_zero, zero_le_one]
  -- Multiplication by the cutoff is continuous on the ambient L² space.
  let M := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (hc.toLp c)
  have hM (Z : Lp ℝ 2 μ) : (M Z : Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ] fun q => c q * Z q := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hc.toLp c) Z,
      hc.coeFn_toLp] with q hprod hq
    dsimp only [M]
    rw [ContinuousLinearMap.holderL_apply_apply, hprod, ContinuousLinearMap.mul_apply', hq]
  -- Readouts measurable for the target sigma-algebra define a closed submodule.
  let D := @walshDomain Ω mΩ P 0 ((@noiseFiltration Ω mΩ P W) 0)
  let T := (lpMeas ℝ ℝ m 2 P).comap J.toLinearMap
  let S := T.map D.subtype
  have hT : IsClosed (T : Set D) :=
    (isClosed_aestronglyMeasurable hm).preimage J.continuous
  have hS : IsClosed (S : Set (Lp ℝ 2 μ)) :=
    (isClosed_walshDomain P 0 ((@noiseFiltration Ω mΩ P W) 0)).isClosedEmbedding_subtypeVal.isClosedMap
      (T : Set D) hT
  -- The cutoff keeps each elementary coefficient and intersects its cell with the cutoff set.
  have hcut : @walshDomain Ω mΩ P 0 G ≤ S.comap M.toLinearMap := by
    refine walshDomain_le_of_isClosed P 0 G _ (hS.preimage M.continuous) ?_
    rintro Z ⟨a, b, ha, B, Y, hab, hB, hBf, hYG, hYLp, hZ⟩
    let B' := B ∩ H
    have hB' : MeasurableSet B' := hB.inter hH
    have hB'f : volume B' ≠ ∞ := ne_top_of_le_ne_top hBf (measure_mono inter_subset_left)
    let b' := cap b
    have hMZ : (M Z : Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ]
        fun q => Y q.1 * (Ioc a b' ×ˢ B').indicator (fun _ => (1 : ℝ)) q.2 := by
      filter_upwards [hM Z, hZ] with q hq hZq
      rw [hq, hZq]
      have hcell : q.2 ∈ Ioc a b' ×ˢ B' ↔
          q.2 ∈ Ioc a b ×ˢ B ∧ q.2 ∈ A ×ˢ H := by
        simp only [b', hcap, B', mem_prod, mem_inter_iff]
        tauto
      simp only [c, indicator_apply, hcell]
      split <;> split <;> simp_all
    by_cases hab' : a < b'
    · have hR : MeasurableSet (Ioc a b' ×ˢ B') := measurableSet_Ioc.prod hB'
      have hRf := volume_Ioc_prod_ne_top a b' hB'f
      have hY := hYG.mono (hG a ha) le_rfl
      let Z' : D := ⟨M Z, mem_walshDomain_of_ae_eq P 0 _ (M Z) a b' ha B' Y
        hR hRf hab' hY hYLp hMZ⟩
      have hread := hJ Z' a b' ha B' Y hR hRf hab' hY hYLp hMZ
      have hnoise := hWm a b ha hab' B' hB' hB'f inter_subset_right
      exact ⟨Z', (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mpr
        (((hYm a b ha hab' Y hYG).mul
          hnoise.stronglyMeasurable.aestronglyMeasurable).congr hread.symm), rfl⟩
    · have hzero : M Z = 0 := Lp.ext (hMZ.trans (by
        simp only [Ioc_eq_empty hab', empty_prod, indicator_empty, mul_zero]
        exact (Lp.coeFn_zero ℝ 2 μ).symm))
      change M Z ∈ S
      rw [hzero]
      exact S.zero_mem
  -- Density extends the readout measurability from elementary cells to the Walsh domain.
  obtain ⟨Y, hYT, hYX⟩ : M X ∈ S := hcut X.2
  have hY : AEStronglyMeasurable[m] (J Y : Ω → ℝ) P :=
    (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp hYT
  obtain ⟨g, hg, hJg⟩ := hY
  refine ⟨Y, ?_, g, hg.measurable, hJg⟩
  change ((D.subtype Y : Lp ℝ 2 μ) : Ω × (ℝ × ℝ) → ℝ) =ᵐ[μ] _
  rw [hYX]
  exact hM X

/-- Spatially cutting the Walsh domain of a smaller filtration gives a
restricted-noise-measurable readout when that filtration's coefficients have
raw representatives. This supplies the signed-quadrant Walsh approximation
step for S, `cor:phipmmeasurable`, by `walshDomain_le_of_isClosed` and the
elementary readout identity in `IsWalshIntegral`. -/
theorem exists_raw_halfLineWalsh_cut
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign) (G : (a : ℝ) → 0 ≤ a → MeasurableSpace Ω)
    (hG : ∀ a ha, G a ha ≤ noiseFiltration P W 0 a ha)
    (hGraw : ∀ a ha (Y : Ω → ℝ), Measurable[G a ha] Y →
      AEStronglyMeasurable[halfLineRawNoiseSigma W σ] Y P)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (X : walshDomain P 0 G) :
    ∃ Y : walshDomain P 0 (noiseFiltration P W 0),
      (((Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))]
        fun q => {y : ℝ | 0 < σ.1 * y}.indicator (fun _ => (1 : ℝ)) q.2.2 *
          ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q) ∧
      ∃ g : Ω → ℝ, Measurable[halfLineRawNoiseSigma W σ] g ∧ (J Y : Ω → ℝ) =ᵐ[P] g := by
  let H : Set ℝ := {y | 0 < σ.1 * y}
  have hH : MeasurableSet H := measurableSet_lt measurable_const (measurable_id.const_mul _)
  obtain ⟨Y, hY, g, hg, he⟩ := exists_walsh_cut (halfLineRawNoiseSigma W σ) P W univ H MeasurableSet.univ hH id
    (fun _ _ => (inter_univ _).symm) (halfLineRawNoiseSigma_le P W hW σ) G hG
    (fun a _ ha _ f hf => hGraw a ha f hf) (by
      intro a b ha hab B hB hBf hBH
      let R : HalfLineNoiseSet σ := ⟨Ioc a b ×ˢ B, (fun z hz => by
        have ht : 0 < z.1 := ha.trans_lt hz.1.1
        exact ⟨ht.le, (hBH hz.2).le, fun h => ht.ne' (congrArg Prod.fst h)⟩),
        measurableSet_Ioc.prod hB, volume_Ioc_prod_ne_top a b hBf⟩
      exact (comap_measurable _).mono (le_iSup_of_le R le_rfl) le_rfl) J hJ X
  exact ⟨Y, by simpa only [indicator_apply, mem_prod, mem_univ, true_and] using hY, g, hg, he⟩

/-- Time-supported Walsh readouts are adapted, as used for the stochastic integral
in Dunlap–Sørensen `eq:phiepsmild`. The overlap with the existence provider’s
terminal-time readout has a review waiver pending shared-module cleanup. -/
theorem measurable_walsh_readout_at_time
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (t : ℝ) (ht : 0 < t)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (X : walshDomain P 0 (noiseFiltration P W 0))
    (hX : ∀ᵐ z ∂P.prod (volume : Measure (ℝ × ℝ)), t < z.2.1 →
      (X : Lp ℝ 2 (P.prod volume)) z = 0) :
    Measurable[noiseFiltration P W 0 t ht.le] (J X : Ω → ℝ) := by
  obtain ⟨Y, hY, g, hg, he⟩ := exists_walsh_cut (noiseFiltration P W 0 t ht.le) P W (Iic t) univ measurableSet_Iic
    MeasurableSet.univ (fun b => min b t) (by
      intro a b
      ext s
      simp only [mem_Ioc, le_min_iff, mem_inter_iff, mem_Iic]
      tauto) (noiseFiltration_le P W hW.1 0 t ht.le) _ (fun _ _ => le_rfl)
    (fun a b ha hab f hf => (hf.mono
      (noiseFiltration_mono P W 0 a t ha (hab.le.trans (min_le_right b t))) le_rfl).stronglyMeasurable.aestronglyMeasurable)
    (by
      intro a b ha hab B hB hBf _
      have hb := Noise.indicatorConstLp_mem_timeBandL2
        (EReal.coe_lt_coe_iff.2 ht) (measurableSet_Ioc.prod hB)
        (volume_Ioc_prod_ne_top a (min b t) hBf)
        (fun q hq => ⟨EReal.coe_le_coe_iff.2 (ha.trans hq.1.1.le),
          EReal.coe_le_coe_iff.2 (hq.1.2.trans (min_le_right b t))⟩)
      exact (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ _ hb).mono
        (noiseSigma_le_noiseFiltration P W 0 t ht) le_rfl) J hJ X
  have hYX : Y = X := Subtype.ext (Lp.ext (by
    filter_upwards [hY, hX] with z hz hs
    rw [hz]
    by_cases hz' : z.2.1 ≤ t
    · simp [hz']
    · simp [hz', hs (lt_of_not_ge hz')]))
  subst Y
  exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P
    ((nullSigmaAlgebra_le_noiseSigma P W _ _ (EReal.coe_lt_coe_iff.2 ht)).trans
      (noiseSigma_le_noiseFiltration P W 0 t ht)) hg (Lp.stronglyMeasurable (J X)).measurable he

/-- A supported integrand adapted to both the ambient time filtration and the
augmented signed-quadrant noise has a raw-measurable Walsh readout, provided
it belongs to the Walsh domain for the intersection filtration. This is the
readout step for the Picard iterates in S, `cor:phipmmeasurable`. -/
theorem exists_raw_halfLineWalsh_readout_of_intersection_domain
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (X : walshDomain P 0 (fun a ha => noiseFiltration P W 0 a ha ⊓ halfLineNoiseSigma P W σ))
    (hX : ∀ᵐ q ∂P.prod (volume : Measure (ℝ × ℝ)), ¬ 0 < σ.1 * q.2.2 →
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q = 0) :
    ∃ Y : walshDomain P 0 (noiseFiltration P W 0),
      (Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) = X ∧
      ∃ g : Ω → ℝ, Measurable[halfLineRawNoiseSigma W σ] g ∧ (J Y : Ω → ℝ) =ᵐ[P] g := by
  have hG (a : ℝ) (ha : 0 ≤ a) (f : Ω → ℝ)
      (hf : Measurable[noiseFiltration P W 0 a ha ⊓ halfLineNoiseSigma P W σ] f) :
      AEStronglyMeasurable[halfLineRawNoiseSigma W σ] f P := by
    have hf' := hf.mono (inf_le_right : _ ≤ halfLineNoiseSigma P W σ) le_rfl
    rw [halfLineNoiseSigma_eq_raw_sup_null P W hW σ] at hf'
    exact aestronglyMeasurable_of_measurable_sup_null P _ f hf'
  obtain ⟨Y, hY, g, hg, hJY⟩ := exists_raw_halfLineWalsh_cut P W hW σ
    (fun a ha => noiseFiltration P W 0 a ha ⊓ halfLineNoiseSigma P W σ)
    (fun _ _ => inf_le_left) hG J hJ X
  refine ⟨Y, Lp.ext ?_, g, hg, hJY⟩
  filter_upwards [hY, hX] with q hYq hXq
  by_cases hq : q.2.2 ∈ {y : ℝ | 0 < σ.1 * y}
  · rw [hYq, indicator_of_mem hq, one_mul]
  · rw [hYq, indicator_of_notMem hq, zero_mul, hXq hq]

/-- Each section of the killed integrand in the limiting mild identity of
Dunlap–Sørensen `lem:hlSHE` is measurable for the intersection of the time
filtration and the augmented signed-quadrant noise if the field has both
measurability properties. The hypotheses use `IsHalfLineField` and
`halfLineNoiseSigma` for the two sigma-algebras. -/
theorem killedWalshIntegrand_measurable_intersection_section
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (σ : HalfLineSign)
    (F : halfLineDomain σ → Ω → ℝ) (hF : IsHalfLineField P W σ F)
    (hFσ : ∀ p, Measurable[halfLineNoiseSigma P W σ] (F p))
    (p : halfLineInterior σ) (q : ℝ × ℝ) (hq : 0 ≤ q.1) :
    Measurable[noiseFiltration P W 0 q.1 hq ⊓ halfLineNoiseSigma P W σ]
      (fun ω => killedWalshIntegrand σ F p (ω, q)) := by
  by_cases h : q.1 ∈ Ioo 0 p.1.1.1 ∧ 0 < σ.1 * q.2
  · let r : halfLineDomain σ := ⟨q, hq, h.2.le, fun e => h.1.1.ne' (congrArg Prod.fst e)⟩
    have hr : Measurable[noiseFiltration P W 0 q.1 hq ⊓ halfLineNoiseSigma P W σ] (F r) :=
      measurable_iff_comap_le.mpr (le_inf (hF.2 r).comap_le (hFσ r).comap_le)
    simpa only [killedWalshIntegrand, dite_eq_left h] using hr.const_mul
      (GPlus p.1.1.1 (σ.1 * p.1.1.2) q.1 (σ.1 * q.2) h.1.2)
  · simp only [killedWalshIntegrand, dite_eq_right h]
    exact measurable_const

/-- For the well-posedness argument in Dunlap–Sørensen `cor:phipmmeasurable`,
the killed convolution in `IsHalfLineMildSolution` has a raw-noise
representative if its integrand belongs to the Walsh domain for the
intersection filtration. The two domain representatives of the integrand
determine the same element of `Lp`. -/
theorem exists_raw_killedWalsh_readout
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (σ : HalfLineSign) (F : halfLineDomain σ → Ω → ℝ) (p : halfLineInterior σ)
    (J : walshDomain P 0 (noiseFiltration P W 0) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : IsWalshIntegral P W 0 (noiseFiltration P W 0) J)
    (X : walshDomain P 0 (noiseFiltration P W 0))
    (Y : walshDomain P 0 (fun a ha => noiseFiltration P W 0 a ha ⊓ halfLineNoiseSigma P W σ))
    (hX : ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] killedWalshIntegrand σ F p)
    (hY : ((Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] killedWalshIntegrand σ F p) :
    ∃ g : Ω → ℝ, Measurable[halfLineRawNoiseSigma W σ] g ∧ (J X : Ω → ℝ) =ᵐ[P] g := by
  have hYsupport : ∀ᵐ q ∂P.prod (volume : Measure (ℝ × ℝ)), ¬ 0 < σ.1 * q.2.2 →
      ((Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ) q = 0 := by
    filter_upwards [hY] with q hq hneg
    rw [hq, killedWalshIntegrand, dite_eq_right (fun h => hneg h.2)]
  obtain ⟨Z, hZY, g, hg, hJg⟩ :=
    exists_raw_halfLineWalsh_readout_of_intersection_domain P W hW σ J hJ Y hYsupport
  have hZX : Z = X := Subtype.ext (hZY.trans (Lp.ext (hY.trans hX.symm)))
  exact ⟨g, hg, hZX ▸ hJg⟩

private theorem exists_joint_version_of_dense_coordinates
    {Ω α : Type*} [MeasurableSpace Ω] [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α] (P : Measure Ω) (m : MeasurableSpace Ω)
    (D : ℕ → α) (hD : DenseRange D) (F : α → Ω → ℝ)
    (hFc : ∀ᵐ ω ∂P, Continuous (fun p => F p ω))
    (hF : ∀ k, ∃ f : Ω → ℝ, Measurable[m] f ∧ F (D k) =ᵐ[P] f) :
    ∃ G : α → Ω → ℝ,
      Measurable[m.prod ‹MeasurableSpace α›] (fun q : Ω × α => G q.2 q.1) ∧
      (∀ᵐ ω ∂P, ∀ p, F p ω = G p ω) := by
  classical
  choose f hf hFf using hF
  -- Select the first dense point within 1 / (n + 1) of the requested point.
  have hnear (n : ℕ) (p : α) : ∃ k, dist (D k) p < 1 / ((n : ℝ) + 1) := by
    simpa only [dist_comm] using
      hD.exists_dist_lt p (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  let a (n : ℕ) (p : α) : ℕ := Nat.find (hnear n p)
  have ha (p : α) : Tendsto (fun n => D (a n p)) atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (Nat.find_spec (hnear n p)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let G (p : α) (ω : Ω) := limsup (fun n => f (a n p) ω) atTop
  refine ⟨G, ?_, ?_⟩
  · -- Each selected evaluation is jointly measurable, hence so is its limsup.
    let _ : MeasurableSpace Ω := m
    change Measurable (fun q : Ω × α => G q.2 q.1)
    apply Measurable.limsup
    intro n
    exact Measurable.find
      (f := fun k (q : Ω × α) => f k q.1)
      (p := fun k (q : Ω × α) => dist (D k) q.2 < 1 / ((n : ℝ) + 1))
      (fun k => (hf k).comp measurable_fst)
      (fun k => measurableSet_lt (measurable_const.dist measurable_snd) measurable_const)
      (fun q => hnear n q.2)
  · -- On a common event the dense values agree and continuity identifies their limit.
    filter_upwards [hFc, ae_all_iff.mpr hFf] with ω hωc hω p
    have hlim : Tendsto (fun n => f (a n p) ω) atTop (𝓝 (F p ω)) :=
      (hωc.continuousAt.tendsto.comp (ha p)).congr fun n => hω (a n p)
    exact hlim.limsup_eq.symm

/-- Raw-noise coordinate representatives of a continuous Dirichlet solution
yield a version with the prescribed traces in Dunlap–Sørensen
`cor:phipmmeasurable`. The sealed `halfLineMildSolution_unique` identifies
this version with the given solution up to indistinguishability. -/
theorem halfLineMildSolution_measurable_of_raw_coordinate_versions
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (θ : ℝ) (σ : HalfLineSign) (U F : halfLineDomain σ → Ω → ℝ)
    (hU : IsHalfLineContinuousMildSolution P W σ θ U)
    (hF : IsHalfLineContinuousMildSolution P W σ θ F)
    (hRaw : ∀ p : halfLineDomain σ, ∃ f : Ω → ℝ,
      Measurable[halfLineRawNoiseSigma W σ] f ∧ F p =ᵐ[P] f) :
    Measurable[halfLineNoiseSigma P W σ] (fun ω p => U p ω) ∧
    ∃ V : halfLineDomain σ → Ω → ℝ,
      IsHalfLineField P W σ V ∧ HasHalfLineTraces σ θ V ∧
      Measurable[halfLineRawNoiseSigma W σ] (fun ω p => V p ω) ∧
      (∀ᵐ ω ∂P, ∀ p : halfLineDomain σ, U p ω = V p ω) := by
  classical
  have hm := halfLineRawNoiseSigma_le P W hW σ
  have hmAug := halfLineRawNoiseSigma_le_halfLineNoiseSigma P W hW σ
  -- Reconstruct the solution from countably many raw-measurable coordinates.
  have : Nonempty (halfLineDomain σ) :=
    ⟨⟨(1, 0), zero_le_one, by rw [mul_zero], fun h => one_ne_zero (congrArg Prod.fst h)⟩⟩
  obtain ⟨D, hD⟩ := exists_dense_seq (halfLineDomain σ)
  obtain ⟨G, hGm, hFG⟩ :=
    exists_joint_version_of_dense_coordinates P (halfLineRawNoiseSigma W σ) D hD F hF.2.2
      (fun k => hRaw (D k))
  -- Impose the deterministic traces at every sample, including the exceptional set.
  let V (p : halfLineDomain σ) (ω : Ω) :=
    if p.1.1 = 0 then Real.exp (σ.1 * θ * p.1.2)
    else if p.1.2 = 0 then 0 else G p ω
  have hVm : Measurable[(halfLineRawNoiseSigma W σ).prod
      (inferInstance : MeasurableSpace (halfLineDomain σ))]
      (fun q : Ω × halfLineDomain σ => V q.2 q.1) := by
    let _ : MeasurableSpace Ω := halfLineRawNoiseSigma W σ
    have ht : Measurable (fun q : Ω × halfLineDomain σ => q.2.1.1) :=
      (measurable_fst.comp measurable_subtype_coe).comp measurable_snd
    have hx : Measurable (fun q : Ω × halfLineDomain σ => q.2.1.2) :=
      (measurable_snd.comp measurable_subtype_coe).comp measurable_snd
    exact ((hx.const_mul _).exp).ite (measurableSet_eq_fun ht measurable_const)
      (measurable_const.ite (measurableSet_eq_fun hx measurable_const) hGm)
  have hVtr : HasHalfLineTraces σ θ V := by
    intro p ω
    refine ⟨fun ht => ite_eq_left ht, fun hx => ?_⟩
    have ht : p.1.1 ≠ 0 := fun ht => p.2.2.2 (Prod.ext ht hx)
    exact (ite_eq_right ht).trans (ite_eq_left hx)
  have hFV : ∀ᵐ ω ∂P, ∀ p, F p ω = V p ω := by
    filter_upwards [hFG] with ω hω p
    by_cases ht : p.1.1 = 0
    · exact ((hF.1.2.1 p ω).1 ht).trans ((hVtr p ω).1 ht).symm
    by_cases hx : p.1.2 = 0
    · exact ((hF.1.2.1 p ω).2 hx).trans ((hVtr p ω).2 hx).symm
    simpa only [V, ite_eq_right ht, ite_eq_right hx] using hω p
  have hVjoint : Measurable (fun q : Ω × halfLineDomain σ => V q.2 q.1) :=
    hVm.comp (show Measurable[_, (halfLineRawNoiseSigma W σ).prod
      (inferInstance : MeasurableSpace (halfLineDomain σ))]
      (fun q : Ω × halfLineDomain σ => (q.1, q.2)) from
        (measurable_fst.mono le_rfl hm).prodMk measurable_snd)
  have hVcoord (p : halfLineDomain σ) : Measurable[halfLineRawNoiseSigma W σ] (V p) := by
    let _ : MeasurableSpace Ω := halfLineRawNoiseSigma W σ
    exact hVm.comp (measurable_prodMk_right (y := p))
  have hVraw : Measurable[halfLineRawNoiseSigma W σ] (fun ω p => V p ω) := by
    let _ : MeasurableSpace Ω := halfLineRawNoiseSigma W σ
    exact Measurable.of_eval hVcoord
  -- The filtration contains ambient null events, so adaptation passes to the version.
  have hVfield : IsHalfLineField P W σ V := by
    refine ⟨hVjoint, fun p => ?_⟩
    have hn : nullSigmaAlgebra P ≤ noiseFiltration P W 0 p.1.1 p.2.1 := by
      unfold noiseFiltration
      exact le_iInf fun a => le_iInf fun b => le_iInf fun ha => le_iInf fun hb =>
        nullSigmaAlgebra_le_noiseSigma P W _ _ _
    exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hn (hF.1.1.2 p)
      (hVjoint.comp measurable_prodMk_right) (hFV.mono fun ω hω => (hω p).symm)
  -- Uniqueness identifies the given solution and the reconstructed version simultaneously.
  have hUF := halfLineMildSolution_unique P W θ σ U F hU hF
  have hUV : ∀ᵐ ω ∂P, ∀ p, U p ω = V p ω := by
    filter_upwards [hUF, hFV] with ω hUFω hFVω p
    exact (hUFω p).trans (hFVω p)
  refine ⟨?_, V, hVfield, hVtr, hVraw, hUV⟩
  -- Adjoin the ambient null events to recover measurability of the original field.
  have hUcoord (p : halfLineDomain σ) : Measurable[halfLineNoiseSigma P W σ] (U p) :=
    measurable_of_ae_eq_of_nullSigmaAlgebra_le P
      (show nullSigmaAlgebra P ≤ halfLineNoiseSigma P W σ from le_sup_right)
      ((hVcoord p).mono hmAug le_rfl)
      (hU.1.1.1.comp measurable_prodMk_right) (hUV.mono fun _ hω => hω p)
  let _ : MeasurableSpace Ω := halfLineNoiseSigma P W σ
  exact Measurable.of_eval hUcoord

end PathLaws.KS

end
