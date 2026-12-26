module

public import GreensCDRP.Frozen.Setting.DiracEndpointsMemIcmm
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import GreensCDRP.Mild.FieldMeasurable
public import GreensCDRP.Polymer.OneSidedConditioningAux
public import GreensCDRP.Polymer.GridDeletionAux
public import PathLaws.Frozen.KS.HalfLineGrid.IsTiltedPolymer
public import PathLaws.Frozen.KS.HalfLineGrid.TiltedInitialMeasure
public import GreensCDRP.Polymer.SegmentCylinderFactorizationAux

@[expose] public section

open GreensCDRP MeasureTheory Set
open scoped ENNReal

namespace PathLaws.KS

/-- The tilted initial measure and terminal Dirac mass satisfy the admissibility
prerequisite for the endpoint mixture in Dunlap–Sørensen, `eq:Qdef`, by `GreensCDRP.withDensity_exp_mem_icm_of_mem_hoa`
and `GreensCDRP.dirac_endpoints_mem_icmm`. -/
theorem exponential_dirac_mem_icmm (θ x : ℝ) :
    ((tiltedInitialMeasure θ),
      Measure.dirac x) ∈ GreensCDRP.icmm 4 := by
  have hs : (fun y : ℝ => θ * y) ∈ GreensCDRP.asymptoticSlopeClass θ θ := by
    refine ⟨by fun_prop, ?_, ?_, ?_⟩
    · intro R
      refine ⟨|θ| * |R|, ?_⟩
      intro y hy
      rw [abs_mul]
      have hyR : |y| ≤ |R| :=
        abs_le.mpr ⟨by linarith [le_abs_self R, hy.1], by linarith [le_abs_self R, hy.2]⟩
      exact mul_le_mul_of_nonneg_left hyR (abs_nonneg θ)
    · have h : ∀ᶠ y : ℝ in Filter.atBot, θ * y / y = θ := by
        filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with y hy
        exact mul_div_cancel_right₀ θ (ne_of_lt hy)
      exact Filter.Tendsto.congr' (h.mono fun _ hx => hx.symm) tendsto_const_nhds
    · have h : ∀ᶠ y : ℝ in Filter.atTop, θ * y / y = θ := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        exact mul_div_cancel_right₀ θ (ne_of_gt hy)
      exact Filter.Tendsto.congr' (h.mono fun _ hx => hx.symm) tendsto_const_nhds
  have hm := GreensCDRP.withDensity_exp_mem_icm_of_mem_hoa hs
  exact (GreensCDRP.dirac_endpoints_mem_icmm x x _ _ hm hm 4).1

private theorem measurable_physicalGreen {A : Type*} [MeasurableSpace A]
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z) {s t : ℝ} (hst : s < t)
    (y x : A → ℝ) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun a => physicalGreen (Z a) t (x a) s (y a) hst) := by
  have hpoint : Measurable (fun a => ((⟨(s, y a, t, x a), hst.le⟩ :
      ↥timeOrderedQuadruples), (1 : ℝ))) :=
    ((measurable_const.prodMk (hy.prodMk (measurable_const.prodMk hx))).subtype_mk).prodMk
      measurable_const
  exact (measurable_heat.comp (measurable_const.prodMk (hx.sub hy))).mul
    ((measurable_continuousMap_orderedQuad_eval Z hZ).comp (measurable_id.prodMk hpoint))

private theorem measurable_tiltedPinnedWeight {A : Type*} [MeasurableSpace A]
    {n : ℕ} (Z : A → NormalizedGreenFunction) (hZ : Measurable Z)
    (θ x : ℝ) (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ)
    (q : A → (Fin (n + 1) → ℝ)) (hq : Measurable q) :
    Measurable (fun a => tiltedPinnedWeight (Z a) θ x τ hτ (q a)) := by
  have hpad : Measurable (fun a => (Fin.snoc (q a) x : Fin (n + 2) → ℝ)) :=
    (continuous_id.finSnoc (A := fun _ : Fin (n + 2) => ℝ)
      (continuous_const (y := x))).measurable.comp hq
  unfold tiltedPinnedWeight tiltedGreenWeight
  exact (measurable_const.mul ((measurable_pi_apply 0).comp hpad)).exp.mul
    (Finset.measurable_prod _ fun i _ => measurable_physicalGreen Z hZ _
      _ _ ((measurable_pi_apply i.castSucc).comp hpad) ((measurable_pi_apply i.succ).comp hpad))

private theorem tilted_partition_eq_lintegral (z : NormalizedGreenFunction) (θ t x : ℝ)
    (ht : 0 < t) :
    measureToMeasurePartitionFunction z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x) =
      ∫⁻ y, ENNReal.ofReal (tiltedPartitionWeight z θ t x ht y) := by
  -- Evaluate the terminal Dirac mass and move the starting density into the integral.
  rw [measureToMeasurePartitionFunction, lintegral_dirac, superposition]
  change (∫⁻ y, ENNReal.ofReal (physicalGreen z t x 0 y ht) ∂tiltedInitialMeasure θ) = _
  have hm : Measurable (fun y => ENNReal.ofReal (physicalGreen z t x 0 y ht)) :=
    (measurable_physicalGreen (fun _ : ℝ => z) measurable_const ht
      id (fun _ => x) measurable_id measurable_const).ennreal_ofReal
  rw [tiltedInitialMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (Real.exp_pos (θ * y)).le).symm

/-- The denominator in Dunlap–Sørensen, `eq:Qdef`, is the finite positive
measure-to-measure partition `GreensCDRP.measureToMeasurePartitionFunction` with
the tilted initial measure and a terminal Dirac mass. -/
theorem tiltedPartition_of_m2m (z : NormalizedGreenFunction) (θ t x : ℝ)
    (ht : 0 < t)
    (hgreen : ∀ y, 0 ≤ physicalGreen z t x 0 y ht)
    (hpartPos : 0 < measureToMeasurePartitionFunction z 1 0 t ht
      (tiltedInitialMeasure θ) (Measure.dirac x))
    (hpartFinite : measureToMeasurePartitionFunction z 1 0 t ht
      (tiltedInitialMeasure θ) (Measure.dirac x) < ∞) :
    ∃ hD : Integrable (tiltedPartitionWeight z θ t x ht),
      0 < tiltedPartition z θ t x ht hD ∧
      ENNReal.ofReal (tiltedPartition z θ t x ht hD) =
        measureToMeasurePartitionFunction z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x) := by
  have hm : Measurable (tiltedPartitionWeight z θ t x ht) :=
    (measurable_const.mul measurable_id).exp.mul
      (measurable_physicalGreen (fun _ : ℝ => z) measurable_const ht
        id (fun _ => x) measurable_id measurable_const)
  have hnonneg : ∀ y, 0 ≤ tiltedPartitionWeight z θ t x ht y :=
    fun y => mul_nonneg (Real.exp_pos _).le (hgreen y)
  have hmass := tilted_partition_eq_lintegral z θ t x ht
  have hD := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ hnonneg)).mp (hmass ▸ hpartFinite.ne)
  have hreal : ENNReal.ofReal (tiltedPartition z θ t x ht hD) =
      measureToMeasurePartitionFunction z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x) :=
    (ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ hnonneg)).trans hmass.symm
  exact ⟨hD, ENNReal.ofReal_pos.mp (hreal ▸ hpartPos), hreal⟩

private theorem measurable_snoc_pin {n : ℕ} (x : ℝ) :
    Measurable (fun q : Fin (n + 1) → ℝ => (Fin.snoc q x : Fin (n + 2) → ℝ)) :=
  (continuous_id.finSnoc (A := fun _ : Fin (n + 2) => ℝ)
    (continuous_const (y := x))).measurable

/-- The full-grid law in Dunlap–Sørensen, `eq:Qdef` with KS-E38, tested
after evaluating the terminal Dirac mass in `GreensCDRP.m2m_grid_lintegral_local`. -/
private theorem tiltedPinned_grid_lintegral (z : NormalizedGreenFunction) (θ t x : ℝ) (ht : 0 < t)
    (M : PathLaw 0 t) {n : ℕ} (τ : Fin (n + 2) → Icc (0 : ℝ) t) (hτ : StrictMono τ)
    (hleft : (τ 0).1 = 0) (hright : (τ (Fin.last (n + 1))).1 = t)
    (hgrid : ∃ hdenPos hdenFinite hpartitionField hstep,
      M.toMeasure.map (pathGrid τ) =
        m2mFiniteDimLaw z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x)
          (exponential_dirac_mem_icmm θ x) τ hτ hleft hright
          hdenPos hdenFinite hpartitionField hstep)
    (H : (Fin (n + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ X, H (pathGrid τ X) ∂M.toMeasure) =
      ∫⁻ q : Fin (n + 1) → ℝ,
        ENNReal.ofReal (tiltedPinnedWeight z θ x (fun i => (τ i).1)
          ((Subtype.strictMono_coe _).comp hτ) q) /
          measureToMeasurePartitionFunction z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x) *
          H (Fin.snoc q x) := by
  let times := fun i => (τ i).1
  let hTimes : StrictMono times := (Subtype.strictMono_coe _).comp hτ
  let D := measureToMeasurePartitionFunction z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x)
  let G (a : Fin (n + 2) → ℝ) := ∏ i : Fin (n + 1),
    physicalGreen z (times i.succ) (a i.succ) (times i.castSucc) (a i.castSucc)
      (hTimes Fin.castSucc_lt_succ)
  let f (q : Fin (n + 1) → ℝ) := ENNReal.ofReal (tiltedPinnedWeight z θ x times hTimes q) /
    D * H (Fin.snoc q x)
  have hG : Measurable G := Finset.measurable_prod _ fun i _ =>
    measurable_segment_green z 1 _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)
  have hf : Measurable f :=
    ((measurable_tiltedPinnedWeight (fun _ : (Fin (n + 1) → ℝ) => z)
      measurable_const θ x times hTimes id measurable_id).ennreal_ofReal.div
      measurable_const).mul (hH.comp (measurable_snoc_pin x))
  let : SigmaFinite (tiltedInitialMeasure θ) := by
    unfold tiltedInitialMeasure
    infer_instance
  have hev := m2m_grid_lintegral_local z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x)
    (exponential_dirac_mem_icmm θ x) M τ hτ hleft hright hgrid H hH
  -- Split off the start coordinate in the Lebesgue grid and use Tonelli.
  change _ = ∫⁻ q, f q
  rw [hev, grid_lintegral_split 0 f hf]
  have hcons : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) :=
    (continuous_fst.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_snd).measurable
  have hfprod := hf.comp hcons
  have hswap : (∫⁻ w : Fin n → ℝ, ∫⁻ y : ℝ, f (Fin.cons y w)) =
      ∫⁻ y : ℝ, ∫⁻ w : Fin n → ℝ, f (Fin.cons y w) :=
    (lintegral_prod_symm _ hfprod.aemeasurable).symm.trans (lintegral_prod _ hfprod.aemeasurable)
  simp only [Fin.insertNth_zero', lintegral_dirac]
  rw [hswap]
  have hpad : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.snoc (Fin.cons p.1 p.2) x : Fin (n + 2) → ℝ)) :=
    (measurable_snoc_pin x).comp hcons
  have hstart : Measurable (fun y : ℝ => ∫⁻ w : Fin n → ℝ,
      ENNReal.ofReal (G (Fin.snoc (Fin.cons y w) x)) / D *
        H (Fin.snoc (Fin.cons y w) x)) :=
    (((hG.comp hpad).ennreal_ofReal.div measurable_const).mul (hH.comp hpad)).lintegral_prod_right'
  simp_rw [Fin.cons_snoc_eq_snoc_cons]
  change (∫⁻ y, ∫⁻ w : Fin n → ℝ,
    ENNReal.ofReal (G (Fin.snoc (Fin.cons y w) x)) / D *
      H (Fin.snoc (Fin.cons y w) x) ∂volume ∂tiltedInitialMeasure θ) = _
  rw [tiltedInitialMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hstart]
  apply lintegral_congr
  intro y
  let F (w : Fin n → ℝ) := ENNReal.ofReal (G (Fin.snoc (Fin.cons y w) x)) / D *
    H (Fin.snoc (Fin.cons y w) x)
  have hsection := hpad.comp ((measurable_const (a := y)).prodMk measurable_id)
  have hF : Measurable F :=
    ((hG.comp hsection).ennreal_ofReal.div measurable_const).mul (hH.comp hsection)
  change ENNReal.ofReal (Real.exp (θ * y)) * (∫⁻ w, F w) = _
  rw [← lintegral_const_mul _ hF]
  apply lintegral_congr
  intro w
  dsimp [F, f, tiltedPinnedWeight, tiltedGreenWeight, G]
  rw [Fin.snoc_apply_zero, Fin.cons_zero]
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le, div_eq_mul_inv, mul_assoc]

private theorem measurable_pathGrid {t : ℝ} {ι : Type*} (τ : ι → Icc (0 : ℝ) t) :
    Measurable (pathGrid τ) :=
  Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i)

private theorem tiltedPinned_integrable_slice (z : NormalizedGreenFunction) (θ x : ℝ)
    {n : ℕ} (τ : Fin (n + 2) → ℝ) (hτ : StrictMono τ) (hleft : τ 0 = 0)
    (hpart : ∀ t (ht : 0 < t) x, Integrable (tiltedPartitionWeight z θ t x ht))
    (u : Fin n → ℝ) :
    Integrable (fun y => tiltedPinnedWeight z θ x τ hτ (Fin.cons y u)) := by
  let tail := Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) u x
  have hfirst : 0 < τ 1 := by
    rw [← hleft]
    exact hτ (by simp : (0 : Fin (n + 2)) < 1)
  -- Only the first Green factor depends on the starting site.
  let C := ∏ i : Fin n, physicalGreen z (τ i.succ.succ) (tail i.succ)
    (τ i.succ.castSucc) (tail i.castSucc) (hτ Fin.castSucc_lt_succ)
  convert (hpart (τ 1) hfirst (tail 0)).mul_const C using 1
  funext y
  have hpad : (Fin.snoc (Fin.cons y u) x : Fin (n + 2) → ℝ) = Fin.cons y tail :=
    (Fin.cons_snoc_eq_snoc_cons y u x).symm
  rw [tiltedPinnedWeight, hpad, tiltedGreenWeight, Fin.prod_univ_succ, ← mul_assoc]
  simp only [tiltedPartitionWeight, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
    Fin.succ_zero_eq_one, Fin.cons_one, ← Fin.succ_castSucc, hleft, C]

/-- Evaluating the Dirac factor and integrating the starting coordinate in
Dunlap–Sørensen, `eq:Qdef` with KS-E38, gives the terminal pin and both
characterizing marginals from `GreensCDRP.m2mFiniteDimLaw`. -/
theorem isTiltedPolymer_of_m2m (z : NormalizedGreenFunction) (θ t x : ℝ) (ht : 0 < t)
    (M : PathLaw 0 t)
    (hpart : ∀ s (hs : 0 < s) y, Integrable (tiltedPartitionWeight z θ s y hs))
    (hDpos : 0 < tiltedPartition z θ t x ht (hpart t ht x))
    (hD : ENNReal.ofReal (tiltedPartition z θ t x ht (hpart t ht x)) =
      measureToMeasurePartitionFunction z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x))
    (hgrid : ∀ (n : ℕ) (τ : Fin (n + 2) → Icc (0 : ℝ) t) (hτ : StrictMono τ)
      (hleft : (τ 0).1 = 0) (hright : (τ (Fin.last (n + 1))).1 = t),
      ∃ hdenPos hdenFinite hpartitionField hstep,
        M.toMeasure.map (pathGrid τ) =
          m2mFiniteDimLaw z 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x)
            (exponential_dirac_mem_icmm θ x) τ hτ hleft hright
            hdenPos hdenFinite hpartitionField hstep) :
    IsTiltedPolymer z θ t x ht (hpart t ht x) hDpos M := by
  let D := tiltedPartition z θ t x ht (hpart t ht x)
  have htest (n : ℕ) (τ : Fin (n + 2) → Icc (0 : ℝ) t) (hτ : StrictMono τ)
      (hleft : (τ 0).1 = 0) (hright : (τ (Fin.last (n + 1))).1 = t)
      (H : (Fin (n + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ X, H (pathGrid τ X) ∂M.toMeasure) =
        ∫⁻ q, ENNReal.ofReal (tiltedPinnedWeight z θ x (fun i => (τ i).1)
          ((Subtype.strictMono_coe _).comp hτ) q / D) * H (Fin.snoc q x) := by
    rw [tiltedPinned_grid_lintegral z θ t x ht M τ hτ hleft hright
      (hgrid n τ hτ hleft hright) H hH, ← hD]
    simp only [ENNReal.ofReal_div_of_pos hDpos, D]
  constructor
  · -- Test the complement of the terminal pin on a grid containing the endpoints.
    obtain ⟨n, τ, hτ, hleft, hright, _⟩ := exists_sorted_path_grid 0 t ht ∅
    let B : Set (Fin (n + 2) → ℝ) := {a | a (Fin.last (n + 1)) ≠ x}
    have hB : MeasurableSet B :=
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).compl
    have h := htest n τ hτ (congrArg Subtype.val hleft) (congrArg Subtype.val hright)
      (B.indicator 1) (measurable_const.indicator hB)
    change (∫⁻ X, ((pathGrid τ) ⁻¹' B).indicator 1 X ∂M.toMeasure) = _ at h
    rw [lintegral_indicator_one (hB.preimage (measurable_pathGrid τ))] at h
    apply ae_iff.mpr
    simpa [B, pathGrid, hright] using h
  · intro n τ hτ hleft hright
    let times := fun i => (τ i).1
    let hTimes : StrictMono times := (Subtype.strictMono_coe _).comp hτ
    let w := tiltedPinnedWeight z θ x times hTimes
    have hw : Measurable w :=
      measurable_tiltedPinnedWeight (fun _ => z) measurable_const θ x times hTimes id measurable_id
    obtain ⟨_, _, _, hstep, _⟩ := hgrid n τ hτ hleft hright
    have hw0 (q : Fin (n + 1) → ℝ) : 0 ≤ w q := by
      apply mul_nonneg (Real.exp_pos _).le
      apply Finset.prod_nonneg
      intro i _
      exact (segment_green_pos z 1 _ _ _ _ (hTimes Fin.castSucc_lt_succ)
        (hstep (Fin.snoc q x) i)).le
    -- The probability mass of the full grid normalizes its density.
    have hmass : (∫⁻ q, ENNReal.ofReal (w q / D)) = 1 := by
      simpa only [w, times, hTimes, lintegral_const, measure_univ, mul_one] using
        (htest n τ hτ hleft hright (fun _ => 1) measurable_const).symm
    have hnorm : Integrable (fun q => w q / D) :=
      (lintegral_ofReal_ne_top_iff_integrable (hw.div_const D).aestronglyMeasurable
        (ae_of_all _ fun q => div_nonneg (hw0 q) hDpos.le)).mp (hmass ▸ ENNReal.one_ne_top)
    have hwi : Integrable w := by
      have hDne : D ≠ 0 := hDpos.ne'
      simpa only [div_mul_cancel₀ _ hDne] using hnorm.mul_const D
    have hStart := tiltedPinned_integrable_slice z θ x times hTimes hleft hpart
    have hcons : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) =>
        (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod volume) volume := by
      simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero', Measure.volume_eq_prod] using
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    -- Tonelli yields the integrable marginal after integrating the starting coordinate.
    have hsumi : Integrable (fun u : Fin n → ℝ => ∫ y, w (Fin.cons y u)) :=
      (hcons.integrable_comp_of_integrable hwi).integral_prod_right
    have hfirst : pathMarginal M (fun i : Fin (n + 1) => τ i.castSucc) =
        volume.withDensity (fun q => ENNReal.ofReal (w q / D)) := by
      ext B hB
      let proj (a : Fin (n + 2) → ℝ) := fun i : Fin (n + 1) => a i.castSucc
      have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
      have hh := htest n τ hτ hleft hright ((proj ⁻¹' B).indicator 1)
        (measurable_const.indicator (hB.preimage hproj))
      let S := pathGrid (fun i : Fin (n + 1) => τ i.castSucc) ⁻¹' B
      have hS : MeasurableSet S := hB.preimage (measurable_pathGrid _)
      change (∫⁻ X, S.indicator 1 X ∂M.toMeasure) = _ at hh
      rw [lintegral_indicator_one hS] at hh
      rw [pathMarginal, Measure.map_apply (measurable_pathGrid _) hB,
        withDensity_apply _ hB, ← lintegral_indicator hB, hh]
      apply lintegral_congr
      intro q
      have hproj_pin : proj (Fin.snoc q x) = q := by
        funext i
        simp [proj]
      change _ * B.indicator (fun _ => (1 : ℝ≥0∞)) (proj (Fin.snoc q x)) = _
      rw [hproj_pin]
      by_cases hq : q ∈ B
      · simp only [indicator_of_mem hq, mul_one, w, times]
      · simp only [indicator_of_notMem hq, mul_zero]
    refine ⟨hStart, hwi, hsumi, hfirst, ?_⟩
    let proj : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := (0 : Fin (n + 1)).removeNth
    have hproj : Measurable proj := Measurable.of_eval fun _ => measurable_pi_apply _
    have hmap : pathMarginal M (fun i : Fin n => τ i.succ.castSucc) =
        (pathMarginal M (fun i : Fin (n + 1) => τ i.castSucc)).map proj := by
      unfold pathMarginal
      rw [Measure.map_map hproj (measurable_pathGrid _)]
      rfl
    rw [hmap, hfirst]
    apply grid_map_withDensity_removeNth 0 _ _ (hw.div_const D).ennreal_ofReal
    intro u
    simp only [Fin.insertNth_zero']
    rw [← ofReal_integral_eq_lintegral_ofReal ((hStart u).div_const D)
      (ae_of_all _ fun y => div_nonneg (hw0 (Fin.cons y u)) hDpos.le), integral_div]

/-- The cylinder integrals in Dunlap–Sørensen, `eq:Qdef`, are measurable in
the environment, so `GreensCDRP.measurable_path_law_of_sorted_grids` gives
measurability of the terminally pinned path laws. -/
theorem measurable_tiltedPolymer_of_m2m {A : Type*} [MeasurableSpace A]
    (Z : A → NormalizedGreenFunction) (hZ : Measurable Z) (θ t x : ℝ) (ht : 0 < t)
    (M : A → PathLaw 0 t)
    (hgrid : ∀ a (n : ℕ) (τ : Fin (n + 2) → Icc (0 : ℝ) t) (hτ : StrictMono τ)
      (hleft : (τ 0).1 = 0) (hright : (τ (Fin.last (n + 1))).1 = t),
      ∃ hdenPos hdenFinite hpartitionField hstep,
        (M a).toMeasure.map (pathGrid τ) =
          m2mFiniteDimLaw (Z a) 1 0 t ht (tiltedInitialMeasure θ) (Measure.dirac x)
            (exponential_dirac_mem_icmm θ x) τ hτ hleft hright
            hdenPos hdenFinite hpartitionField hstep) :
    Measurable M := by
  apply Measurable.subtype_mk
  apply measurable_path_law_of_sorted_grids ht M
  intro n τ hτ hleft hright B hB
  let times := fun i => (τ i).1
  let hTimes : StrictMono times := (Subtype.strictMono_coe _).comp hτ
  let D (a : A) := measureToMeasurePartitionFunction (Z a) 1 0 t ht
    (tiltedInitialMeasure θ) (Measure.dirac x)
  have hden : Measurable D := by
    simp_rw [D, tilted_partition_eq_lintegral]
    have hm : Measurable (fun p : A × ℝ => tiltedPartitionWeight (Z p.1) θ t x ht p.2) :=
      (measurable_const.mul measurable_snd).exp.mul
        (measurable_physicalGreen (Z ∘ Prod.fst) (hZ.comp measurable_fst) ht
          Prod.snd (fun _ => x) measurable_snd measurable_const)
    exact hm.ennreal_ofReal.lintegral_prod_right'
  let H : (Fin (n + 2) → ℝ) → ℝ≥0∞ := B.indicator 1
  have hH : Measurable H := measurable_const.indicator hB
  have hmeas : Measurable (fun a => ∫⁻ q : Fin (n + 1) → ℝ,
      ENNReal.ofReal (tiltedPinnedWeight (Z a) θ x times hTimes q) / D a *
        H (Fin.snoc q x)) :=
    (((measurable_tiltedPinnedWeight (Z ∘ Prod.fst) (hZ.comp measurable_fst)
      θ x times hTimes Prod.snd measurable_snd).ennreal_ofReal.div
      (hden.comp measurable_fst)).mul
      (hH.comp ((measurable_snoc_pin x).comp measurable_snd))).lintegral_prod_right'
  -- The test is the indicator of the prescribed cylinder.
  have hvalue (a : A) := tiltedPinned_grid_lintegral (Z a) θ t x ht (M a) τ hτ
    hleft hright (hgrid a n τ hτ hleft hright) H hH
  simp_rw [show ∀ a, (∫⁻ X, H (pathGrid τ X) ∂(M a).toMeasure) =
      (M a).toMeasure (pathGrid τ ⁻¹' B) from fun _ =>
    lintegral_indicator_one (hB.preimage (measurable_pathGrid τ))] at hvalue
  simp_rw [hvalue]
  exact hmeas

end PathLaws.KS

end
