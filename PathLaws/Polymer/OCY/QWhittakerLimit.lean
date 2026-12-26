module

public import PathLaws.Polymer.OCY.QWhittakerMassLimit
public import PathLaws.Measure.Scheffe
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! # Weak convergence of the zero-drift q-Whittaker law -/

open Filter MeasureTheory Set PathLaws.Polymer.OCY
open scoped BigOperators ENNReal Topology Classical

namespace KPZErgodicity.GridTail

noncomputable section

private def latticeLaw (N : ℕ) (τ ε : PositiveTime) : Measure (QPartition N) :=
  qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)

private def latticeMass (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) : ℝ :=
  qWhittakerMass N (qWhittakerQ ε) (qWhittakerGamma τ ε) lam

private theorem latticeMass_nonneg (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    0 ≤ latticeMass N τ ε lam :=
  (q_whittaker_plancherel_probability N (qWhittakerQ ε) (qWhittakerGamma τ ε)).1 lam

private theorem latticeLaw_prob (N : ℕ) (τ ε : PositiveTime) :
    IsProbabilityMeasure (latticeLaw N τ ε) :=
  (q_whittaker_plancherel_probability N (qWhittakerQ ε) (qWhittakerGamma τ ε)).2

private theorem latticeLaw_singleton (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    (latticeLaw N τ ε) {lam} = ENNReal.ofReal (latticeMass N τ ε lam) := by
  simp [latticeLaw, latticeMass, qWhittakerLaw]

private theorem rowCell_measurable (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    MeasurableSet (rowCell N τ ε lam) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

private theorem rowCell_volume (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N) :
    volume (rowCell N τ ε lam) = ENNReal.ofReal (ε.1^(N + 1)) := by
  simp only [rowCell, Real.volume_pi_Ico, add_sub_cancel_left, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow ε.2.le]

private theorem rowCell_unique {N : ℕ} {τ ε : PositiveTime} {lam mu : QPartition N} {x : TodaState N}
    (hl : x ∈ rowCell N τ ε lam) (hm : x ∈ rowCell N τ ε mu) : lam = mu := by
  have hfloor (kap : QPartition N) (h : x ∈ rowCell N τ ε kap) (i : Fin (N + 1)) :
      ⌊(x i - rowOffset N τ ε i) / ε.1⌋ = rowIndex kap i := by
    have hi := h i (Set.mem_univ i)
    change rowOffset N τ ε i + ε.1 * rowIndex kap i ≤ x i ∧
      x i < rowOffset N τ ε i + ε.1 * rowIndex kap i + ε.1 at hi
    refine Int.floor_eq_iff.mpr ⟨(le_div_iff₀ ε.2).2 ?_, (div_lt_iff₀ ε.2).2 ?_⟩
    · linarith only [hi.1]
    · linarith only [hi.2]
  apply Subtype.ext
  exact funext fun i => Int.ofNat_inj.mp ((hfloor lam hl i).symm.trans (hfloor mu hm i))

private def meshDensity (N : ℕ) (τ ε : PositiveTime) (x : TodaState N) : ℝ≥0∞ :=
  ∑' lam : QPartition N, (rowCell N τ ε lam).indicator
    (fun _ => ENNReal.ofReal (latticeMass N τ ε lam / ε.1^(N + 1))) x

private def meshMeasure (N : ℕ) (τ ε : PositiveTime) : Measure (TodaState N) :=
  volume.withDensity (meshDensity N τ ε)

private def meshTest (N : ℕ) (τ ε : PositiveTime) (g : QPartition N → ℝ) (x : TodaState N) : ℝ :=
  ∑' lam : QPartition N, (rowCell N τ ε lam).indicator (fun _ => g lam) x

private theorem meshDensity_at (N : ℕ) (τ ε : PositiveTime) (lam : QPartition N)
    (x : TodaState N) (hx : x ∈ rowCell N τ ε lam) :
    meshDensity N τ ε x = ENNReal.ofReal (latticeMass N τ ε lam / ε.1^(N + 1)) := by
  rw [meshDensity, tsum_eq_single lam (fun mu hmu =>
    Set.indicator_of_notMem (fun hm => hmu (rowCell_unique hm hx)) _), Set.indicator_of_mem hx]

private theorem meshTest_at (N : ℕ) (τ ε : PositiveTime) (g : QPartition N → ℝ)
    (lam : QPartition N) (x : TodaState N) (hx : x ∈ rowCell N τ ε lam) :
    meshTest N τ ε g x = g lam := by
  rw [meshTest, tsum_eq_single lam (fun mu hmu =>
    Set.indicator_of_notMem (fun hm => hmu (rowCell_unique hm hx)) _), Set.indicator_of_mem hx]

private theorem meshTest_measurable (N : ℕ) (τ ε : PositiveTime) (g : QPartition N → ℝ) :
    Measurable (meshTest N τ ε g) :=
  Measurable.tsum fun lam => measurable_const.indicator (rowCell_measurable N τ ε lam)

private theorem meshDensity_measurable (N : ℕ) (τ ε : PositiveTime) :
    Measurable (meshDensity N τ ε) :=
  Measurable.tsum fun lam => measurable_const.indicator (rowCell_measurable N τ ε lam)

private theorem meshDensity_finite (N : ℕ) (τ ε : PositiveTime) (x : TodaState N) :
    meshDensity N τ ε x < ∞ := by
  by_cases h : ∃ lam, x ∈ rowCell N τ ε lam
  · obtain ⟨lam, hx⟩ := h
    rw [meshDensity_at N τ ε lam x hx]
    exact ENNReal.ofReal_lt_top
  · have hz : meshDensity N τ ε x = 0 := (tsum_congr fun lam =>
        Set.indicator_of_notMem (fun hx => h ⟨lam, hx⟩) _).trans tsum_zero
    rw [hz]
    exact ENNReal.zero_lt_top

private theorem meshTest_bound (N : ℕ) (τ ε : PositiveTime) (g : QPartition N → ℝ)
    (R : ℝ) (hR : 0 ≤ R) (h : ∀ lam, ‖g lam‖ ≤ R) (x : TodaState N) :
    ‖meshTest N τ ε g x‖ ≤ R := by
  by_cases hx : ∃ lam, x ∈ rowCell N τ ε lam
  · obtain ⟨lam, hm⟩ := hx
    rw [meshTest_at N τ ε g lam x hm]
    exact h lam
  · have hz : meshTest N τ ε g x = 0 := (tsum_congr fun lam =>
        Set.indicator_of_notMem (fun hm => hx ⟨lam, hm⟩) _).trans tsum_zero
    rwa [hz, norm_zero]

private theorem meshMeasure_as_sum (N : ℕ) (τ ε : PositiveTime) :
    meshMeasure N τ ε =
      Measure.sum fun lam : QPartition N =>
        ENNReal.ofReal (latticeMass N τ ε lam / ε.1^(N + 1)) • volume.restrict (rowCell N τ ε lam) := by
  let F (lam : QPartition N) := (rowCell N τ ε lam).indicator
    (fun _ => ENNReal.ofReal (latticeMass N τ ε lam / ε.1^(N + 1)))
  have hF (lam : QPartition N) : Measurable (F lam) :=
    measurable_const.indicator (rowCell_measurable N τ ε lam)
  have hsum : meshDensity N τ ε = ∑' lam, F lam :=
    funext fun x => (Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)).symm
  rw [meshMeasure, hsum, withDensity_tsum hF]
  congr with lam
  rw [show F lam = _ from rfl, withDensity_indicator (rowCell_measurable N τ ε lam), withDensity_const]

private theorem meshMeasure_prob (N : ℕ) (τ ε : PositiveTime) :
    IsProbabilityMeasure (meshMeasure N τ ε) := by
  let _ := latticeLaw_prob N τ ε
  refine ⟨?_⟩
  rw [meshMeasure_as_sum, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, rowCell_volume,
    ← ENNReal.ofReal_mul (div_nonneg (latticeMass_nonneg N τ ε _) (pow_nonneg ε.2.le _)),
    div_mul_cancel₀ _ (pow_ne_zero _ ε.2.ne')]
  exact (qWhittakerLaw_apply_univ N (qWhittakerQ ε) (qWhittakerGamma τ ε)).symm.trans (latticeLaw_prob N τ ε).measure_univ

/-- For the local-mass argument of Borodin–Corwin `theorem26`, this direct
top-row completion transfers the lattice test exactly by keeping its value
constant on each cell. -/
private theorem integral_meshTest (N : ℕ) (τ ε : PositiveTime) (g : QPartition N → ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hg : ∀ lam, ‖g lam‖ ≤ R) :
    Integrable g (latticeLaw N τ ε) ∧
      Integrable (meshTest N τ ε g) (meshMeasure N τ ε) ∧
      (∫ x, meshTest N τ ε g x ∂meshMeasure N τ ε) =
        ∫ lam, g lam ∂latticeLaw N τ ε := by
  let _ := latticeLaw_prob N τ ε
  let _ := meshMeasure_prob N τ ε
  have hg₁ : Integrable g (latticeLaw N τ ε) :=
    Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable R (ae_of_all _ hg)
  have hg₂ : Integrable (meshTest N τ ε g) (meshMeasure N τ ε) :=
    Integrable.of_bound (meshTest_measurable N τ ε g).aestronglyMeasurable R
      (ae_of_all _ (meshTest_bound N τ ε g R hR hg))
  refine ⟨hg₁, hg₂, ?_⟩
  rw [meshMeasure_as_sum] at hg₂ ⊢
  rw [integral_sum_measure hg₂, integral_countable hg₁]
  apply tsum_congr
  intro lam
  rw [integral_smul_measure,
    setIntegral_congr_fun (rowCell_measurable N τ ε lam)
      (fun x hx => meshTest_at N τ ε g lam x hx), setIntegral_const,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, rowCell_volume,
    latticeLaw_singleton, ENNReal.toReal_ofReal (pow_nonneg ε.2.le _),
    ENNReal.toReal_ofReal (latticeMass_nonneg N τ ε lam),
    ENNReal.toReal_ofReal (div_nonneg (latticeMass_nonneg N τ ε lam) (pow_nonneg ε.2.le _))]
  simp only [smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ε.2.ne')]

private theorem meshDensity_integral (N : ℕ) (τ ε : PositiveTime) :
    Integrable (fun x => (meshDensity N τ ε x).toReal) ∧
      (∫ x, (meshDensity N τ ε x).toReal) = 1 := by
  let _ := meshMeasure_prob N τ ε
  have hm : AEMeasurable (meshDensity N τ ε) volume := (meshDensity_measurable N τ ε).aemeasurable
  have hfin := ae_of_all (volume : Measure (TodaState N)) (meshDensity_finite N τ ε)
  have hi : Integrable (fun _ => (1 : ℝ)) (meshMeasure N τ ε) := integrable_const _
  refine ⟨?_, ?_⟩
  · simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_smul₀' hm hfin).1 hi
  · have he := integral_withDensity_eq_integral_toReal_smul₀ hm hfin (fun _ => (1 : ℝ))
    simpa only [show volume.withDensity (meshDensity N τ ε) = meshMeasure N τ ε from rfl,
      integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] using he.symm

private theorem tendsto_meshDensity (N : ℕ) (τ : PositiveTime) (x : TodaState N) :
    Tendsto (fun ε => (meshDensity N τ ε x).toReal) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (whittakerEntranceDensity N τ (integrable_whittakerEntranceIntegrand N τ) x)) := by
  obtain ⟨lam, hcell, hlim⟩ := exists_qWhittaker_lattice_cell N τ x
  apply (tendsto_scaled_qWhittakerMass N τ lam x hlim).congr'
  filter_upwards [hcell] with ε hε
  have hx := (rowCell_mem_iff N τ ε (lam ε) x).2 hε
  rw [meshDensity_at N τ ε (lam ε) x hx,
    ENNReal.toReal_ofReal (div_nonneg (latticeMass_nonneg N τ ε _) (pow_nonneg ε.2.le _))]
  rfl

private theorem tendsto_meshTest (N : ℕ) (τ : PositiveTime) (x : TodaState N)
    (f : BoundedContinuousFunction (TodaState N) ℝ) :
    Tendsto (fun ε => meshTest N τ ε (fun lam => f (qWhittakerRescale N τ ε lam)) x)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (f x)) := by
  obtain ⟨lam, hcell, hlim⟩ := exists_qWhittaker_lattice_cell N τ x
  apply ((f.continuous.tendsto x).comp hlim).congr'
  filter_upwards [hcell] with ε he
  exact (meshTest_at N τ ε (fun k => f (qWhittakerRescale N τ ε k)) (lam ε) x ((rowCell_mem_iff N τ ε (lam ε) x).2 he)).symm

/-- This direct top-row completion of Borodin–Corwin `theorem26` turns local
mass convergence into weak convergence: normalized cell densities converge
pointwise, Scheffé's lemma gives L1 convergence, and bounded continuous tests
then converge. The limiting normalization is supplied by the zero-drift OCY
spectral law, through the probability hypothesis `hμ`. -/
private theorem tendsto_lattice_tests (N : ℕ) (τ : PositiveTime)
    (h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x))
    (hρ : Integrable (whittakerEntranceDensity N τ h))
    (hρ₀ : ∀ x, 0 ≤ whittakerEntranceDensity N τ h x)
    (hμ : IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (whittakerEntranceDensity N τ h x))))
    (f : BoundedContinuousFunction (TodaState N) ℝ) :
    (∀ ε, Integrable (fun lam => f (qWhittakerRescale N τ ε lam)) (latticeLaw N τ ε)) ∧
      Integrable f (volume.withDensity (fun x => ENNReal.ofReal (whittakerEntranceDensity N τ h x))) ∧
      Tendsto (fun ε => ∫ lam, f (qWhittakerRescale N τ ε lam) ∂latticeLaw N τ ε)
        (comap Subtype.val (𝓝[>] (0 : ℝ)))
        (𝓝 (∫ x, f x ∂(volume.withDensity
          (fun x => ENNReal.ofReal (whittakerEntranceDensity N τ h x))))) := by
  let L := comap (Subtype.val : PositiveTime → ℝ) (𝓝[>] (0 : ℝ))
  let ρ := whittakerEntranceDensity N τ h
  let μ : Measure (TodaState N) := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  let _ : IsProbabilityMeasure μ := hμ
  let d (ε : PositiveTime) (x : TodaState N) := (meshDensity N τ ε x).toReal
  let g (ε : PositiveTime) := meshTest N τ ε (fun lam => f (qWhittakerRescale N τ ε lam))
  have htest (ε : PositiveTime) := integral_meshTest N τ ε
    (fun lam => f (qWhittakerRescale N τ ε lam)) ‖f‖ (norm_nonneg _) (fun _ => f.norm_coe_le_norm _)
  have hf : Integrable f μ := Integrable.of_bound f.continuous.measurable.aestronglyMeasurable
    ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  refine ⟨fun ε => (htest ε).1, hf, ?_⟩
  have hρfin : ∀ᵐ x ∂(volume : Measure (TodaState N)), ENNReal.ofReal (ρ x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have htransfer (F : TodaState N → ℝ) :
      (∫ x, F x ∂μ) = ∫ x, ρ x * F x := by
    have he := integral_withDensity_eq_integral_toReal_smul₀
      hρ.aemeasurable.ennreal_ofReal hρfin F
    simpa only [μ, smul_eq_mul, ENNReal.toReal_ofReal (hρ₀ _)] using he
  have hρmass : (∫ x, ρ x) = 1 := by
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using
      (htransfer (fun _ => (1 : ℝ))).symm
  -- The mass of each mesh density and the limiting density is one.
  have hL1 : Tendsto (fun ε => ∫ x, |d ε x - ρ x|) L (𝓝 0) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro u hu
    have hm : Tendsto (fun n => ∫ x, d (u n) x) atTop (𝓝 (∫ x, ρ x)) := by
      simp only [hρmass, d, (meshDensity_integral N τ _).2]
      exact tendsto_const_nhds
    exact (PathLaws.tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
      volume (fun n => d (u n)) ρ (fun n => (meshDensity_integral N τ (u n)).1) hρ
      (fun _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) (ae_of_all _ hρ₀)
      (ae_of_all _ fun x => (tendsto_meshDensity N τ x).comp hu) hm).2
  have hg₀ (ε : PositiveTime) (x : TodaState N) : ‖g ε x‖ ≤ ‖f‖ :=
    meshTest_bound N τ ε (fun lam => f (qWhittakerRescale N τ ε lam)) ‖f‖ (norm_nonneg _)
      (fun _ => f.norm_coe_le_norm _) x
  have hg_meas (ε : PositiveTime) : Measurable (g ε) := meshTest_measurable N τ ε _
  have hdom (ε : PositiveTime) (x : TodaState N) : ‖ρ x * g ε x‖ ≤ ‖f‖ * ρ x := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ₀ x), mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left (hg₀ ε x) (hρ₀ x)
  have hDCT := tendsto_integral_filter_of_dominated_convergence (fun x => ‖f‖ * ρ x)
    (Eventually.of_forall fun ε => (hρ.aemeasurable.mul (hg_meas ε).aemeasurable).aestronglyMeasurable)
    (Eventually.of_forall fun ε => ae_of_all _ (hdom ε)) (hρ.const_mul _)
    (ae_of_all _ fun x => (tendsto_meshTest N τ x f).const_mul (ρ x))
  -- The bounded cell tests multiply the absolute difference of the densities.
  have hdiff (ε : PositiveTime) :
      ‖(∫ x, g ε x ∂meshMeasure N τ ε) - (∫ x, ρ x * g ε x)‖ ≤
        ‖f‖ * (∫ x, |d ε x - ρ x|) := by
    have hd_meas : AEMeasurable (meshDensity N τ ε) volume :=
      (meshDensity_measurable N τ ε).aemeasurable
    have hd_fin := ae_of_all (volume : Measure (TodaState N)) (meshDensity_finite N τ ε)
    have hdi : Integrable (fun x => d ε x * g ε x) :=
      (integrable_withDensity_iff_integrable_smul₀' hd_meas hd_fin).1 (htest ε).2.1
    have hri : Integrable (fun x => ρ x * g ε x) :=
      (hρ.const_mul ‖f‖).mono'
        (hρ.aemeasurable.mul (hg_meas ε).aemeasurable).aestronglyMeasurable
        (ae_of_all _ (hdom ε))
    rw [meshMeasure, integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_fin]
    change ‖(∫ x, d ε x * g ε x) - (∫ x, ρ x * g ε x)‖ ≤ _
    rw [← integral_sub hdi hri, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((meshDensity_integral N τ ε).1.sub hρ).abs.const_mul ‖f‖)
      (ae_of_all _ fun x => ?_)
    change ‖d ε x * g ε x - ρ x * g ε x‖ ≤ ‖f‖ * |d ε x - ρ x|
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left (hg₀ ε x) (abs_nonneg _)
  have h0 : Tendsto (fun ε => (∫ x, g ε x ∂meshMeasure N τ ε) - (∫ x, ρ x * g ε x)) L (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    exact squeeze_zero (fun _ => norm_nonneg _) hdiff (by simpa using hL1.const_mul ‖f‖)
  have hsum := h0.add hDCT
  simp only [zero_add] at hsum
  rw [htransfer f]
  refine hsum.congr fun ε => ?_
  change (∫ x, g ε x ∂meshMeasure N τ ε) - (∫ x, ρ x * g ε x) + (∫ x, ρ x * g ε x) = _
  rw [sub_add_cancel]
  exact (htest ε).2.2

/-- The top-row limit of Borodin–Corwin `theorem26`. Its remaining
parallel input is `ocy_zero_drift_spectral_law` from
`KM-PROVE-GT-OCY-SPECTRAL-LAW`. -/
theorem q_whittaker_limit_of_deps (N : ℕ) (τ : PositiveTime)
    (h_ocy_zero_drift_spectral_law : ∀ (N : ℕ) (τ : PositiveTime) (T : OCYTransform N),
        ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
          let ρ := whittakerEntranceDensity N τ h
          let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
          let readout := fun B : InputPaths N =>
            fun j => T.1 (fun i => -B i) j τ
          let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
          Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ IsProbabilityMeasure μ ∧
          AEMeasurable readout P ∧ P.map readout = μ ∧
          (∀ᵐ B ∂P, ocyPartition N τ B = Real.exp (-readout B (Fin.last N)))) :
    ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
      let ρ := whittakerEntranceDensity N τ h
      let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
      Integrable ρ ∧ IsProbabilityMeasure μ ∧
      ∀ f : BoundedContinuousFunction (TodaState N) ℝ,
        (∀ ε : PositiveTime, Integrable (fun lam => f (qWhittakerRescale N τ ε lam))
          (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))) ∧
        Integrable f μ ∧
        Tendsto (fun ε : PositiveTime => ∫ lam, f (qWhittakerRescale N τ ε lam)
          ∂(qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨T, hT, _⟩ := existsUnique_ocy_transform_provider N
  obtain ⟨h, hρ, hρ₀, hμ, _, _, _⟩ := h_ocy_zero_drift_spectral_law N τ ⟨T, hT⟩
  exact ⟨h, hρ, hμ, fun f => tendsto_lattice_tests N τ h hρ hρ₀ hμ f⟩

/-- The reflected q-Laplace limit of BCF `Neilpolyproof`, Step 1.
Its parallel input is `ocy_zero_drift_spectral_law` from
`KM-PROVE-GT-OCY-SPECTRAL-LAW`. -/
theorem tendsto_q_whittaker_laplace_of_deps (N : ℕ) (τ u : PositiveTime)
    (h_ocy_zero_drift_spectral_law : ∀ (N : ℕ) (τ : PositiveTime) (T : OCYTransform N),
        ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
          let ρ := whittakerEntranceDensity N τ h
          let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
          let readout := fun B : InputPaths N =>
            fun j => T.1 (fun i => -B i) j τ
          let P := brownianInputLaw N PathLaws.DL.standardWienerPathLaw
          Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ IsProbabilityMeasure μ ∧
          AEMeasurable readout P ∧ P.map readout = μ ∧
          (∀ᵐ B ∂P, ocyPartition N τ B = Real.exp (-readout B (Fin.last N)))) :
    ∃ h : ∀ x, Integrable (whittakerEntranceIntegrand N τ x),
      let ρ := whittakerEntranceDensity N τ h
      let μ := (volume : Measure (TodaState N)).withDensity (fun x => ENNReal.ofReal (ρ x))
      let f := fun x : TodaState N => Real.exp (-u.1 * Real.exp (-x (Fin.last N)))
      let ζ := fun ε : PositiveTime =>
        (⟨qWhittakerZeta N τ ε u, neg_lt_zero.mpr
          (mul_pos (mul_pos (pow_pos ε.2 _) (Real.exp_pos _)) u.2)⟩ : Iio (0 : ℝ))
      (∀ ε, Integrable (qLaplaceTest N (qWhittakerQ ε) (ζ ε))
        (qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε))) ∧
      Integrable f μ ∧
      Tendsto (fun ε : PositiveTime => ∫ lam, qLaplaceTest N (qWhittakerQ ε) (ζ ε) lam
        ∂(qWhittakerLaw N (qWhittakerQ ε) (qWhittakerGamma τ ε)))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ x, f x ∂μ)) := by
  exact tendsto_q_whittaker_laplace_of_weak_limit N τ u
    (fun n t => q_whittaker_limit_of_deps n t h_ocy_zero_drift_spectral_law)

end

end KPZErgodicity.GridTail
