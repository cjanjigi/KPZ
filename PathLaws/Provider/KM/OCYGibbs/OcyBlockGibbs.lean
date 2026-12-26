module
public import PathLaws.Provider.KM.OCYGibbs.OcyBlockGibbsRetraction
public import PathLaws.Polymer.OCY.OcyCompactBlockTiltLimit
public import PathLaws.Convergence.PositiveTimeWindowExhaustion
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
/-! Positive-time exterior readout for finite OCY blocks. -/
@[expose] public section
open Set
namespace PathLaws.Polymer.OCY
open Filter
open scoped NNReal
/-- Restrict an ensemble to its full block exterior. -/
def fullBlockReadout {n : ℕ} (I : Finset (Fin n)) (a b : ℝ)
    (p : Fin n → C(PositiveTime, ℝ)) : FullBlockReadout I a b :=
  ((fun i => ⟨fun t => p i t.1, by fun_prop⟩, fun i => ⟨fun t => p i t.1, by fun_prop⟩),
    fun i => p i)
local instance : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
local instance (a : ℝ) : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
  (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
local instance (b : ℝ) : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
  (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
local instance {n : ℕ} (I : Finset (Fin n)) (a b : ℝ) : BorelSpace (FullBlockReadout I a b) := by
  have : BorelSpace ({i // i ∈ I} → C({t : PositiveTime // t.1 ≤ a}, ℝ)) := Pi.borelSpace
  have : BorelSpace ({i // i ∈ I} → C({t : PositiveTime // b ≤ t.1}, ℝ)) := Pi.borelSpace
  have : BorelSpace ({i // i ∉ I} → C(PositiveTime, ℝ)) := Pi.borelSpace
  unfold FullBlockReadout
  exact Prod.borelSpace
private noncomputable def clampBlockReadout {N : ℕ} (I : Finset (Fin (N + 1))) {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (o : CompactBlockExterior I δ H a b) : FullBlockReadout I a b :=
  ((fun i => ⟨fun t => o.1 i (projIcc δ a hδa t.1.1), by fun_prop⟩,
    fun i => ⟨fun t => o.2.1 i (projIcc (b : ℝ) (H : ℝ) (show (b : ℝ) ≤ H from hbH) t.1.1), by fun_prop⟩),
    fun i => ⟨fun t => o.2.2 i (projIcc δ H (hδa.trans (hab.trans hbH)) t.1), by fun_prop⟩)
private theorem continuous_clampBlockReadout {N : ℕ} (I : Finset (Fin (N + 1))) {H a b : ℝ≥0} {δ : ℝ}
    (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (clampBlockReadout I hδa hab hbH) := by
  -- Clamp each path by continuous projection onto its compact window.
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : CompactBlockExterior I δ H a b × {t : PositiveTime // t.1 ≤ a} =>
        q.1.1 i (projIcc δ a hδa q.2.1.1))
      fun_prop
    · apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : CompactBlockExterior I δ H a b × {t : PositiveTime // b ≤ t.1} =>
        q.1.2.1 i (projIcc (b : ℝ) (H : ℝ) (show (b : ℝ) ≤ H from hbH) q.2.1.1))
      fun_prop
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : CompactBlockExterior I δ H a b × PositiveTime =>
      q.1.2.2 i (projIcc δ H (hδa.trans (hab.trans hbH)) q.2.1))
    fun_prop
private theorem clampBlockReadout_tendsto {N : ℕ} (I : Finset (Fin (N + 1))) {a b : ℝ≥0}
    (D : ℕ → ℝ) (K : ℕ → ℝ≥0) (hDpos : ∀ n, 0 < D n) (hDa : ∀ n, D n ≤ (a : ℝ))
    (hab : a ≤ b) (hbK : ∀ n, b ≤ K n) (hD : Tendsto D atTop (nhds 0))
    (hK : Tendsto (fun n => (K n : ℝ)) atTop atTop) (p : EnsemblePaths N) :
    Tendsto (fun n => clampBlockReadout I (hDa n) hab (hbK n)
      (compactBlockExterior I (hDa n) hab (hbK n)
        (ocyCompactPath N (K n) (D n) (hDpos n) p))) atTop
      (nhds (fullBlockReadout I a b p)) := by
  -- On every positive compact window, clamping eventually fixes all times.
  rw [nhds_prod_eq, tendsto_prod_iff']
  constructor
  · rw [nhds_prod_eq, tendsto_prod_iff']
    constructor
    · apply tendsto_pi_nhds.mpr
      intro i
      apply PathLaws.tendsto_continuousMap_of_eqOn_positive_windows
        (fun t : {t : PositiveTime // t.1 ≤ a} => t.1.1)
        (continuous_subtype_val.comp continuous_subtype_val) (fun t => t.1.2) D
        (fun n => (K n : ℝ)) hD hK
      intro n t ht
      change p i ⟨projIcc (D n) a (hDa n) t.1.1, _⟩ = p i t.1
      apply congrArg (p i)
      exact Subtype.ext (congrArg (fun x : Icc (D n) a => (x : ℝ))
        (projIcc_of_mem (hDa n) ⟨ht.1, t.2⟩))
    · apply tendsto_pi_nhds.mpr
      intro i
      apply PathLaws.tendsto_continuousMap_of_eqOn_positive_windows
        (fun t : {t : PositiveTime // b ≤ t.1} => t.1.1)
        (continuous_subtype_val.comp continuous_subtype_val) (fun t => t.1.2) D
        (fun n => (K n : ℝ)) hD hK
      intro n t ht
      change p i ⟨projIcc (b : ℝ) (K n : ℝ) (show (b : ℝ) ≤ K n from hbK n) t.1.1, _⟩ = p i t.1
      apply congrArg (p i)
      exact Subtype.ext (congrArg (fun x : Icc (b : ℝ) (K n : ℝ) => (x : ℝ))
        (projIcc_of_mem (show (b : ℝ) ≤ K n from hbK n) ⟨t.2, ht.2⟩))
  · apply tendsto_pi_nhds.mpr
    intro i
    apply PathLaws.tendsto_continuousMap_of_eqOn_positive_windows
      (fun t : PositiveTime => t.1) continuous_subtype_val (fun t => t.2) D
      (fun n => (K n : ℝ)) hD hK
    intro n t ht
    change p i ⟨projIcc (D n) (K n : ℝ) ((hDa n).trans (hab.trans (hbK n))) t.1, _⟩ = p i t
    apply congrArg (p i)
    exact Subtype.ext (congrArg (fun x : Icc (D n) (K n : ℝ) => (x : ℝ))
      (projIcc_of_mem ((hDa n).trans (hab.trans (hbK n))) ht))
open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

-- All compact windows retain the same selected paths on the resampling interval.
private theorem compactBlockInterior_ocy_eq {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b H₁ H₂ : ℝ≥0} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h₁ : δ₁ ≤ (a : ℝ)) (h₂ : δ₂ ≤ (a : ℝ)) (hb₁ : b ≤ H₁) (hb₂ : b ≤ H₂)
    (p : EnsemblePaths N) :
    compactBlockInterior I h₁ hb₁ (ocyCompactPath N H₁ δ₁ hδ₁ p) =
      compactBlockInterior I h₂ hb₂ (ocyCompactPath N H₂ δ₂ hδ₂ p) := by
  rfl

-- Endpoints and incident energies depend only on the common interval.
private theorem compactBlockBridgeTest_ocy_eq {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b H₁ H₂ : ℝ≥0} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h₁ : δ₁ ≤ (a : ℝ)) (h₂ : δ₂ ≤ (a : ℝ)) (hab : a < b)
    (hb₁ : b ≤ H₁) (hb₂ : b ≤ H₂) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) (p : EnsemblePaths N) :
    compactBlockBridgeTest I h₁ hab hb₁ W f (ocyCompactPath N H₁ δ₁ hδ₁ p) =
      compactBlockBridgeTest I h₂ hab hb₂ W f (ocyCompactPath N H₂ δ₂ hδ₂ p) := by
  rfl

private theorem tendsto_weighted_bounded_exterior {Ω D : Type*} [MeasurableSpace Ω]
    [TopologicalSpace D]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : D →ᵇ ℝ)
    (O : ℕ → Ω → D) (Olim : Ω → D)
    (hlim : ∀ w, Tendsto (fun n => O n w) atTop (nhds (Olim w)))
    (u : Ω → ℝ) (M : ℝ) (hM : ∀ w, ‖u w‖ ≤ M)
    (happrox : ∀ n, Integrable (fun w => g (O n w) * u w) μ)
    (hlim_int : Integrable (fun w => g (Olim w) * u w) μ) :
    (∀ n, Integrable (fun w => g (O n w) * u w) μ) ∧
    Integrable (fun w => g (Olim w) * u w) μ ∧
    Tendsto (fun n => ∫ w, g (O n w) * u w ∂μ) atTop
      (nhds (∫ w, g (Olim w) * u w ∂μ)) := by
  refine ⟨happrox, hlim_int, ?_⟩
  -- The uniform product bound permits dominated convergence to the integrable limit.
  rw [integral_congr_ae hlim_int.aestronglyMeasurable.ae_eq_mk]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * M)
  · intro n
    exact (happrox n).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm _) (hM w) (norm_nonneg _) (norm_nonneg _)
  · filter_upwards [hlim_int.aestronglyMeasurable.ae_eq_mk] with w hw
    rw [← hw]
    exact (g.continuous.continuousAt.tendsto.comp (hlim w)).mul tendsto_const_nhds

private theorem weighted_exterior_identity_of_exhaustion {Ω D : Type*} [MeasurableSpace Ω]
    [TopologicalSpace D]
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : D →ᵇ ℝ)
    (O : ℕ → Ω → D) (Olim : Ω → D)
    (hlim : ∀ w, Tendsto (fun n => O n w) atTop (nhds (Olim w)))
    (u v : Ω → ℝ) (M : ℝ)
    (hMu : ∀ w, ‖u w‖ ≤ M) (hMv : ∀ w, ‖v w‖ ≤ M)
    (huint : Integrable (fun w => g (Olim w) * u w) μ)
    (hvint : Integrable (fun w => g (Olim w) * v w) μ)
    (heq : ∀ n, Integrable (fun w => g (O n w) * u w) μ ∧
      Integrable (fun w => g (O n w) * v w) μ ∧
      (∫ w, g (O n w) * u w ∂μ) = ∫ w, g (O n w) * v w ∂μ) :
    (∀ n, Integrable (fun w => g (O n w) * u w) μ ∧
      Integrable (fun w => g (O n w) * v w) μ) ∧
    Integrable (fun w => g (Olim w) * u w) μ ∧
    Integrable (fun w => g (Olim w) * v w) μ ∧
    (∫ w, g (Olim w) * u w ∂μ) = ∫ w, g (Olim w) * v w ∂μ := by
  -- Both equal sequences of integrals converge, so their limits agree.
  have hl := tendsto_weighted_bounded_exterior μ g O Olim hlim u M hMu (fun n => (heq n).1) huint
  have hr := tendsto_weighted_bounded_exterior μ g O Olim hlim v M hMv (fun n => (heq n).2.1) hvint
  have he n := (heq n).2.2
  refine ⟨fun n => ⟨hl.1 n, hr.1 n⟩, hl.2.1, hr.2.1, ?_⟩
  exact tendsto_nhds_unique hl.2.2 (by simpa only [he] using hr.2.2)

-- The full readout is measurable by coordinate and time evaluation.
private theorem measurable_fullBlockReadout {N : ℕ} (I : Finset (Fin (N + 1)))
    (a b : ℝ) : Measurable (fullBlockReadout (n := N + 1) I a b) := by
  -- Evaluate each restricted path through its inclusion in positive time.
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  apply Measurable.prodMk
  · apply Measurable.prodMk
    · apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (ContinuousMap.measurable_eval t.1).comp (measurable_pi_apply i.1)
    · apply Measurable.of_eval
      intro i
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (ContinuousMap.measurable_eval t.1).comp (measurable_pi_apply i.1)
  · apply Measurable.of_eval
    intro i
    exact measurable_pi_apply i.1

-- Restrict a full exterior test to each compact observation and pass to the limit.
private theorem full_block_weighted_exhaustion {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (hab : a < b) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (D : ℕ → ℝ) (K : ℕ → ℝ≥0) (hDpos : ∀ n, 0 < D n)
    (hDa : ∀ n, D n ≤ (a : ℝ)) (hbK : ∀ n, b ≤ K n)
    (hD : Tendsto D atTop (nhds 0))
    (hK : Tendsto (fun n => (K n : ℝ)) atTop atTop)
    (g : FullBlockReadout I a b →ᵇ ℝ)
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) :
    let P := fun n w => ocyCompactPath N (K n) (D n) (hDpos n) (T.1 w)
    let O : InputPaths N → FullBlockReadout I (a : ℝ) (b : ℝ) := fun w => fullBlockReadout I a b (T.1 w)
    let V := fun w => compactBlockInterior I (hDa 0) (hbK 0) (P 0 w)
    let B := fun w => compactBlockBridgeTest I (hDa 0) hab (hbK 0) W f (P 0 w)
    Integrable (fun w => g (O w) * f (V w)) (brownianInputLaw N W) ∧
    Integrable (fun w => g (O w) * B w) (brownianInputLaw N W) ∧
    (∫ w, g (O w) * f (V w) ∂brownianInputLaw N W) =
      ∫ w, g (O w) * B w ∂brownianInputLaw N W := by
  -- Apply compact weighted tests and pass both sides to the full exterior.
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ (a : ℝ)} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // (b : ℝ) ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let P := fun n w => ocyCompactPath N (K n) (D n) (hDpos n) (T.1 w)
  let O : InputPaths N → FullBlockReadout I (a : ℝ) (b : ℝ) := fun w => fullBlockReadout I a b (T.1 w)
  let Oₙ : ℕ → InputPaths N → FullBlockReadout I (a : ℝ) (b : ℝ) := fun n w => clampBlockReadout I (hDa n) hab.le (hbK n)
    (compactBlockExterior I (hDa n) hab.le (hbK n) (P n w))
  let V := fun w => compactBlockInterior I (hDa 0) (hbK 0) (P 0 w)
  let B := fun w => compactBlockBridgeTest I (hDa 0) hab (hbK 0) W f (P 0 w)
  have hP (n : ℕ) : Measurable (P n) :=
    (measurable_ocyCompactPath N (K n) (D n) (hDpos n)).comp
      (measurable_ocy_transform_provider N T)
  have hO (n : ℕ) : Measurable (fun w => g (Oₙ n w)) :=
    (g.continuous.comp ((continuous_clampBlockReadout I (hDa n) hab.le (hbK n)).comp
      (continuous_compactBlockExterior I (hDa n) hab.le (hbK n)))).measurable.comp (hP n)
  have hlim (w) : Tendsto (fun n => Oₙ n w) atTop (nhds (O w)) :=
    clampBlockReadout_tendsto I D K hDpos hDa hab.le hbK hD hK (T.1 w)
  have hV : Measurable V := (continuous_compactBlockInterior I (hDa 0) (hbK 0)).measurable.comp (hP 0)
  have hB : Measurable B := (compactBlockBridgeTest I (hDa 0) hab (hbK 0) W f).continuous.measurable.comp (hP 0)
  have hbound (w) : ‖B w‖ ≤ ‖f‖ :=
    norm_compactBlock_bridge_expectation_le I (hDa 0) hab (hbK 0) W f (P 0 w)
  have heq (n : ℕ) : (∫ w, g (Oₙ n w) * f (V w) ∂brownianInputLaw N W) =
      ∫ w, g (Oₙ n w) * B w ∂brownianInputLaw N W := by
    -- Pull back the compact test and identify the common resampling window.
    let E := g.compContinuous ⟨_, continuous_clampBlockReadout I (hDa n) hab.le (hbK n)⟩
    have hc := (ocy_compact_block_bridge_tilt_test I (hDpos n) (hDa n) hab (hbK n) T W hW E f).2.2.2
    rw [integral_map (hP n).aemeasurable, integral_map (hP n).aemeasurable] at hc
    · convert hc using 1 <;> apply integral_congr_ae <;> filter_upwards [] with w
      · exact congrArg (g (Oₙ n w) * ·) (congrArg f
          (compactBlockInterior_ocy_eq I (hDpos 0) (hDpos n) (hDa 0) (hDa n) (hbK 0) (hbK n) (T.1 w)))
      · exact congrArg (g (Oₙ n w) * ·)
          (compactBlockBridgeTest_ocy_eq I (hDpos 0) (hDpos n) (hDa 0) (hDa n) hab (hbK 0) (hbK n) W f (T.1 w))
    · exact ((E.continuous.comp (continuous_compactBlockExterior I (hDa n) hab.le (hbK n))).mul
        (compactBlockBridgeTest I (hDa n) hab (hbK n) W f).continuous).aestronglyMeasurable
    · exact ((E.continuous.comp (continuous_compactBlockExterior I (hDa n) hab.le (hbK n))).mul
        (f.continuous.comp (continuous_compactBlockInterior I (hDa n) (hbK n)))).aestronglyMeasurable
  -- Bounded tests and the bridge expectation bound give both limiting integrability facts.
  have hOlim : Measurable O := (measurable_fullBlockReadout I a b).comp
    (measurable_ocy_transform_provider N T)
  have hgi : Integrable (fun w => g (O w) * f (V w)) (brownianInputLaw N W) :=
    (integrable_const (‖g‖ * ‖f‖)).mono'
      ((g.continuous.measurable.comp hOlim).mul (f.continuous.measurable.comp hV)).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  have hbi : Integrable (fun w => g (O w) * B w) (brownianInputLaw N W) :=
    (integrable_const (‖g‖ * ‖f‖)).mono'
      ((g.continuous.measurable.comp hOlim).mul hB).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (hbound w) (norm_nonneg _) (norm_nonneg _))
  have hint (n : ℕ) (u : _) (hu : Measurable u) (hb : ∀ w, ‖u w‖ ≤ ‖f‖) :
      Integrable (fun w => g (Oₙ n w) * u w) (brownianInputLaw N W) :=
    (integrable_const (‖g‖ * ‖f‖)).mono' ((hO n).mul hu).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (hb w) (norm_nonneg _) (norm_nonneg _))
  exact (weighted_exterior_identity_of_exhaustion (brownianInputLaw N W) g Oₙ O hlim
    (fun w => f (V w)) B ‖f‖ (fun w => f.norm_coe_le_norm _) hbound hgi hbi
    (fun n => ⟨hint n _ (f.continuous.measurable.comp hV) (fun w => f.norm_coe_le_norm _),
      hint n B hB hbound, heq n⟩)).2

open scoped ENNReal

-- The full observation and any surrounding compact window give identical endpoints.
private theorem fullBlockEndpoints_compact {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b H : ℝ≥0} {δ : ℝ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H) (p : EnsemblePaths N) :
    fullBlockEndpoints I ha hab (fullBlockReadout I a b p) =
      compactBlockEndpoints I hδa hab.le hbH (ocyCompactPath N H δ hδ p) := by
  rfl

-- Complementary coordinates and hence incident energies agree on the fixed window.
private theorem fullBlockPotential_compact {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b H : ℝ≥0} {δ : ℝ} (ha : 0 < (a : ℝ))
    (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H) (p : EnsemblePaths N)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    fullBlockPotential I ha (fullBlockReadout I a b p) z =
      compactBlockPotential I hδa hbH (ocyCompactPath N H δ hδ p) z := by
  rfl

-- A bounded test against the normalized kernel is its bridge integral ratio.
private theorem full_block_kernel_test {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b : ℝ≥0} (ha : 0 < (a : ℝ)) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (B : Kernel (FullBlockReadout I a b) ({i // i ∈ I} → InteriorBlockWindow a b))
    [IsMarkovKernel B] (o : FullBlockReadout I a b)
    (hB : let ρ := fun z => Real.exp (-(∫ u, fullBlockPotential I ha o z u
        ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)))
      let F := Measure.pi fun i =>
        (brownianBridgeLaw (show (a : ℝ) < b from hab) (fullBlockEndpoints I ha hab o i).1
          (fullBlockEndpoints I ha hab o i).2 W : Measure (InteriorBlockWindow a b))
      Integrable ρ F ∧ 0 < ∫ z, ρ z ∂F ∧
        B o = (ENNReal.ofReal (∫ z, ρ z ∂F))⁻¹ •
          F.withDensity (fun z => ENNReal.ofReal (ρ z)))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) :
    let ρ := fun z => Real.exp (-(∫ u, fullBlockPotential I ha o z u
      ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)))
    let F := Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (fullBlockEndpoints I ha hab o i).1
        (fullBlockEndpoints I ha hab o i).2 W : Measure (InteriorBlockWindow a b))
    (∀ z, Integrable (fullBlockPotential I ha o z)
      (volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ))) ∧
    Integrable ρ F ∧ Integrable (fun z => ρ z * f z) F ∧ Integrable f (B o) ∧
    (∫ z, f z ∂B o) = (∫ z, ρ z * f z ∂F) / (∫ z, ρ z ∂F) := by
  let ρ := fun z => Real.exp (-(∫ u, fullBlockPotential I ha o z u
    ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)))
  let F := Measure.pi fun i =>
    (brownianBridgeLaw (show (a : ℝ) < b from hab) (fullBlockEndpoints I ha hab o i).1
      (fullBlockEndpoints I ha hab o i).2 W : Measure (InteriorBlockWindow a b))
  -- Combine fiber integrability with the uniform bound on the test function.
  obtain ⟨hpot, hweight⟩ := full_block_weight_data I ha hab
  have hm : Measurable ρ := hweight.of_uncurry_left
  have hp (z) : 0 ≤ ρ z := (Real.exp_pos _).le
  have hi : Integrable (fun z => ρ z * f z) F :=
    hB.1.mul_bdd (c := ‖f‖) f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => f.norm_coe_le_norm z)
  have hf : Integrable f ((ENNReal.ofReal (∫ z, ρ z ∂F))⁻¹ •
      F.withDensity (fun z => ENNReal.ofReal (ρ z))) := by
    rw [← hB.2.2]
    exact f.integrable _
  -- The normalized-density integration theorem supplies the ratio.
  have hratio := normalized_tilt_integral F ρ f hm hp hB.1 hi hB.2.1 hf
  rw [← hB.2.2] at hratio
  exact ⟨hpot o, hratio⟩

-- The kernel ratio is the compact bridge test for every actual exterior observation.
private theorem full_block_kernel_compact_test {N : ℕ} (I : Finset (Fin (N + 1)))
    {a b H : ℝ≥0} {δ : ℝ} (ha : 0 < (a : ℝ)) (hab : a < b)
    (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (B : Kernel (FullBlockReadout I a b) ({i // i ∈ I} → InteriorBlockWindow a b))
    [IsMarkovKernel B] (p : EnsemblePaths N)
    (hB : let o := fullBlockReadout I a b p
      let ρ := fun z => Real.exp (-(∫ u, fullBlockPotential I ha o z u
        ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)))
      let F := Measure.pi fun i =>
        (brownianBridgeLaw (show (a : ℝ) < b from hab) (fullBlockEndpoints I ha hab o i).1
          (fullBlockEndpoints I ha hab o i).2 W : Measure (InteriorBlockWindow a b))
      Integrable ρ F ∧ 0 < ∫ z, ρ z ∂F ∧
        B o = (ENNReal.ofReal (∫ z, ρ z ∂F))⁻¹ •
          F.withDensity (fun z => ENNReal.ofReal (ρ z)))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) :
    (∀ z, Integrable (compactBlockPotential I hδa hbH (ocyCompactPath N H δ hδ p) z)
      (volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ))) ∧
    Integrable (fun z => compactBlockWeight I hδa hab.le hbH (ocyCompactPath N H δ hδ p) z * f z)
      (blockBridgeKernel (show (a : ℝ) < b from hab) W
        (compactBlockEndpoints I hδa hab.le hbH (ocyCompactPath N H δ hδ p))) ∧
    Integrable f (B (fullBlockReadout I a b p)) ∧
    (∫ z, f z ∂B (fullBlockReadout I a b p)) =
      compactBlockBridgeTest I hδa hab hbH W f (ocyCompactPath N H δ hδ p) := by
  refine ⟨integrable_compactBlockPotential I hδa hbH _,
    compactBlockWeight_bridge_numerator_integrable I hδa hab hbH W f _, f.integrable _, ?_⟩
  -- Replace the normalized kernel by its literal bridge integral ratio.
  rw [(full_block_kernel_test I ha hab W B (fullBlockReadout I a b p) hB f).2.2.2.2]
  change _ = (∫ z, compactBlockWeight I hδa hab.le hbH (ocyCompactPath N H δ hδ p) z * f z
    ∂(blockBridgeKernel (show (a : ℝ) < b from hab) W
      (compactBlockEndpoints I hδa hab.le hbH (ocyCompactPath N H δ hδ p)))) /
    (∫ z, compactBlockWeight I hδa hab.le hbH (ocyCompactPath N H δ hδ p) z
      ∂(blockBridgeKernel (show (a : ℝ) < b from hab) W
        (compactBlockEndpoints I hδa hab.le hbH (ocyCompactPath N H δ hδ p))))
  -- The endpoint and potential identities match the compact ratio.
  rw [blockBridgeKernel_apply, fullBlockEndpoints_compact I ha hab hδ hδa hbH p]
  simp only [compactBlockWeight, ← fullBlockPotential_compact I ha hδ hδa hbH p]

/-- Restrict selected coordinates to the interval `[a,b]`. -/
def fullBlockSegment {N : ℕ} (I : Finset (Fin (N + 1))) {a b : ℝ≥0}
    (ha : 0 < (a : ℝ)) (p : EnsemblePaths N) : {i // i ∈ I} → InteriorBlockWindow a b :=
  fun i => ⟨fun t => p i ⟨t.1, ha.trans_le t.2.1⟩, by fun_prop⟩

/-- O'Connell Section 8 and `ocy_compact_block_bridge_tilt_test`: for any finite
selected block, the full exterior conditional law is the incident Toda tilt of
independent endpoint Brownian bridges, with its strictly positive normalizer. -/
theorem ocy_full_block_gibbs (N : ℕ) (I : Finset (Fin (N + 1)))
    (T : OCYTransform N) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (a b : ℝ≥0) (ha : 0 < (a : ℝ)) (hab : a < b) :
    let μ := brownianInputLaw N W
    let O := fun w => fullBlockReadout I a b (T.1 w)
    let V := fun w => fullBlockSegment I (b := b) ha (T.1 w)
    let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
    let ρ := fun o z => Real.exp (-(∫ u, fullBlockPotential I ha o z u ∂τ))
    let F := fun o => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (fullBlockEndpoints I ha hab o i).1
        (fullBlockEndpoints I ha hab o i).2 W : Measure (InteriorBlockWindow a b))
    (∀ o z, Integrable (fullBlockPotential I ha o z) τ) ∧
    ∃ B : Kernel (FullBlockReadout I a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel B ∧ (∀ o, Integrable (ρ o) (F o) ∧ 0 < ∫ z, ρ o z ∂F o ∧
        B o = (ENNReal.ofReal (∫ z, ρ o z ∂F o))⁻¹ •
          (F o).withDensity (fun z => ENNReal.ofReal (ρ o z))) ∧
      μ.map (fun w => (O w, V w)) = (μ.map O) ⊗ₘ B ∧
      condDistrib V O μ =ᵐ[μ.map O] B := by
  classical
  -- Exhaust positive time by compact windows containing the interval.
  let D : ℕ → ℝ := fun n => (a : ℝ) / ((n : ℝ) + 2)
  let K : ℕ → ℝ≥0 := fun n => b + (n : ℝ≥0) + 1
  have hDpos (n : ℕ) : 0 < D n := by dsimp [D]; positivity
  have hDa (n : ℕ) : D n ≤ (a : ℝ) := by
    change (a : ℝ) / ((n : ℝ) + 2) ≤ (a : ℝ)
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hbK (n : ℕ) : b ≤ K n := by
    dsimp [K]
    exact le_trans (show b ≤ b + (n : ℝ≥0) from le_self_add) le_self_add
  have hD : Tendsto D atTop (nhds 0) := by
    have hrec : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0)).comp (tendsto_add_atTop_nat 1)
      convert h using 1
      ext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hh := (tendsto_const_nhds (x := (a : ℝ))).mul hrec
    rw [mul_zero] at hh
    convert hh using 1
    ext n
    dsimp [D]
    ring
  have hK : Tendsto (fun n => (K n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    exact Eventually.of_forall fun n => by
      simp only [K, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
      linarith [b.coe_nonneg]
  -- Transfer the compact identity to the joint law of the full observation.
  let μ := brownianInputLaw N W
  let O := fun w => fullBlockReadout I a b (T.1 w)
  let P := fun w => ocyCompactPath N (K 0) (D 0) (hDpos 0) (T.1 w)
  let V := fun w => fullBlockSegment I (b := b) ha (T.1 w)
  have hO : Measurable O := (measurable_fullBlockReadout I a b).comp
    (measurable_ocy_transform_provider N T)
  have hP : Measurable P := (measurable_ocyCompactPath N (K 0) (D 0) (hDpos 0)).comp
    (measurable_ocy_transform_provider N T)
  have hV : Measurable V := (continuous_compactBlockInterior I (hDa 0) (hbK 0)).measurable.comp hP
  -- Pull back the finite interior tilt to the full exterior.
  obtain ⟨hPotential, B, hB, hformula⟩ := exists_full_block_kernel I ha hab W
  let : IsMarkovKernel B := hB
  have hjoint : μ.map (fun w => (O w, V w)) = (μ.map O) ⊗ₘ B := by
    -- Product tests and the exhaustion identity determine the joint measure.
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro g f
    let G : (FullBlockReadout I a b × ({i // i ∈ I} → InteriorBlockWindow a b)) →ᵇ ℝ := g.compContinuous ⟨Prod.fst, continuous_fst⟩
    let F : (FullBlockReadout I a b × ({i // i ∈ I} → InteriorBlockWindow a b)) →ᵇ ℝ := f.compContinuous ⟨Prod.snd, continuous_snd⟩
    let J := G * F
    have hi : Integrable (fun p => g p.1 * f p.2) ((μ.map O) ⊗ₘ B) := J.integrable _
    rw [Measure.integral_compProd hi]
    simp_rw [integral_const_mul]
    have hm : AEStronglyMeasurable (fun o => g o * ∫ z, f z ∂B o) (μ.map O) := by
      simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, integral_const_mul] using
        hi.aestronglyMeasurable.integral_kernel_compProd
    rw [integral_map hO.aemeasurable hm]
    change (∫ p, J p ∂μ.map (fun w => (O w, V w))) = _
    rw [integral_map (hO.prodMk hV).aemeasurable (J.continuous.aestronglyMeasurable)]
    have ht := full_block_weighted_exhaustion I hab T W hW D K hDpos hDa hbK hD hK g f
    calc
      _ = _ := ht.2.2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with w
        exact congrArg (g (O w) * ·)
          (full_block_kernel_compact_test I ha hab (hDpos 0) (hDa 0) (hbK 0) W B (T.1 w)
            (hformula (O w)) f).2.2.2.symm
  -- Disintegration identifies one common almost-everywhere conditional law.
  exact ⟨hPotential, B, hB, hformula, hjoint,
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hV hjoint⟩
end PathLaws.Polymer.OCY
