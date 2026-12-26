module

public import PathLaws.Polymer.OCY.TodaDoobInteriorBlockLaw
public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimit
public import PathLaws.Polymer.OCY.TodaCompactTiltTests

/-! Compact block restrictions for the OCY entrance law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace PathLaws.Polymer.OCY
/-- Restrict the selected coordinates of the compact ensemble to the interior
window, using the indices of `interiorBlockSegment`. -/
def compactBlockInterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    {i // i ∈ I} → InteriorBlockWindow a b :=
  fun i => ⟨fun u => p ⟨u.1, hδa.trans u.2.1, u.2.2.trans hbH⟩ i.1,
    by fun_prop⟩
/-- The selected-coordinate restriction is continuous, as in
`continuous_compactInterior`. -/
theorem continuous_compactBlockInterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H) :
    Continuous (@compactBlockInterior N I H a b δ hδa hbH) := by
  -- Restriction and coordinate evaluation are jointly continuous.
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc (a : ℝ) (b : ℝ) =>
    q.1 ⟨q.2.1, hδa.trans q.2.2.1, q.2.2.2.trans hbH⟩ i.1)
  fun_prop
/-- The compact exterior consists of the two selected-coordinate pieces and
all complementary-coordinate paths, as in `InteriorBlockObservation`. -/
abbrev CompactBlockExterior {N : ℕ} (I : Finset (Fin (N + 1)))
    (δ : ℝ) (H a b : ℝ≥0) :=
  ({i // i ∈ I} → C(Icc δ (a : ℝ), ℝ)) ×
    ({i // i ∈ I} → C(Icc (b : ℝ) (H : ℝ), ℝ)) ×
      ({i // i ∉ I} → C(Icc δ (H : ℝ), ℝ))
/-- Read the compact exterior pieces in the coordinate convention of
`observeInteriorBlock`. -/
def compactBlockExterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    CompactBlockExterior I δ H a b :=
  (fun (i : {i // i ∈ I}) => ⟨fun u : Icc δ (a : ℝ) => p ⟨u.1, u.2.1, u.2.2.trans (hab.trans hbH)⟩ i.1,
      by fun_prop⟩,
    fun (i : {i // i ∈ I}) => (⟨fun u : Icc (b : ℝ) (H : ℝ) => p (⟨u.1, hδa.trans ((show (a : ℝ) ≤ (b : ℝ) from hab).trans u.2.1), u.2.2⟩ : Icc δ (H : ℝ)) i.1, by exact (continuous_apply i.1).comp (p.continuous.comp (continuous_subtype_val.subtype_mk _))⟩ : C(Icc (b : ℝ) (H : ℝ), ℝ)),
    fun (i : {i // i ∉ I}) => ⟨fun u : Icc δ (H : ℝ) => p u i.1, by fun_prop⟩)
/-- The compact exterior readout is continuous, as in
`continuous_compactClampedExterior`. -/
theorem continuous_compactBlockExterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (@compactBlockExterior N I H a b δ hδa hab hbH) := by
  -- Each restricted coordinate is jointly continuous in path and time.
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc δ (a : ℝ) =>
      q.1 ⟨q.2.1, q.2.2.1, q.2.2.2.trans (hab.trans hbH)⟩ i.1)
    fun_prop
  · apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc (b : ℝ) (H : ℝ) =>
        q.1 ⟨q.2.1, hδa.trans ((show (a : ℝ) ≤ b from hab).trans q.2.2.1), q.2.2.2⟩ i.1)
      fun_prop
    · apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) × Icc δ (H : ℝ) =>
        q.1 q.2 i.1)
      fun_prop
/-- The coordinatewise sampler is jointly continuous by
`continuous_brownianBridgePath_joint_provider`. -/
theorem continuous_block_bridge_sample {J : Type*}
    {a b : ℝ} (hab : a < b) :
    Continuous (fun q : ((J → ℝ × ℝ) × (J → C(ℝ≥0, ℝ))) =>
      fun i => brownianBridgePath hab (q.1 i).1 (q.1 i).2 (q.2 i)) := by
  -- Each coordinate is the jointly continuous scalar bridge sampler.
  apply continuous_pi
  intro i
  have hc : Continuous (fun q : (J → ℝ × ℝ) × (J → C(ℝ≥0, ℝ)) =>
      (q.1 i, q.2 i)) := by fun_prop
  exact (continuous_brownianBridgePath_joint_provider hab).comp hc
/-- Assemble proposed selected paths with compact complementary paths, using
the coordinate convention of `interiorBlockWindowPaths`. -/
def compactBlockWindowPaths {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ))
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (i : Fin (N + 1)) :
    InteriorBlockWindow a b :=
  if hi : i ∈ I then z ⟨i, hi⟩ else
    ⟨fun u => p ⟨u.1, hδa.trans u.2.1, u.2.2.trans hbH⟩ i, by fun_prop⟩
/-- The incident potential of `interiorBlockPotential` on compact data. -/
noncomputable def compactBlockPotential {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ))
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (u : Icc (a : ℝ) (b : ℝ)) : ℝ :=
  ∑ i : Fin N, if i.succ ∈ I ∨ i.castSucc ∈ I then
    Real.exp (compactBlockWindowPaths I hδa hbH p z i.succ u -
      compactBlockWindowPaths I hδa hbH p z i.castSucc u) else 0
/-- The incident potential from `toda_block_weight_factorization` is jointly
continuous in compact data, proposed paths and time. -/
theorem continuous_compactBlockPotential {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H) :
    Continuous (fun q : (C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
      ({i // i ∈ I} → InteriorBlockWindow a b)) × Icc (a : ℝ) (b : ℝ) =>
        compactBlockPotential I hδa hbH q.1.1 q.1.2 q.2) := by
  classical
  -- Each assembled coordinate is continuous on the common time window.
  have hc (i : Fin (N + 1)) : Continuous (fun q :
      (C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
        ({i // i ∈ I} → InteriorBlockWindow a b)) × Icc (a : ℝ) (b : ℝ) =>
      compactBlockWindowPaths I hδa hbH q.1.1 q.1.2 i q.2) := by
    by_cases hi : i ∈ I
    · simp only [compactBlockWindowPaths, dite_eq_left hi]
      fun_prop
    · simp only [compactBlockWindowPaths, dite_eq_right hi, ContinuousMap.coe_mk]
      fun_prop
  -- The incident-bond sum is finite.
  unfold compactBlockPotential
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.succ ∈ I ∨ i.castSucc ∈ I
  · simp only [hi, ite_true]
    exact ((hc i.succ).sub (hc i.castSucc)).rexp
  · simp only [hi, ite_false]
    exact continuous_const
/-- The exponential incident-bond weight in `exists_interior_block_tilt`,
expressed on compact ensemble data. -/
noncomputable def compactBlockWeight {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (_hab : a ≤ b) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ))
    (z : {i // i ∈ I} → InteriorBlockWindow a b) : ℝ :=
  Real.exp (-(∫ u, compactBlockPotential I hδa hbH p z u
    ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)))
/-- The incident-bond weight from `toda_block_weight_factorization` is jointly
continuous on the compact ensemble and the proposed interior block. -/
theorem continuous_compactBlockWeight {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
      ({i // i ∈ I} → InteriorBlockWindow a b) =>
      compactBlockWeight I hδa hab hbH q.1 q.2) := by
  -- Extend time continuously by projection onto the compact interval.
  let P := C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
    ({i // i ∈ I} → InteriorBlockWindow a b)
  let F : P → ℝ → ℝ := fun q t =>
    compactBlockPotential I hδa hbH q.1 q.2 (Set.projIcc (a : ℝ) (b : ℝ) (show (a : ℝ) ≤ b from hab) t)
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun q : P × ℝ => compactBlockPotential I hδa hbH
      q.1.1 q.1.2 (Set.projIcc (a : ℝ) (b : ℝ) (show (a : ℝ) ≤ b from hab) q.2))
    exact (continuous_compactBlockPotential I hδa hbH).comp
      (continuous_fst.prodMk ((continuous_projIcc (h := (show (a : ℝ) ≤ b from hab))).comp continuous_snd))
  have hI : Continuous (fun q : P => ∫ t in (a : ℝ)..(b : ℝ), F q t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
  -- The projected integral agrees with integration over the interval subtype.
  have heq : (fun q : P => ∫ u, compactBlockPotential I hδa hbH q.1 q.2 u
      ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)) =
      fun q => ∫ t in (a : ℝ)..(b : ℝ), F q t := by
    funext q
    have hsub : (fun u : Icc (a : ℝ) (b : ℝ) => F q u) =
        compactBlockPotential I hδa hbH q.1 q.2 := by
      funext u
      simp only [F, Set.projIcc_of_mem (show (a : ℝ) ≤ b from hab) u.2]
    calc
      _ = ∫ u : Icc (a : ℝ) (b : ℝ), F q u ∂volume.comap Subtype.val := by rw [hsub]
      _ = ∫ t in Icc (a : ℝ) (b : ℝ), F q t := integral_subtype_comap measurableSet_Icc (F q)
      _ = ∫ t in Ioc (a : ℝ) (b : ℝ), F q t := integral_Icc_eq_integral_Ioc
      _ = ∫ t in (a : ℝ)..(b : ℝ), F q t := (intervalIntegral.integral_of_le hab).symm
  rw [← heq] at hI
  exact hI.neg.rexp
/-- The incident potential in `toda_block_weight_factorization` is integrable
on the resampling interval. -/
theorem integrable_compactBlockPotential {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ))
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    Integrable (compactBlockPotential I hδa hbH p z)
      (volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)) := by
  -- Specialize the accepted incident-energy certificate to the assembled paths.
  exact ((toda_block_weight_factorization N a b I).2.1
    (compactBlockWindowPaths I hδa hbH p z)).1
/-- The incident weight in `toda_block_weight_factorization` is positive and at
most one, including empty and full selected blocks. -/
theorem compactBlockWeight_pos_le_one {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ))
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    0 < compactBlockWeight I hδa hab hbH p z ∧ compactBlockWeight I hδa hab hbH p z ≤ 1 := by
  -- Specialize the accepted incident-weight bounds to the assembled paths.
  exact ((toda_block_weight_factorization N a b I).2.2.2.2.1
    (compactBlockWindowPaths I hδa hbH p z)).1
-- Bounded parameter-dependent integrals under the product sampler vary continuously.
private theorem continuous_block_bridge_integral {J X : Type*} [Fintype J]
    [TopologicalSpace X] [FirstCountableTopology X] {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (e : X → J → ℝ × ℝ) (he : Continuous e)
    (g : X × (J → C(Icc a b, ℝ)) → ℝ) (hg : Continuous g) (C : ℝ)
    (hC : ∀ q z, ‖g (q, z)‖ ≤ C) :
    Continuous (fun q => ∫ z, g (q, z) ∂(blockBridgeKernel hab W (e q))) := by
  let μ : Measure (J → C(ℝ≥0, ℝ)) := Measure.pi (fun _ => W.toMeasure)
  let B := fun q : X × (J → C(ℝ≥0, ℝ)) =>
    fun i => brownianBridgePath hab (e q.1 i).1 (e q.1 i).2 (q.2 i)
  have hB : Continuous B := (continuous_block_bridge_sample hab).comp
    ((he.comp continuous_fst).prodMk continuous_snd)
  let F := fun q : X × (J → C(ℝ≥0, ℝ)) => g (q.1, B q)
  have hF : Continuous F := hg.comp (continuous_fst.prodMk hB)
  -- A fixed product input law and a uniform bound permit dominated continuity.
  have hc : Continuous (fun q => ∫ w, F (q, w) ∂μ) :=
    MeasureTheory.continuous_of_dominated (bound := fun _ => C)
      (fun q => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun q => ae_of_all _ fun w => hC q (B (q, w)))
      (integrable_const C)
      (ae_of_all _ fun w => hF.comp (continuous_id.prodMk continuous_const))
  -- The block kernel is the pushforward of this fixed product law.
  convert hc using 1
  funext q
  change (∫ z, g (q, z) ∂μ.map (fun w => B (q, w))) = _
  exact integral_map ((hB.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable)
    ((hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
/-- Endpoint vectors for the product kernel of `blockBridgeKernel_apply`. -/
def compactBlockEndpoints {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) : {i // i ∈ I} → ℝ × ℝ :=
  fun i => (p ⟨a, hδa, hab.trans hbH⟩ i.1, p ⟨b, hδa.trans hab, hbH⟩ i.1)
/-- The endpoints of `interiorBlockEndpoints` vary continuously with compact paths. -/
theorem continuous_compactBlockEndpoints {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (@compactBlockEndpoints N I H a b δ hδa hab hbH) := by
  -- Each component is evaluation at a fixed time and coordinate.
  apply continuous_pi
  intro i
  exact ((continuous_apply i.1).comp (continuous_eval_const _)).prodMk
    ((continuous_apply i.1).comp (continuous_eval_const _))
/-- The compact incident weight has a positive product-bridge normalizer,
as in `exists_interior_block_tilt`. -/
theorem compactBlockWeight_bridge_normalizer {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    let F := blockBridgeKernel (show (a : ℝ) < b from hab) W
      (compactBlockEndpoints I hδa hab.le hbH p)
    Integrable (compactBlockWeight I hδa hab.le hbH p) F ∧
      0 < ∫ z, compactBlockWeight I hδa hab.le hbH p z ∂F := by
  -- The bounded positive weight normalizes under the probability kernel.
  let F := blockBridgeKernel (show (a : ℝ) < b from hab) W
    (compactBlockEndpoints I hδa hab.le hbH p)
  have hm : Measurable (compactBlockWeight I hδa hab.le hbH p) :=
    ((continuous_compactBlockWeight I hδa hab.le hbH).comp
      (continuous_const.prodMk continuous_id)).measurable
  have h := TodaBridgeNormalization.bounded_weight F (compactBlockWeight I hδa hab.le hbH p) hm
    (fun z => (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).1)
    (fun z => (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).2)
  exact ⟨h.1, h.2.1⟩
/-- The weighted numerator in `exists_interior_block_tilt` is integrable
under the compact product bridge for every bounded continuous test. -/
theorem compactBlockWeight_bridge_numerator_integrable {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    Integrable (fun z => compactBlockWeight I hδa hab.le hbH p z * f z)
      (blockBridgeKernel (show (a : ℝ) < b from hab) W (compactBlockEndpoints I hδa hab.le hbH p)) := by
  -- A bounded test preserves integrability of the positive incident weight.
  exact (compactBlockWeight_bridge_normalizer I hδa hab hbH W p).1.mul_bdd
    (c := ‖f‖) f.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun z => f.norm_coe_le_norm z)
/-- The normalized product-bridge test in `exists_interior_block_tilt` is
continuous; its numerator is integrable by `compactBlockWeight_bridge_numerator_integrable`. -/
theorem continuous_compactBlock_bridge_expectation {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) :
    Continuous (fun p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) =>
      (∫ z, compactBlockWeight I hδa hab.le hbH p z * f z
        ∂(blockBridgeKernel (show (a : ℝ) < b from hab) W
          (compactBlockEndpoints I hδa hab.le hbH p))) /
      (∫ z, compactBlockWeight I hδa hab.le hbH p z
        ∂(blockBridgeKernel (show (a : ℝ) < b from hab) W
          (compactBlockEndpoints I hδa hab.le hbH p)))) := by
  let r := fun q : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) ×
      ({i // i ∈ I} → InteriorBlockWindow a b) => compactBlockWeight I hδa hab.le hbH q.1 q.2
  have hr : Continuous r := continuous_compactBlockWeight I hδa hab.le hbH
  -- Apply dominated continuity to the denominator and numerator.
  have hd := continuous_block_bridge_integral (show (a : ℝ) < b from hab) W
    (compactBlockEndpoints I hδa hab.le hbH) (continuous_compactBlockEndpoints I hδa hab.le hbH)
    r hr 1 (fun p z => by
      rw [Real.norm_eq_abs, abs_of_pos (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).1]
      exact (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).2)
  have hn := continuous_block_bridge_integral (show (a : ℝ) < b from hab) W
    (compactBlockEndpoints I hδa hab.le hbH) (continuous_compactBlockEndpoints I hδa hab.le hbH)
    (fun q => r q * f q.2) (hr.mul (f.continuous.comp continuous_snd)) ‖f‖
    (fun p z => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).1]
      calc
        _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right
          (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).2 (norm_nonneg _)
        _ ≤ ‖f‖ := by simpa only [one_mul] using f.norm_coe_le_norm z)
  -- Strict positivity of the normalizer permits division.
  exact hn.div hd (fun p => ne_of_gt (compactBlockWeight_bridge_normalizer I hδa hab hbH W p).2)
/-- Restrict `InteriorBlockObservation` to the compact exterior window. -/
def finiteBlockCompactExterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b) (hbH : b ≤ H)
    (o : InteriorBlockObservation I H a b) : CompactBlockExterior I δ H a b :=
  (fun (i : {i // i ∈ I}) =>
      (⟨fun u : Icc δ (a : ℝ) =>
        o.1 i ⟨⟨u.1, hδ.trans u.2.1⟩, Or.inl u.2.2, u.2.2.trans (hab.trans hbH)⟩,
        by fun_prop⟩ : C(Icc δ (a : ℝ), ℝ)),
    fun (i : {i // i ∈ I}) =>
      (⟨fun u : Icc (b : ℝ) (H : ℝ) =>
        o.1 i ⟨⟨u.1, b.coe_nonneg.trans u.2.1⟩, Or.inr u.2.1, u.2.2⟩,
        by fun_prop⟩ : C(Icc (b : ℝ) (H : ℝ), ℝ)),
    fun (i : {i // i ∉ I}) =>
      (⟨fun u : Icc δ (H : ℝ) => o.2 i ⟨u.1, hδ.trans u.2.1, u.2.2⟩,
        by fun_prop⟩ : C(Icc δ (H : ℝ), ℝ)))

local instance compactBlockExteriorLocallyCompact (H a b : ℝ≥0) :
    LocallyCompactSpace (InteriorBlockExterior H a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace
/-- The exterior in `exists_smooth_whittaker_doob_interior_block_bridge` restricts continuously. -/
theorem continuous_finiteBlockCompactExterior {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b) (hbH : b ≤ H) :
    Continuous (@finiteBlockCompactExterior N I H a b δ hδ hab hbH) := by
  -- Each component is a fixed restriction of a coordinate path.
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : InteriorBlockObservation I H a b × Icc δ (a : ℝ) =>
      q.1.1 i ⟨⟨q.2.1, hδ.trans q.2.2.1⟩, Or.inl q.2.2.2, q.2.2.2.trans (hab.trans hbH)⟩)
    fun_prop
  · apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : InteriorBlockObservation I H a b × Icc (b : ℝ) (H : ℝ) =>
        q.1.1 i ⟨⟨q.2.1, b.coe_nonneg.trans q.2.2.1⟩, Or.inr q.2.2.1, q.2.2.2⟩)
      fun_prop
    · apply continuous_pi
      intro i
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : InteriorBlockObservation I H a b × Icc δ (H : ℝ) =>
        q.1.2 i ⟨q.2.1, hδ.trans q.2.2.1, q.2.2.2⟩)
      fun_prop
/-- The exterior in `observeInteriorBlock` agrees with the compact entrance
restriction by O’Connell Section 8 and `rowClamp_elapsed`. -/
theorem finiteBlockCompactExterior_entrance {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ) (hδa : δ ≤ (a : ℝ))
    (hab : a ≤ b) (hbH : b ≤ H) (x : TodaState N) (w : InputPaths N) :
    finiteBlockCompactExterior I hδ hab hbH (observeInteriorBlock I H a b x w) =
      compactBlockExterior I hδa hab hbH
        (entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)) := by
  -- Clamping is the identity throughout the compact window.
  ext i u <;> simp only [finiteBlockCompactExterior, observeInteriorBlock,
    compactBlockExterior, entranceCompactPath, compactEuclideanBrownianInput,
    ContinuousMap.coe_mk, brownianSegment]
  · congr 2
    apply NNReal.eq
    exact (rowClamp_elapsed H u.1 (hδ.trans u.2.1) (u.2.2.trans (hab.trans hbH))).symm
  · congr 2
    apply NNReal.eq
    exact (rowClamp_elapsed H u.1 (b.coe_nonneg.trans u.2.1) u.2.2).symm
  · change x i.1 + w i.1 ⟨u.1, hδ.trans u.2.1⟩ = _
    congr 2
    apply NNReal.eq
    exact (rowClamp_elapsed H u.1 (hδ.trans u.2.1) u.2.2).symm
/-- The compact interior agrees with `interiorBlockSegment` on each
finite-start input path by `rowClamp_elapsed`. -/
theorem compactBlockInterior_entrance {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (x : TodaState N) (w : InputPaths N) :
    compactBlockInterior I hδa hbH
      (entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)) =
      interiorBlockSegment I a b x w := by
  -- The entrance clamp fixes every time in the interior window.
  funext i
  ext u
  change x i.1 + w i.1 ((RowLiftAux.rowClamp H u.1).1) =
    x i.1 + w i.1 ⟨u.1, a.coe_nonneg.trans u.2.1⟩
  congr 2
  apply NNReal.eq
  exact rowClamp_elapsed H u.1 (a.coe_nonneg.trans u.2.1) (u.2.2.trans hbH)
/-- The compact endpoints agree with `interiorBlockEndpoints` on each
finite-start input path by `rowClamp_elapsed`. -/
theorem compactBlockEndpoints_entrance {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (x : TodaState N) (w : InputPaths N) :
    compactBlockEndpoints I hδa hab.le hbH
      (entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)) =
      interiorBlockEndpoints hab hbH (observeInteriorBlock I H a b x w) := by
  -- Both endpoints are fixed by the entrance clamp.
  funext i
  apply Prod.ext
  · change x i.1 + w i.1 ((RowLiftAux.rowClamp H a).1) = x i.1 + w i.1 a
    congr 2
    apply NNReal.eq
    exact rowClamp_elapsed H a a.coe_nonneg (hab.le.trans hbH)
  · change x i.1 + w i.1 ((RowLiftAux.rowClamp H b).1) = x i.1 + w i.1 b
    congr 2
    apply NNReal.eq
    exact rowClamp_elapsed H b b.coe_nonneg hbH
/-- The compact potential agrees with `interiorBlockPotential` on finite-start
paths by `rowClamp_elapsed`. -/
theorem compactBlockPotential_entrance {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hbH : b ≤ H)
    (x : TodaState N) (w : InputPaths N)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (u : Icc (a : ℝ) (b : ℝ)) :
    compactBlockPotential I hδa hbH
      (entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)) z u =
      interiorBlockPotential hbH (observeInteriorBlock I H a b x w) z u := by
  classical
  -- The selected paths coincide; complementary paths agree after unclamping.
  have he (i : Fin (N + 1)) : compactBlockWindowPaths I hδa hbH
      (entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)) z i u =
      interiorBlockWindowPaths hbH (observeInteriorBlock I H a b x w) z i u := by
    by_cases hi : i ∈ I
    · simp only [compactBlockWindowPaths, interiorBlockWindowPaths, dite_eq_left hi]
    · simp only [compactBlockWindowPaths, interiorBlockWindowPaths, dite_eq_right hi,
        ContinuousMap.coe_mk, observeInteriorBlock, brownianSegment]
      change x i + w i ((RowLiftAux.rowClamp H u.1).1) = x i + w i ⟨u.1, _⟩
      congr 2
      apply NNReal.eq
      exact rowClamp_elapsed H u.1 (a.coe_nonneg.trans u.2.1) (u.2.2.trans hbH)
  -- Substitute the equal assembled paths into the same finite bond sum.
  simp only [compactBlockPotential, interiorBlockPotential, he]
/-- The compact weight agrees with the weight in `exists_interior_block_tilt`
on every finite-start input path. -/
theorem compactBlockWeight_entrance {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a ≤ b) (hbH : b ≤ H)
    (x : TodaState N) (w : InputPaths N)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    compactBlockWeight I hδa hab hbH
      (entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)) z =
    Real.exp (-(∫ u, interiorBlockPotential hbH (observeInteriorBlock I H a b x w) z u
      ∂volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ))) := by
  -- Both integrands are the same incident-bond sum.
  unfold compactBlockWeight
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ (compactBlockPotential_entrance I hδa hbH x w z)
/-- The normalized incident-bridge test of `exists_interior_block_tilt` is
bounded by the test norm; `compactBlockWeight_bridge_numerator_integrable` supplies integrability. -/
theorem norm_compactBlock_bridge_expectation_le {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ)
    (p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ)) :
    let F := blockBridgeKernel (show (a : ℝ) < b from hab) W
      (compactBlockEndpoints I hδa hab.le hbH p)
    ‖(∫ z, compactBlockWeight I hδa hab.le hbH p z * f z ∂F) /
      (∫ z, compactBlockWeight I hδa hab.le hbH p z ∂F)‖ ≤ ‖f‖ := by
  let F := blockBridgeKernel (show (a : ℝ) < b from hab) W
    (compactBlockEndpoints I hδa hab.le hbH p)
  let r := compactBlockWeight I hδa hab.le hbH p
  have h := compactBlockWeight_bridge_normalizer I hδa hab hbH W p
  have hp (z) : 0 < r z := (compactBlockWeight_pos_le_one I hδa hab.le hbH p z).1
  have hi : Integrable (fun z => r z * f z) F :=
    compactBlockWeight_bridge_numerator_integrable I hδa hab hbH W f p
  -- Bound the weighted integral by the normalizer times the test norm.
  have hb : ‖∫ z, r z * f z ∂F‖ ≤ (∫ z, r z ∂F) * ‖f‖ := by
    calc
      _ ≤ ∫ z, ‖r z * f z‖ ∂F := norm_integral_le_integral_norm _
      _ ≤ ∫ z, r z * ‖f‖ ∂F := by
        apply integral_mono hi.norm (h.1.mul_const ‖f‖)
        intro z
        change ‖r z * f z‖ ≤ r z * ‖f‖
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hp z)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) (hp z).le
      _ = _ := integral_mul_const _ _
  -- Divide by the strictly positive normalizer.
  change ‖(∫ z, r z * f z ∂F) / (∫ z, r z ∂F)‖ ≤ ‖f‖
  rw [norm_div, Real.norm_eq_abs (∫ z, r z ∂F), abs_of_pos h.2]
  exact (div_le_iff₀ h.2).2 (by simpa only [mul_comm] using hb)
/-- The bounded continuous normalized bridge test used in
`exists_interior_block_tilt` on the compact ensemble. -/
noncomputable def compactBlockBridgeTest {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) :
    C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) →ᵇ ℝ := by
  let B := fun p : C(Icc δ (H : ℝ), Fin (N + 1) → ℝ) =>
    (∫ z, compactBlockWeight I hδa hab.le hbH p z * f z
      ∂(blockBridgeKernel (show (a : ℝ) < b from hab) W
        (compactBlockEndpoints I hδa hab.le hbH p))) /
    (∫ z, compactBlockWeight I hδa hab.le hbH p z
      ∂(blockBridgeKernel (show (a : ℝ) < b from hab) W
        (compactBlockEndpoints I hδa hab.le hbH p)))
  -- The uniform bound gives a bound on distances between test values.
  exact BoundedContinuousFunction.mkOfBound
    ⟨B, continuous_compactBlock_bridge_expectation I hδa hab hbH W f⟩ (2 * ‖f‖) (by
      intro p q
      have hp := norm_compactBlock_bridge_expectation_le I hδa hab hbH W f p
      have hq := norm_compactBlock_bridge_expectation_le I hδa hab hbH W f q
      change dist (B p) (B q) ≤ 2 * ‖f‖
      calc
        _ ≤ ‖B p‖ + ‖B q‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * ‖f‖ := by linarith)
/-- The compact OCY Gibbs identity follows from
`exists_smooth_whittaker_doob_interior_block_bridge` and O'Connell Section 8,
`whittaker_doob_compact_weak_tendsto_ocy`. The bridge mass is positive by
`compactBlockWeight_bridge_normalizer`. -/
theorem ocy_compact_block_bridge_tilt_test {N : ℕ} (I : Finset (Fin (N + 1)))
    {H a b : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hδa : δ ≤ (a : ℝ)) (hab : a < b) (hbH : b ≤ H)
    (T : OCYTransform N) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (g : CompactBlockExterior I δ H a b →ᵇ ℝ)
    (f : ({i // i ∈ I} → InteriorBlockWindow a b) →ᵇ ℝ) :
    let μ := (brownianInputLaw N W).map (fun w => ocyCompactPath N H δ hδ (T.1 w))
    (∀ p, Integrable (fun z => compactBlockWeight I hδa hab.le hbH p z * f z)
      (blockBridgeKernel (show (a : ℝ) < b from hab) W (compactBlockEndpoints I hδa hab.le hbH p))) ∧
    Integrable (fun p => g (compactBlockExterior I hδa hab.le hbH p) *
      f (compactBlockInterior I hδa hbH p)) μ ∧
    Integrable (fun p => g (compactBlockExterior I hδa hab.le hbH p) *
      compactBlockBridgeTest I hδa hab hbH W f p) μ ∧
    (∫ p, g (compactBlockExterior I hδa hab.le hbH p) * f (compactBlockInterior I hδa hbH p) ∂μ) =
    ∫ p, g (compactBlockExterior I hδa hab.le hbH p) * compactBlockBridgeTest I hδa hab hbH W f p ∂μ := by
  classical
  -- Use the same Whittaker witness in the finite-start law and the weak limit.
  obtain ⟨ψ, _, hψ, hfinite⟩ := exists_smooth_whittaker_doob_interior_block_bridge N
  obtain ⟨_, P, Q, hP, hQ, hweak⟩ :=
    whittaker_doob_compact_weak_tendsto_ocy N H δ hδ W hW ψ hψ T
  let G := g.compContinuous ⟨_, continuous_compactBlockExterior I hδa hab.le hbH⟩
  let U := G * f.compContinuous ⟨_, continuous_compactBlockInterior I hδa hbH⟩
  let V := G * compactBlockBridgeTest I hδa hab hbH W f
  have heq (n) : (∫ p, U p ∂(P n : Measure _)) = ∫ p, V p ∂(P n : Measure _) := by
    let x := entranceRow N (n : ℝ)
    let C := fun w => entranceCompactPath N H δ (compactEuclideanBrownianInput H x w)
    let O := observeInteriorBlock I H a b x
    let S := interiorBlockSegment I a b x
    let E := g.compContinuous ⟨_, continuous_finiteBlockCompactExterior I hδ.le hab.le hbH⟩
    let J := E.compContinuous ⟨Prod.fst, continuous_fst⟩ *
      f.compContinuous ⟨Prod.snd, continuous_snd⟩
    obtain ⟨_, _, _, _, hf⟩ := hfinite W hW
    obtain ⟨_, hρ, hp, hprob, B, hB, hBa, _, hjoint, _⟩ := hf I x H a b hab hbH
    let M := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-(∫ t : ℝ in 0..(H : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ t.toNNReal) -
          (x i.castSucc + w i.castSucc t.toNNReal)))) * ψ (fun i => x i + w i H) / ψ x))
    let : IsProbabilityMeasure M := hprob
    let : IsMarkovKernel B := hB
    have hmC : Measurable C := (measurable_entranceCompactPath N H δ).comp
      (continuous_compactEuclideanBrownianInput H x).measurable
    have hmO := measurable_observe I H a b x
    have hmOS := hmO.prodMk (measurable_segment I a b x)
    -- Pull the tests to the input law and apply the finite-start joint-kernel identity.
    have hcompact : (P n : Measure _) = M.map C := by
      simpa only [C, M, x, compactEuclideanBrownianInput, zero_add] using hP n
    rw [hcompact, integral_map hmC.aemeasurable U.continuous.aestronglyMeasurable,
      integral_map hmC.aemeasurable V.continuous.aestronglyMeasurable]
    trans ∫ w, J (O w, S w) ∂M
    · apply integral_congr_ae
      exact ae_of_all _ fun w => congrArg₂ (· * ·)
        (congrArg g (finiteBlockCompactExterior_entrance I hδ.le hδa hab.le hbH x w)).symm
        (congrArg f (compactBlockInterior_entrance I hδa hbH x w))
    have hi := J.integrable (μ := (M.map O) ⊗ₘ B)
    change M.map (fun w => (O w, S w)) = (M.map O) ⊗ₘ B at hjoint
    rw [← integral_map hmOS.aemeasurable J.continuous.aestronglyMeasurable, hjoint,
      Measure.integral_compProd hi, integral_map hmO.aemeasurable]
    · apply integral_congr_ae
      filter_upwards [] with w
      change (∫ z, E (O w) * f z ∂B (O w)) = V (C w)
      -- Match the exterior and both fiber integrals with the compact sampler.
      have hweight := funext (compactBlockWeight_entrance I hδa hab.le hbH x w)
      have hnum := compactBlockWeight_bridge_numerator_integrable I hδa hab hbH W f (C w)
      rw [compactBlockEndpoints_entrance I hδa hab hbH x w, blockBridgeKernel_apply, hweight] at hnum
      have hsection := hBa (O w)
      have hfi : Integrable f (B (O w)) := f.integrable _
      rw [hsection.2.2] at hfi
      have hratio := (normalized_tilt_integral _ _ f hρ.of_uncurry_left
        (fun z => (hp (O w) z).1.le) hsection.1 hnum hsection.2.1 hfi).2.2.2
      rw [integral_const_mul, hsection.2.2, hratio]
      change _ = g (compactBlockExterior I hδa hab.le hbH (C w)) * _
      unfold compactBlockBridgeTest
      simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
        blockBridgeKernel_apply]
      dsimp only [C]
      rw [compactBlockEndpoints_entrance I hδa hab hbH x w, hweight]
      rw [← finiteBlockCompactExterior_entrance I hδ.le hδa hab.le hbH x w]
      rfl
    · exact hi.integral_compProd.aestronglyMeasurable
  -- Pass both bounded continuous integrals to the actual OCY compact law.
  have htests := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
  have hlim := tendsto_nhds_unique (htests U) (by simpa only [heq] using htests V)
  have hUi := U.integrable (μ := (Q : Measure _))
  have hVi := V.integrable (μ := (Q : Measure _))
  rw [hQ] at hlim hUi hVi
  refine ⟨?_, hUi, hVi, hlim⟩
  -- The helper supplies the numerator certificate on every compact path.
  exact compactBlockWeight_bridge_numerator_integrable I hδa hab hbH W f

end PathLaws.Polymer.OCY
