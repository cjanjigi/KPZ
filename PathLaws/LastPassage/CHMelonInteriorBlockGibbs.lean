module

public import PathLaws.LastPassage.CHPaddedInteriorBlockGibbsTests
public import PathLaws.LastPassage.CHMelonInteriorBlockTestLimit
public import PathLaws.LastPassage.CHMelonExteriorCylinderExtension
public import PathLaws.LastPassage.CHMelonLimitGibbs
public import PathLaws.Polymer.OCY.TodaDoobInteriorBlockBridge

/-! Full exterior joint and conditional block Gibbs laws in Corwin–Hammond Proposition 3.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The finite two-wall Gibbs tests pass to the ordered weak limit, by
`padded_interior_block_gibbs_tests` and `rescaledMelon_interiorBlock_test_limit`
in Corwin–Hammond Proposition 3.7. -/
theorem melon_limit_interiorBlock_finite_tests
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (j m : ℕ) (hj : 0 < j) {a b : ℝ} (hab : a < b)
    (F : Finset (ExteriorIndex j m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    (∫ L, φ (finiteExteriorEvaluation j m a b F L) *
      f (interiorRestriction j m a b L) ∂(P : Measure LineEnsemble)) =
    ∫ L, φ (finiteExteriorEvaluation j m a b F L) *
      (∫ z, f z ∂physicalInteriorBlockBridgeLaw hab
        (fun i => L (j + i.val) a) (fun i => L (j + i.val) b)
        ((L (j + m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩)
        ((L (j - 1)).comp ⟨Subtype.val, continuous_subtype_val⟩))
      ∂(P : Measure LineEnsemble) := by
  -- Finite padded melons satisfy the two-wall identity eventually.
  have hfinite := padded_interior_block_gibbs_tests Q hpad j m hj hab F φ f
  -- The checked weak-limit theorem transfers both sides to the same limit.
  have hlimit := rescaledMelon_interiorBlock_test_limit Q hpad P hQ hstrict j m hj hab F φ f
  apply hlimit.2.2.2.2.2.2
  have hE (L : LineEnsemble) :
      {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
        (∀ t, StrictAnti (fun i => z i t)) ∧
        (∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ i t, z i t < L (j - 1) t.val} =
      {z | ((∀ i t, L (j + m + 1) t.val < z i t) ∧
        ∀ t, StrictAnti (fun i => z i t)) ∧ ∀ i t, z i t < L (j - 1) t.val} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq]; tauto
  filter_upwards [hfinite] with n hn
  simpa only [physicalInteriorBlockBridgeLaw, ProbabilityTheory.cond, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, hE] using hn.2.2.2

private abbrev Block (m : ℕ) (a b : ℝ) := Fin (m + 1) → C(Set.Icc a b, ℝ)
private abbrev Obs (j m : ℕ) (a b : ℝ) := ExteriorPathSpace j m a b

private def rowIndex (j m : ℕ) (i : Fin (m + 1)) : Set.Icc j (j + m) :=
  ⟨j + i.val, by simp only [Set.mem_Icc]; have := i.isLt; omega⟩

private def wallIndex (j m : ℕ) : {i : ℕ // i ∉ Set.Icc j (j + m)} :=
  ⟨j + m + 1, by simp⟩

private def pinLeft {j m : ℕ} {a b : ℝ} (o : Obs j m a b) (i : Fin (m + 1)) : ℝ :=
  (o.1 (rowIndex j m i)).1 ⟨a, le_rfl⟩

private def pinRight {j m : ℕ} {a b : ℝ} (o : Obs j m a b) (i : Fin (m + 1)) : ℝ :=
  (o.1 (rowIndex j m i)).2 ⟨b, le_rfl⟩

private def wall {j m : ℕ} {a b : ℝ} (o : Obs j m a b) : C(Set.Icc a b, ℝ) :=
  (o.2 (wallIndex j m)).comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem measurable_pins_wall {j m : ℕ} {a b : ℝ} :
    Measurable (fun o : Obs j m a b => ((pinLeft o, pinRight o), wall o)) := by
  have hl : Measurable (fun o : Obs j m a b => pinLeft o) := by
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval _).comp
      (((measurable_pi_apply (rowIndex j m i)).comp measurable_fst).fst)
  have hr : Measurable (fun o : Obs j m a b => pinRight o) := by
    apply Measurable.of_eval
    intro i
    exact (ContinuousMap.measurable_eval _).comp
      (((measurable_pi_apply (rowIndex j m i)).comp measurable_fst).snd)
  have hw : Measurable (fun o : Obs j m a b => wall o) :=
    (ContinuousMap.continuous_precomp _).measurable.comp
      ((measurable_pi_apply (wallIndex j m)).comp measurable_snd)
  exact (hl.prodMk hr).prodMk hw

private noncomputable def freeKernel {j m : ℕ} {a b : ℝ} (hab : a < b) :
    Kernel (Obs j m a b) (Block m a b) :=
  (PathLaws.Polymer.OCY.blockBridgeKernel (J := Fin (m + 1)) hab
    (scaledPathLaw 2 standardWienerPathLaw)).comap
    (fun o i => (pinLeft o i, pinRight o i)) (by
      apply Measurable.of_eval
      intro i
      exact (((measurable_pi_apply i).comp (measurable_pins_wall (j := j) (m := m) (a := a) (b := b)).fst.fst).prodMk
        ((measurable_pi_apply i).comp (measurable_pins_wall (j := j) (m := m) (a := a) (b := b)).fst.snd)))

private instance freeKernel_markov {j m : ℕ} {a b : ℝ} (hab : a < b) :
    IsMarkovKernel (freeKernel (j := j) (m := m) hab) := by
  unfold freeKernel
  infer_instance

private theorem freeKernel_apply {j m : ℕ} {a b : ℝ} (hab : a < b) (o : Obs j m a b) :
    freeKernel hab o = Measure.pi (fun i => (brownianBridgeLaw hab (pinLeft o i)
      (pinRight o i) (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))) := by
  rw [freeKernel, Kernel.comap_apply, PathLaws.Polymer.OCY.blockBridgeKernel_apply]

private def upperIndex (j m : ℕ) : {i : ℕ // i ∉ Set.Icc j (j + m)} := by
  classical
  exact ⟨if j = 0 then j + m + 1 else j - 1, by
    split_ifs <;> simp; omega⟩

private def upperWall {j m : ℕ} {a b : ℝ} (o : Obs j m a b) : C(Set.Icc a b, ℝ) :=
  (o.2 (upperIndex j m)).comp ⟨Subtype.val, continuous_subtype_val⟩

private theorem measurable_upperWall {j m : ℕ} {a b : ℝ} :
    Measurable (upperWall (j := j) (m := m) (a := a) (b := b)) :=
  (ContinuousMap.continuous_precomp _).measurable.comp
    ((measurable_pi_apply (upperIndex j m)).comp measurable_snd)

private def acceptance {j m : ℕ} {a b : ℝ} : Set (Obs j m a b × Block m a b) :=
  {p | ((∀ i t, wall p.1 t < p.2 i t) ∧ ∀ t, StrictAnti (fun i => p.2 i t)) ∧
    ∀ i t, p.2 i t < upperWall p.1 t}

private theorem measurable_acceptance {j m : ℕ} {a b : ℝ} :
    MeasurableSet (acceptance (j := j) (m := m) (a := a) (b := b)) := by
  have hrow (i : Fin (m + 1)) : Measurable (fun p : Obs j m a b × Block m a b => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have pair_order (f g : Obs j m a b × Block m a b → C(Set.Icc a b, ℝ))
      (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {p | ∀ t, f p t < g p t} := by
    let pair : (Obs j m a b × Block m a b) → Fin 2 → C(Set.Icc a b, ℝ) :=
      fun p i => if i = 0 then f p else g p
    have hm : Measurable pair := by
      apply Measurable.of_eval
      intro i
      by_cases h : i = 0
      · simpa [pair, h] using hf
      · simpa [pair, h] using hg
    have hs := (PathLaws.measurableSet_ordered_paths (n := 2) (a := a) (b := b)).preimage hm
    convert hs using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h t i k hik
      fin_cases i <;> fin_cases k <;> simp_all [pair]
      exact h t.val t.property.1 t.property.2
    · intro h t
      simpa [pair] using h t (show (0 : Fin 2) < 1 by decide)
  have hlo (i : Fin (m + 1)) := pair_order (fun p => wall p.1) (fun p => p.2 i)
    ((measurable_pins_wall (j := j) (m := m) (a := a) (b := b)).snd.comp measurable_fst) (hrow i)
  have hhi (i : Fin (m + 1)) := pair_order (fun p => p.2 i) (fun p => upperWall p.1)
    (hrow i) (measurable_upperWall.comp measurable_fst)
  have horder : MeasurableSet {p : Obs j m a b × Block m a b |
      ∀ t, StrictAnti (fun i => p.2 i t)} := by
    have hs := (PathLaws.measurableSet_ordered_paths (n := m + 1) (a := a) (b := b)).preimage
      (show Measurable (fun p : Obs j m a b × Block m a b => fun i => p.2 i.rev) from
        Measurable.of_eval fun i => (measurable_pi_apply i.rev).comp measurable_snd)
    convert hs using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h t i k hik
      exact h t (Fin.rev_lt_rev.mpr hik)
    · intro h t i k hik
      simpa only [Fin.rev_rev] using h t (Fin.rev_lt_rev.mpr hik)
  have hl : MeasurableSet {p : Obs j m a b × Block m a b | ∀ i t, wall p.1 t < p.2 i t} := by
    convert MeasurableSet.iInter hlo using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  have hu : MeasurableSet {p : Obs j m a b × Block m a b | ∀ i t, p.2 i t < upperWall p.1 t} := by
    convert MeasurableSet.iInter hhi using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact (hl.inter horder).inter hu

private noncomputable def literalKernel {j m : ℕ} {a b : ℝ} (hab : a < b) :
    Kernel (Obs j m a b) (Block m a b) :=
  normalizedSectionKernel (freeKernel hab) acceptance measurable_acceptance

private noncomputable def goodSet {j m : ℕ} {a b : ℝ} (hab : a < b) : Set (Obs j m a b) :=
  {o | 0 < freeKernel hab o (Prod.mk o ⁻¹' acceptance)}

private theorem measurable_goodSet {j m : ℕ} {a b : ℝ} (hab : a < b) :
    MeasurableSet (goodSet (j := j) (m := m) hab) :=
  measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left (κ := freeKernel hab) measurable_acceptance)

/-- The two-wall bridge kernel of Corwin–Hammond Definition 2.3 reads the
pins and adjacent walls from the exterior, with a fixed probability at zero acceptance. -/
private noncomputable def melonInteriorBlockKernel {j m : ℕ} {a b : ℝ} (hab : a < b) :
    Kernel (ExteriorPathSpace j m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)) := by
  classical
  exact Kernel.piecewise (measurable_goodSet hab) (literalKernel hab)
    (Kernel.deterministic (fun _ => 0) measurable_const)

/-- The kernel of Corwin–Hammond Definition 2.3 is a probability kernel. -/
private instance melonInteriorBlockKernel_markov {j m : ℕ} {a b : ℝ} (hab : a < b) :
    IsMarkovKernel (melonInteriorBlockKernel (j := j) (m := m) hab) := by
  classical
  refine ⟨fun o => ⟨?_⟩⟩
  rw [melonInteriorBlockKernel, Kernel.piecewise_apply]
  split_ifs with h
  · have hp : IsProbabilityMeasure (literalKernel hab o) := by
      change IsProbabilityMeasure (ProbabilityTheory.cond (freeKernel hab o)
        (Prod.mk o ⁻¹' acceptance))
      exact ProbabilityTheory.cond_isProbabilityMeasure (ne_of_gt h)
    exact measure_univ
  · exact measure_univ

private theorem literalKernel_apply {j m : ℕ} {a b : ℝ} (hab : a < b)
    (o : Obs j m a b) :
    literalKernel hab o = physicalInteriorBlockBridgeLaw hab (pinLeft o) (pinRight o)
      (wall o) (upperWall o) := by
  simp only [literalKernel, normalizedSectionKernel, Kernel.coe_mk, freeKernel_apply,
    acceptance, Set.preimage_ofPred_eq, physicalInteriorBlockBridgeLaw, ProbabilityTheory.cond]

private theorem observation_values {j m : ℕ} (hj : 0 < j) {a b : ℝ} (L : LineEnsemble) :
    pinLeft (exteriorPathObservation j m a b L) = (fun i => L (j + i.val) a) ∧
    pinRight (exteriorPathObservation j m a b L) = (fun i => L (j + i.val) b) ∧
    wall (exteriorPathObservation j m a b L) =
      (L (j + m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩ ∧
    upperWall (exteriorPathObservation j m a b L) =
      (L (j - 1)).comp ⟨Subtype.val, continuous_subtype_val⟩ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [upperWall, upperIndex, exteriorPathObservation, Nat.ne_of_gt hj]

/-- The two-wall kernel in Corwin–Hammond Definition 2.3 is measurable and
Markov, and agrees with the physical bridge law at every exterior observation
whose free bridge acceptance mass is positive. -/
theorem exists_melonInteriorBlockKernel (j m : ℕ) (hj : 0 < j) {a b : ℝ} (hab : a < b) :
    ∃ K : Kernel (ExteriorPathSpace j m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)),
      IsMarkovKernel K ∧ ∀ L : LineEnsemble,
        let G := Measure.pi fun i : Fin (m + 1) =>
          (brownianBridgeLaw hab (L (j + i.val) a) (L (j + i.val) b)
            (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
        let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
          ((∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
            ∀ i t, z i t < L (j - 1) t.val}
        0 < G A → K (exteriorPathObservation j m a b L) =
          physicalInteriorBlockBridgeLaw hab (fun i => L (j + i.val) a)
            (fun i => L (j + i.val) b)
            ((L (j + m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩)
            ((L (j - 1)).comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  classical
  refine ⟨melonInteriorBlockKernel hab, inferInstance, ?_⟩
  intro L
  dsimp only
  intro hp
  have hv := observation_values (m := m) hj (a := a) (b := b) L
  have hgood : exteriorPathObservation j m a b L ∈ goodSet hab := by
    change 0 < freeKernel hab (exteriorPathObservation j m a b L)
      (Prod.mk (exteriorPathObservation j m a b L) ⁻¹' acceptance)
    rw [freeKernel_apply, hv.1, hv.2.1]
    simpa only [acceptance, Set.preimage_ofPred_eq, hv.2.2.1, hv.2.2.2,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk] using hp
  rw [melonInteriorBlockKernel, Kernel.piecewise_apply, ite_eq_left hgood, literalKernel_apply,
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-- The actual strictly ordered sample block lies in the strict two-wall
acceptance event, so the free bridge acceptance has positive mass. This is
the tube argument of Corwin–Hammond Lemma 3.9 and Corollary 2.10, with the
sample's own row restrictions as the tube center. -/
private theorem actual_interiorBlock_acceptance_pos {j m : ℕ} {a b : ℝ}
    (hj : 0 < j) (hab : a < b) (L : LineEnsemble)
    (hL : ∀ t : ℝ, StrictAnti (fun i : ℕ => L i t)) :
    let G := Measure.pi fun i : Fin (m + 1) =>
      (brownianBridgeLaw hab (L (j + i.val) a) (L (j + i.val) b)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      ((∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
        ∀ i t, z i t < L (j - 1) t.val}
    0 < G A := by
  let x : Fin (m + 1) → ℝ := fun i => L (j + i.val) a
  let y : Fin (m + 1) → ℝ := fun i => L (j + i.val) b
  let lo : C(Set.Icc a b, ℝ) := (L (j + m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩
  let hi : C(Set.Icc a b, ℝ) := (L (j - 1)).comp ⟨Subtype.val, continuous_subtype_val⟩
  let z : Fin (m + 1) → C(Set.Icc a b, ℝ) := interiorRestriction j m a b L
  change 0 < (Measure.pi fun i : Fin (m + 1) =>
    (brownianBridgeLaw hab (x i) (y i) (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Set.Icc a b, ℝ)))
    {z' | ((∀ i t, lo t < z' i t) ∧ ∀ t, StrictAnti (fun i => z' i t)) ∧
      ∀ i t, z' i t < hi t}
  let X := fun i : Fin (m + 1) => x i.rev / Real.sqrt 2
  let Y := fun i : Fin (m + 1) => y i.rev / Real.sqrt 2
  let l : C(Set.Icc a b, ℝ) := (Real.sqrt 2)⁻¹ • lo
  let u : C(Set.Icc a b, ℝ) := (Real.sqrt 2)⁻¹ • hi
  let V : Fin (m + 1) → C(Set.Icc a b, ℝ) := fun i => (Real.sqrt 2)⁻¹ • z i.rev
  have hr : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have ha (i) : V i ⟨a, le_rfl, hab.le⟩ = X i := by
    simp [V, X, z, x, interiorRestriction, ContinuousMap.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  have hb (i) : V i ⟨b, hab.le, le_rfl⟩ = Y i := by
    simp [V, Y, z, y, interiorRestriction, ContinuousMap.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
  have hV : ((∀ i t, l t < V i t) ∧ ∀ t, StrictMono (fun i => V i t)) ∧
      ∀ i t, V i t < u t := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i t
      apply mul_lt_mul_of_pos_left _ hr
      exact hL t (by have := i.isLt; omega)
    · intro t i k hik
      apply mul_lt_mul_of_pos_left _ hr
      exact hL t (by have h := Fin.rev_lt_rev.mpr hik; omega)
    · intro i t
      apply mul_lt_mul_of_pos_left _ hr
      have hi' : j - 1 < j + i.rev.val := by omega
      exact hL t hi'
  have hpos := twoWall_bridge_product_pos hab X Y l u V ha hb hV
  -- The standard physical product uses only the clock change.
  let S : Block m a b → Block m 0 1 := fun w i => bridgeTimeChange hab (w i)
  have hS : Measurable S := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hab).measurable.comp (measurable_pi_apply i)
  let W (v : C(Set.Icc a b, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab v
  let B : Set (Block m 0 1) := {w | ((∀ i t, W lo t < w i t) ∧
    ∀ t, StrictMono (fun i => w i t)) ∧ ∀ i t, w i t < W hi t}
  have hB : MeasurableSet B := measurableSet_normalizedBridge_twoWall _ _
  have hp : 0 < (Measure.pi fun i : Fin (m + 1) =>
      unitBridgeKernel standardWienerPathLaw (⟨b-a, sub_pos.mpr hab⟩, (X i, Y i))) B := by
    rw [← physicalBridgeProduct_eq_unit hab X Y, Measure.map_apply hS hB]
    have hpre : S ⁻¹' B = {v | ((∀ i t, l t < v i t) ∧
        ∀ t, StrictMono (fun i => v i t)) ∧ ∀ i t, v i t < u t} := by
      ext v
      constructor
      · intro hv
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i t
          simpa [S, B, W, l, bridgeTimeChange, bridgeUnitTime_topBlockInverseClock] using
            hv.1.1 i (topBlockInverseClock hab t)
        · intro t
          simpa [S, B, bridgeTimeChange, bridgeUnitTime_topBlockInverseClock] using
            hv.1.2 (topBlockInverseClock hab t)
        · intro i t
          simpa [S, B, W, u, bridgeTimeChange, bridgeUnitTime_topBlockInverseClock] using
            hv.2 i (topBlockInverseClock hab t)
      · intro hv
        exact ⟨⟨fun i t => hv.1.1 i (bridgeUnitTime hab t),
          fun t => hv.1.2 (bridgeUnitTime hab t)⟩,
          fun i t => hv.2 i (bridgeUnitTime hab t)⟩
    rw [hpre]
    exact hpos
  -- The variance-two product uses reversal and height normalization as well.
  let T : Block m a b → Block m 0 1 := fun w i =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (w i.rev)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable.comp
      (measurable_pi_apply i.rev))
  rw [← map_physical_topBlock_free_to_unit hab x y, Measure.map_apply hT hB] at hp
  convert hp using 1
  congr 1
  ext w
  simpa only [B, W, T, Set.mem_preimage, Set.mem_ofPred_eq,
    ContinuousMap.smul_apply, smul_eq_mul] using
    (interiorBlock_physical_event_iff_unit hab lo hi w)

/-- The full exterior conditional law of an interior block in Corwin–Hammond
Proposition 3.7, obtained from the finite tests and exterior extension. -/
theorem melon_limit_interiorBlock_gibbs
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (j m : ℕ) (hj : 0 < j) {a b : ℝ} (hab : a < b) :
    ∃ K : Kernel (ExteriorPathSpace j m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ L ∂(P : Measure LineEnsemble),
        let G := Measure.pi fun i : Fin (m + 1) =>
          (brownianBridgeLaw hab (L (j + i.val) a) (L (j + i.val) b)
            (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
        let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
          ((∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
            ∀ i t, z i t < L (j - 1) t.val}
        0 < G A ∧ K (exteriorPathObservation j m a b L) = (G A)⁻¹ • G.restrict A) ∧
      (P : Measure LineEnsemble).map (fun L =>
        (exteriorPathObservation j m a b L, interiorRestriction j m a b L)) =
        ((P : Measure LineEnsemble).map (exteriorPathObservation j m a b)) ⊗ₘ K ∧
      condDistrib (interiorRestriction j m a b) (exteriorPathObservation j m a b)
        (P : Measure LineEnsemble) =ᵐ[(P : Measure LineEnsemble).map
          (exteriorPathObservation j m a b)] K := by
  classical
  obtain ⟨K, hK, hKapply⟩ := exists_melonInteriorBlockKernel j m hj hab
  let _ : IsMarkovKernel K := hK
  have hae : ∀ᵐ L ∂(P : Measure LineEnsemble),
      let G := Measure.pi fun i : Fin (m + 1) =>
        (brownianBridgeLaw hab (L (j + i.val) a) (L (j + i.val) b)
          (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
      let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
        ((∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
          ∀ i t, z i t < L (j - 1) t.val}
      0 < G A ∧ K (exteriorPathObservation j m a b L) =
        physicalInteriorBlockBridgeLaw hab (fun i => L (j + i.val) a)
          (fun i => L (j + i.val) b)
          ((L (j + m + 1)).comp ⟨Subtype.val, continuous_subtype_val⟩)
          ((L (j - 1)).comp ⟨Subtype.val, continuous_subtype_val⟩) := by
    filter_upwards [hstrict] with L hL
    exact ⟨actual_interiorBlock_acceptance_pos hj hab L hL,
      hKapply L (actual_interiorBlock_acceptance_pos hj hab L hL)⟩
  -- The checked weighted tests identify this kernel on the actual measure.
  have htests (F : Finset (ExteriorIndex j m a b)) (φ : (F → ℝ) →ᵇ ℝ)
      (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
      (∫ L, φ (finiteExteriorEvaluation j m a b F L) *
        f (interiorRestriction j m a b L) ∂(P : Measure LineEnsemble)) =
      ∫ L, φ (finiteExteriorEvaluation j m a b F L) *
        (∫ z, f z ∂K (exteriorPathObservation j m a b L)) ∂(P : Measure LineEnsemble) := by
    rw [melon_limit_interiorBlock_finite_tests Q hpad P hQ hstrict j m hj hab F φ f]
    apply integral_congr_ae
    filter_upwards [hae] with L hL
    rw [hL.2]
  -- Extend finite exterior tests to the full joint and conditional laws.
  have hjoint := exteriorPath_joint_and_condDistrib j m a b (P : Measure LineEnsemble) K htests
  refine ⟨K, hK, ?_, hjoint⟩
  filter_upwards [hae] with L hL
  exact ⟨hL.1, hL.2⟩

/-- The full exterior Gibbs law for every block, with an upper wall exactly
for interior blocks, by Corwin–Hammond Proposition 3.7. -/
theorem melon_limit_block_gibbs
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (j m : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ K : Kernel (ExteriorPathSpace j m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ L ∂(P : Measure LineEnsemble),
        let G := Measure.pi fun i : Fin (m + 1) =>
          (brownianBridgeLaw hab (L (j + i.val) a) (L (j + i.val) b)
            (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
        let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
          ((∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
            (0 < j → ∀ i t, z i t < L (j - 1) t.val)}
        0 < G A ∧ K (exteriorPathObservation j m a b L) = (G A)⁻¹ • G.restrict A) ∧
      (P : Measure LineEnsemble).map (fun L =>
        (exteriorPathObservation j m a b L, interiorRestriction j m a b L)) =
        ((P : Measure LineEnsemble).map (exteriorPathObservation j m a b)) ⊗ₘ K ∧
      condDistrib (interiorRestriction j m a b) (exteriorPathObservation j m a b)
        (P : Measure LineEnsemble) =ᵐ[(P : Measure LineEnsemble).map
          (exteriorPathObservation j m a b)] K := by
  -- At the top, the upper-wall condition is vacuous.
  cases j with
  | zero =>
    obtain ⟨K, hK, hae, hjoint, hcond⟩ := melon_limit_topBlock_gibbs Q hpad P hQ hstrict m hab
    refine ⟨K, hK, ?_, hjoint, hcond⟩
    filter_upwards [hae] with L hL
    simpa only [Nat.zero_add, Nat.lt_irrefl, false_implies, and_true] using hL
  | succ j =>
    -- Positive starting rank has the two adjacent walls.
    have hj : 0 < j + 1 := Nat.succ_pos j
    obtain ⟨K, hK, hae, hjoint, hcond⟩ :=
      melon_limit_interiorBlock_gibbs Q hpad P hQ hstrict (j + 1) m hj hab
    refine ⟨K, hK, ?_, hjoint, hcond⟩
    filter_upwards [hae] with L hL
    simpa only [hj, true_implies] using hL

end PathLaws.DL
