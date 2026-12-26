module

public import PathLaws.LastPassage.CHMelonTopBlockTestLimit
public import PathLaws.LastPassage.CHBridgeTwoWallLimit
public import PathLaws.LastPassage.CHBridgeTwoWallPositivity
public import PathLaws.LastPassage.RescaledMelonGibbsBoundaryKernel
public import PathLaws.LastPassage.RescaledBrownianMelon
public import Mathlib.Probability.Kernel.MeasurableIntegral
import PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! Weak convergence of interior-block tests. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- The interior side of the bounded-test passage in Corwin–Hammond
Proposition 3.7 converges for any selected block and finite exterior test.
This is the arbitrary-block analogue of `tendsto_topBlock_exterior_interior_test`. -/
theorem tendsto_interiorBlock_exterior_interior_test
    (Q : ℕ → ProbabilityMeasure LineEnsemble) (P : ProbabilityMeasure LineEnsemble)
    (hQ : Tendsto Q atTop (𝓝 P)) (j m : ℕ) (a b : ℝ)
    (F : Finset (ExteriorIndex j m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    (∀ n, Integrable (fun L => φ (fun p => L p.val.val.1 p.val.val.2) *
      f (interiorRestriction j m a b L)) (Q n : Measure LineEnsemble)) ∧
    Integrable (fun L => φ (fun p => L p.val.val.1 p.val.val.2) *
      f (interiorRestriction j m a b L)) (P : Measure LineEnsemble) ∧
    Tendsto (fun n => ∫ L, φ (fun p => L p.val.val.1 p.val.val.2) *
      f (interiorRestriction j m a b L) ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, φ (fun p => L p.val.val.1 p.val.val.2) *
        f (interiorRestriction j m a b L) ∂(P : Measure LineEnsemble))) := by
  -- Finite exterior evaluations and selected compact restrictions are continuous.
  let O : LineEnsemble → (F → ℝ) := fun L p => L p.val.val.1 p.val.val.2
  have hO : Continuous O := by
    apply continuous_pi
    intro p
    exact (continuous_eval_const _).comp (continuous_apply _)
  let Y : LineEnsemble → (Fin (m + 1) → C(Set.Icc a b, ℝ)) :=
    interiorRestriction j m a b
  have hY : Continuous Y := by
    apply continuous_pi
    intro i
    have hc := (ContinuousMap.continuous_precomp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))).comp
        (continuous_apply (j + i.val) : Continuous (fun L : LineEnsemble => L (j + i.val)))
    convert hc using 1
    funext L
    ext t
    simp [Y, interiorRestriction]
  let G := φ.compContinuous ⟨O, hO⟩ * f.compContinuous ⟨Y, hY⟩
  -- The bounded-continuous characterization applies to the product test.
  refine ⟨fun n => ?_, ?_, ?_⟩
  · exact G.integrable (μ := (Q n : Measure LineEnsemble))
  · exact G.integrable (μ := (P : Measure LineEnsemble))
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ G


/-- The strict physical two-wall event is the preimage of the increasing
unit-clock event under height normalization and row reversal. This extends
`topBlock_physical_event_iff_unit` by the upper wall in Corwin–Hammond
Definition 2.3. -/
theorem interiorBlock_physical_event_iff_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (lo hi : C(Set.Icc a b, ℝ)) (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) :
    (((∀ i t, lo t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
      ∀ i t, z i t < hi t) ↔
      (((∀ (i : Fin (m + 1)) u, (Real.sqrt 2)⁻¹ * bridgeTimeChange hab lo u <
          (Real.sqrt 2)⁻¹ * bridgeTimeChange hab (z i.rev) u) ∧
        ∀ u, StrictMono (fun i : Fin (m + 1) => (Real.sqrt 2)⁻¹ * bridgeTimeChange hab (z i.rev) u)) ∧
        ∀ (i : Fin (m + 1)) u, (Real.sqrt 2)⁻¹ * bridgeTimeChange hab (z i.rev) u <
          (Real.sqrt 2)⁻¹ * bridgeTimeChange hab hi u) := by
  have hr : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have hbase := topBlock_physical_event_iff_unit hab lo z
  have honto : Function.Surjective (bridgeUnitTime hab) := by
    intro t
    exact ⟨topBlockInverseClock hab t, bridgeUnitTime_topBlockInverseClock hab t⟩
  constructor
  · rintro ⟨hlower, hupper⟩
    refine ⟨hbase.mp hlower, ?_⟩
    intro i u
    exact mul_lt_mul_of_pos_left (hupper i.rev (bridgeUnitTime hab u)) hr
  · rintro ⟨hlower, hupper⟩
    refine ⟨hbase.mpr hlower, ?_⟩
    intro i t
    obtain ⟨u, rfl⟩ := honto t
    have h := hupper i.rev u
    simpa only [Fin.rev_rev, bridgeTimeChange, ContinuousMap.comp_apply] using
      (mul_lt_mul_iff_right₀ hr).mp h

/-- The literal variance-two product conditioned between both walls maps to
its normalized unit-clock restriction, preserving the acceptance mass. The
free product transport is `map_physical_topBlock_free_to_unit`; the event is
that of Corwin–Hammond Definition 2.3. -/
theorem map_physical_interiorBlock_normalized_to_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (lo hi : C(Set.Icc a b, ℝ)) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      ((∀ i t, lo t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
        ∀ i t, z i t < hi t}
    let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
      (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ((∀ i u, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab lo) u < z i u) ∧
        ∀ u, StrictMono (fun i => z i u)) ∧
        ∀ i u, z i u < ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab hi) u}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (((G A)⁻¹ • G.restrict A).map T) = (H B)⁻¹ • H.restrict B := by
  intro G A T B H
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hB : MeasurableSet B := measurableSet_normalizedBridge_twoWall _ _
  have hA : A = T ⁻¹' B := by
    ext z
    simpa only [A, B, T, Set.mem_ofPred_eq, Set.mem_preimage,
      ContinuousMap.smul_apply, smul_eq_mul] using
      (interiorBlock_physical_event_iff_unit hab lo hi z)
  have hG : G.map T = H := map_physical_topBlock_free_to_unit hab x y
  -- Push the normalized restriction through the measurable event preimage.
  simpa only [ProbabilityTheory.cond, hA, hG] using
    (map_cond_preimage G T hT B hB)

/-- A bounded physical test equals its inverse-clock test under the transported
two-wall restriction. This Lean change of variables uses
`map_physical_interiorBlock_normalized_to_unit` and `topBlock_restore_physical`. -/
theorem physical_interiorBlock_test_eq_unit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (lo hi : C(Set.Icc a b, ℝ))
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      ((∀ i t, lo t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
        ∀ i t, z i t < hi t}
    let B := {z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ) |
      ((∀ i u, ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab lo) u < z i u) ∧
        ∀ u, StrictMono (fun i => z i u)) ∧
        ∀ i u, z i u < ((Real.sqrt 2)⁻¹ • bridgeTimeChange hab hi) u}
    let H := Measure.pi fun i => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))
    (∫ z, f z ∂((G A)⁻¹ • G.restrict A)) =
      ∫ z, f (fun i => Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab))
        ∂((H B)⁻¹ • H.restrict B) := by
  intro G A B H
  let T := fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) (i : Fin (m + 1)) =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
  let S := fun (z : Fin (m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (i : Fin (m + 1)) =>
    Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  have hS : Continuous S := by
    apply continuous_pi
    intro i
    exact ((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).comp
      (continuous_apply i.rev : Continuous (fun z : Fin (m + 1) →
        C(Set.Icc (0 : ℝ) 1, ℝ) => z i.rev))).const_smul (Real.sqrt 2)
  have hST (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) : S (T z) = z :=
    topBlock_restore_physical hab z
  have hm : ((G A)⁻¹ • G.restrict A).map T = (H B)⁻¹ • H.restrict B :=
    map_physical_interiorBlock_normalized_to_unit hab x y lo hi
  -- Change variables in the conditioned law and restore the physical paths.
  rw [← hm]
  change (∫ z, f z ∂((G A)⁻¹ • G.restrict A)) =
    ∫ z, (f ∘ S) z ∂(((G A)⁻¹ • G.restrict A).map T)
  rw [integral_map hT.aemeasurable (f.continuous.comp hS).aestronglyMeasurable]
  simp only [Function.comp_apply, hST]

private abbrev UnitPath := C(Set.Icc (0 : ℝ) 1, ℝ)
private abbrev UnitBlock (n : ℕ) := Fin n → UnitPath

private def unitEvent (n : ℕ) (lo hi : UnitPath) : Set (UnitBlock n) :=
  {z | ((∀ i t, lo t < z i t) ∧ ∀ t, StrictMono (fun i => z i t)) ∧
    ∀ i t, z i t < hi t}

private noncomputable def unitProduct {n : ℕ} (d : {l : ℝ // 0 < l})
    (x y : Fin n → ℝ) : Measure (UnitBlock n) :=
  Measure.pi fun i => unitBridgeKernel standardWienerPathLaw (d, (x i, y i))

private noncomputable def unitConditioned {n : ℕ} (d : {l : ℝ // 0 < l})
    (x y : Fin n → ℝ) (lo hi : UnitPath) : Measure (UnitBlock n) :=
  ProbabilityTheory.cond (unitProduct d x y) (unitEvent n lo hi)

private noncomputable def wienerProduct (n : ℕ) : Measure (Fin n → NonnegativePath) :=
  Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)

private noncomputable def coupledBridge {n : ℕ} (x y : Fin n → ℝ) (c : ℝ)
    (w : Fin n → NonnegativePath) : UnitBlock n :=
  fun i => normalizedBridgePath (x i) (y i) c (w i)

private theorem unitProduct_eq_map {n : ℕ} (d : {l : ℝ≥0 // 0 < l})
    (x y : Fin n → ℝ) :
    let d' : {l : ℝ // 0 < l} := ⟨d.1, by exact_mod_cast d.2⟩
    unitProduct d' x y = (wienerProduct n).map (coupledBridge x y (Real.sqrt d.1)) := by
  intro d'
  -- Both product identities use the same physical bridge law and affine clock.
  have ha := rescaledMelon_affineBridgeProduct_eq_unit d 0 x y
  have hb := map_physicalBridge_product_eq_normalized d.1 d.2 0 x y
  exact ha.symm.trans hb

private theorem unit_numerator_eq {n : ℕ} (d : {l : ℝ≥0 // 0 < l})
    (x y : Fin n → ℝ) (lo hi : UnitPath) (f : UnitBlock n → ℝ) (hf : Continuous f) :
    let d' : {l : ℝ // 0 < l} := ⟨d.1, by exact_mod_cast d.2⟩
    (∫ w, (unitEvent n lo hi).indicator f (coupledBridge x y (Real.sqrt d.1) w)
      ∂wienerProduct n) = ∫ z in unitEvent n lo hi, f z ∂unitProduct d' x y := by
  intro d'
  let R : (Fin n → NonnegativePath) → UnitBlock n := coupledBridge x y (Real.sqrt d.1)
  let A : Set (UnitBlock n) := unitEvent n lo hi
  let μ : Measure (Fin n → NonnegativePath) := wienerProduct n
  let H : Measure (UnitBlock n) := unitProduct d' x y
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_normalizedBridgePath (x i) (y i) (Real.sqrt d.1)).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_normalizedBridge_twoWall lo hi
  have hmap : H = μ.map R := unitProduct_eq_map d x y
  -- Pull the indicator back to the fixed product of Wiener measures.
  change (∫ w, A.indicator f (R w) ∂μ) = ∫ z in A, f z ∂H
  rw [← integral_map_of_stronglyMeasurable hR (hf.stronglyMeasurable.indicator hA),
    ← hmap, integral_indicator hA]

/-- Weighted-test form of the first-acceptance step in Corwin–Hammond
Proposition 3.7. The stability input is Corollary 2.9. On the same noise space,
take the limits for the weighted test and the constant-one test, then divide
by the positive limiting acceptance mass. -/
private theorem unit_test_limit {n : ℕ} (d : {l : ℝ≥0 // 0 < l})
    (x y : Fin n → ℝ) (lo hi : UnitPath)
    (xs ys : ℕ → Fin n → ℝ) (ls us : ℕ → UnitPath)
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hl : Tendsto ls atTop (𝓝 lo)) (hu : Tendsto us atTop (𝓝 hi))
    (hxo : StrictMono x) (hyo : StrictMono y)
    (hxl : ∀ i, lo ⟨0, by norm_num⟩ < x i) (hyl : ∀ i, lo ⟨1, by norm_num⟩ < y i)
    (hxu : ∀ i, x i < hi ⟨0, by norm_num⟩) (hyu : ∀ i, y i < hi ⟨1, by norm_num⟩)
    (f : UnitBlock n →ᵇ ℝ) :
    let d' : {l : ℝ // 0 < l} := ⟨d.1, by exact_mod_cast d.2⟩
    0 < unitProduct d' x y (unitEvent n lo hi) →
    Tendsto (fun k => ∫ z, f z ∂unitConditioned d' (xs k) (ys k) (ls k) (us k))
      atTop (𝓝 (∫ z, f z ∂unitConditioned d' x y lo hi)) := by
  intro d' hp
  let c : ℝ := Real.sqrt d.1
  have hc : 0 < c := Real.sqrt_pos.2 (by exact_mod_cast d.2)
  -- The test numerator and the acceptance numerator converge on the same noise space.
  have hlim (g : UnitBlock n → ℝ) (hg : Continuous g) (M : ℝ) (hM : ∀ z, ‖g z‖ ≤ M) :
      Tendsto (fun k => ∫ z in unitEvent n (ls k) (us k), g z ∂unitProduct d' (xs k) (ys k))
        atTop (𝓝 (∫ z in unitEvent n lo hi, g z ∂unitProduct d' x y)) := by
    have h : Tendsto (fun k => ∫ w, (unitEvent n (ls k) (us k)).indicator g
        (coupledBridge (xs k) (ys k) c w) ∂wienerProduct n) atTop
        (𝓝 (∫ w, (unitEvent n lo hi).indicator g (coupledBridge x y c w) ∂wienerProduct n)) :=
      (tendsto_normalizedBridge_twoWall_numerator x y lo hi c xs ys ls us (fun _ => c)
        hx hy hl hu tendsto_const_nhds hc hxo hyo hxl hyl hxu hyu g hg M hM).2.2
    have hn (k : ℕ) := unit_numerator_eq d (xs k) (ys k) (ls k) (us k) g hg
    have h0 := unit_numerator_eq d x y lo hi g hg
    rw [h0] at h
    exact h.congr (fun k => hn k)
  have hn := hlim f f.continuous ‖f‖ f.norm_coe_le_norm
  have hd := hlim (fun _ => 1) continuous_const 1 (by simp)
  have hfinite : unitProduct d' x y (unitEvent n lo hi) ≠ ⊤ := by
    let : IsProbabilityMeasure (unitProduct d' x y) := by unfold unitProduct; infer_instance
    exact measure_ne_top _ _
  have hp' : 0 < (unitProduct d' x y (unitEvent n lo hi)).toReal :=
    ENNReal.toReal_pos hp.ne' hfinite
  -- Divide by acceptance and identify the quotient with the normalized restriction.
  have he (v w : Fin n → ℝ) (l u : UnitPath) :
      (∫ z, f z ∂unitConditioned d' v w l u) =
      (∫ z in unitEvent n l u, f z ∂unitProduct d' v w) /
        (unitProduct d' v w (unitEvent n l u)).toReal := by
    simp only [unitConditioned, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, div_eq_mul_inv]
    exact mul_comm _ _
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hd
  rw [he]
  exact (hn.div hd hp'.ne').congr (fun k => (he (xs k) (ys k) (ls k) (us k)).symm)

/-- The variance-two bridge product conditioned on both neighboring walls
and strict row order, as in Corwin–Hammond Definition 2.3. -/
noncomputable def physicalInteriorBlockBridgeLaw {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (lo hi : C(Set.Icc a b, ℝ)) :
    Measure (Fin (m + 1) → C(Set.Icc a b, ℝ)) :=
  ProbabilityTheory.cond
    (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ)))
    {z | ((∀ i t, lo t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧ ∀ i t, z i t < hi t}

private noncomputable def normalizePins {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ := fun i => v i.rev / Real.sqrt 2

private noncomputable def normalizeWall {a b : ℝ} (hab : a < b)
    (w : C(Set.Icc a b, ℝ)) : UnitPath := (Real.sqrt 2)⁻¹ • bridgeTimeChange hab w

private noncomputable def restoreBlock {m : ℕ} {a b : ℝ} (hab : a < b) (z : UnitBlock (m + 1)) :
    Fin (m + 1) → C(Set.Icc a b, ℝ) :=
  fun i => Real.sqrt 2 • (z i.rev).comp (topBlockInverseClock hab)

private theorem continuous_normalizePins (m : ℕ) :
    Continuous (normalizePins (m := m)) :=
  continuous_pi fun i => (continuous_apply i.rev).div_const _

private theorem continuous_normalizeWall {a b : ℝ} (hab : a < b) :
    Continuous (normalizeWall hab) :=
  (continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹

private theorem continuous_restoreBlock {m : ℕ} {a b : ℝ} (hab : a < b) :
    Continuous (restoreBlock (m := m) hab) :=
  continuous_pi fun i =>
    ((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).comp
      (continuous_apply i.rev : Continuous (fun z : UnitBlock (m + 1) => z i.rev))).const_smul
        (Real.sqrt 2)

private theorem physical_test_eq {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (lo hi : C(Set.Icc a b, ℝ))
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    (∫ z, f z ∂physicalInteriorBlockBridgeLaw hab x y lo hi) =
    ∫ z, f (restoreBlock hab z) ∂unitConditioned ⟨b - a, sub_pos.mpr hab⟩
      (normalizePins x) (normalizePins y) (normalizeWall hab lo) (normalizeWall hab hi) :=
  physical_interiorBlock_test_eq_unit hab x y lo hi f

/-- Corwin–Hammond Lemma 3.9 and Corollary 2.10 supply the tube argument
for positive limiting mass. The Lean clock and height transport turns the
normalized test limit into the physical two-wall expectation limit. -/
private theorem physical_test_limit {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (lo hi : C(Set.Icc a b, ℝ))
    (xs ys : ℕ → Fin (m + 1) → ℝ) (ls us : ℕ → C(Set.Icc a b, ℝ))
    (hx : Tendsto xs atTop (𝓝 x)) (hy : Tendsto ys atTop (𝓝 y))
    (hl : Tendsto ls atTop (𝓝 lo)) (hu : Tendsto us atTop (𝓝 hi))
    (z : Fin (m + 1) → C(Set.Icc a b, ℝ))
    (hzx : ∀ i, z i ⟨a, le_rfl, hab.le⟩ = x i)
    (hzy : ∀ i, z i ⟨b, hab.le, le_rfl⟩ = y i)
    (hz : ((∀ i t, lo t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
      ∀ i t, z i t < hi t)
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    Tendsto (fun k => ∫ v, f v ∂physicalInteriorBlockBridgeLaw hab (xs k) (ys k) (ls k) (us k))
      atTop (𝓝 (∫ v, f v ∂physicalInteriorBlockBridgeLaw hab x y lo hi)) := by
  let X := normalizePins (m := m)
  let W := normalizeWall hab
  let d : {l : ℝ≥0 // 0 < l} := ⟨⟨b - a, sub_nonneg.mpr hab.le⟩, by
    exact_mod_cast sub_pos.mpr hab⟩
  let d' : {l : ℝ // 0 < l} := ⟨b - a, sub_pos.mpr hab⟩
  let V : Fin (m + 1) → C(Set.Icc a b, ℝ) := fun i => (Real.sqrt 2)⁻¹ • z i.rev
  let l : C(Set.Icc a b, ℝ) := (Real.sqrt 2)⁻¹ • lo
  let u : C(Set.Icc a b, ℝ) := (Real.sqrt 2)⁻¹ • hi
  have hr : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have ha (i) : V i ⟨a, le_rfl, hab.le⟩ = X x i := by
    simp only [V, X, normalizePins, ContinuousMap.smul_apply, smul_eq_mul, hzx, div_eq_inv_mul]
  have hb (i) : V i ⟨b, hab.le, le_rfl⟩ = X y i := by
    simp only [V, X, normalizePins, ContinuousMap.smul_apply, smul_eq_mul, hzy, div_eq_inv_mul]
  have hV : ((∀ i t, l t < V i t) ∧ ∀ t, StrictMono (fun i => V i t)) ∧
      ∀ i t, V i t < u t :=
    ⟨⟨fun i t => mul_lt_mul_of_pos_left (hz.1.1 i.rev t) hr,
      fun t _ _ hij => mul_lt_mul_of_pos_left (hz.1.2 t (Fin.rev_lt_rev.mpr hij)) hr⟩,
      fun i t => mul_lt_mul_of_pos_left (hz.2 i.rev t) hr⟩
  -- The actual limiting block supplies a strictly admissible tube between the two walls.
  have hsupport := twoWall_bridge_product_pos hab (X x) (X y) l u V ha hb hV
  let G : Measure (Fin (m + 1) → C(Set.Icc a b, ℝ)) := Measure.pi fun i =>
    (brownianBridgeLaw hab (X x i) (X y i) standardWienerPathLaw : Measure C(Set.Icc a b, ℝ))
  let T : (Fin (m + 1) → C(Set.Icc a b, ℝ)) → UnitBlock (m + 1) :=
    fun v i => bridgeTimeChange hab (v i)
  have hT : Measurable T := Measurable.of_eval fun i =>
    (continuous_bridgeTimeChange hab).measurable.comp (measurable_pi_apply i)
  have hmap : G.map T = unitProduct d' (X x) (X y) := physicalBridgeProduct_eq_unit hab _ _
  have hp : 0 < unitProduct d' (X x) (X y) (unitEvent (m + 1) (W lo) (W hi)) := by
    have hE : MeasurableSet (unitEvent (m + 1) (W lo) (W hi)) :=
      measurableSet_normalizedBridge_twoWall (W lo) (W hi)
    rw [← hmap, Measure.map_apply hT hE]
    refine hsupport.trans_le (measure_mono ?_)
    intro v hv
    change ((∀ i t, l t < v i t) ∧ ∀ t, StrictMono (fun i => v i t)) ∧
      ∀ i t, v i t < u t at hv
    exact ⟨⟨fun i t => hv.1.1 i (bridgeUnitTime hab t),
      fun t => hv.1.2 (bridgeUnitTime hab t)⟩,
      fun i t => hv.2 i (bridgeUnitTime hab t)⟩
  have hwallA (w : C(Set.Icc a b, ℝ)) :
      W w ⟨0, by norm_num⟩ = (Real.sqrt 2)⁻¹ * w ⟨a, le_rfl, hab.le⟩ := by
    simp [W, normalizeWall, bridgeTimeChange, bridgeUnitTime]
  have hwallB (w : C(Set.Icc a b, ℝ)) :
      W w ⟨1, by norm_num⟩ = (Real.sqrt 2)⁻¹ * w ⟨b, hab.le, le_rfl⟩ := by
    simp [W, normalizeWall, bridgeTimeChange, bridgeUnitTime]
  have hxo : StrictMono (X x) := by rw [← funext ha]; exact hV.1.2 _
  have hyo : StrictMono (X y) := by rw [← funext hb]; exact hV.1.2 _
  have hxl (i) : W lo ⟨0, by norm_num⟩ < X x i := by
    rw [hwallA, ← ha]; exact hV.1.1 i _
  have hyl (i) : W lo ⟨1, by norm_num⟩ < X y i := by
    rw [hwallB, ← hb]; exact hV.1.1 i _
  have hxu (i) : X x i < W hi ⟨0, by norm_num⟩ := by
    rw [hwallA, ← ha]; exact hV.2 i _
  have hyu (i) : X y i < W hi ⟨1, by norm_num⟩ := by
    rw [hwallB, ← hb]; exact hV.2 i _
  let g := f.compContinuous ⟨restoreBlock hab, continuous_restoreBlock hab⟩
  -- The fixed-clock normalized expectation converges, then the inverse clock restores the test.
  have hk := unit_test_limit d (X x) (X y) (W lo) (W hi)
    (X ∘ xs) (X ∘ ys) (W ∘ ls) (W ∘ us)
    ((continuous_normalizePins m).continuousAt.tendsto.comp hx)
    ((continuous_normalizePins m).continuousAt.tendsto.comp hy)
    ((continuous_normalizeWall hab).continuousAt.tendsto.comp hl)
    ((continuous_normalizeWall hab).continuousAt.tendsto.comp hu)
    hxo hyo hxl hyl hxu hyu g hp
  have hn (k : ℕ) := physical_test_eq hab (xs k) (ys k) (ls k) (us k) f
  have h0 := physical_test_eq hab x y lo hi f
  rw [h0]
  exact hk.congr (fun k => (hn k).symm)

private abbrev TwoWallParams (n : ℕ) :=
  ({l : ℝ // 0 < l} × ((Fin n → ℝ) × (Fin n → ℝ))) × (UnitPath × UnitPath)

private def jointUnitEvent (n : ℕ) : Set (TwoWallParams n × UnitBlock n) :=
  {p | p.2 ∈ unitEvent n p.1.2.1 p.1.2.2}

private theorem measurableSet_jointUnitEvent (n : ℕ) : MeasurableSet (jointUnitEvent n) := by
  have hLower := (measurableSet_joint_normalizedBridge_avoiding n).preimage
    (measurable_fst.snd.fst.prodMk measurable_snd :
      Measurable (fun p : TwoWallParams n × UnitBlock n => (p.1.2.1, p.2)))
  have hOpen : IsOpen {g : UnitPath | ∀ t, 0 < g t} := by
    simpa [Set.range_subset_iff] using
      (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) 1)
        (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi))
  -- The upper wall minus each row must take values in the open positive half-line.
  have hUpper (i : Fin n) : MeasurableSet {p : TwoWallParams n × UnitBlock n |
      ∀ t, p.2 i t < p.1.2.2 t} := by
    have hm : Measurable (fun p : TwoWallParams n × UnitBlock n => p.1.2.2 - p.2 i) :=
      measurable_fst.snd.snd.sub ((measurable_pi_apply i).comp measurable_snd)
    simpa only [Set.preimage_ofPred_eq, ContinuousMap.sub_apply, sub_pos] using
      hOpen.measurableSet.preimage hm
  have hEq : {p : TwoWallParams n × UnitBlock n | ∀ i t, p.2 i t < p.1.2.2 t} =
      ⋂ i : Fin n, {p : TwoWallParams n × UnitBlock n | ∀ t, p.2 i t < p.1.2.2 t} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  have hU : MeasurableSet {p : TwoWallParams n × UnitBlock n |
      ∀ i t, p.2 i t < p.1.2.2 t} := hEq.symm ▸ MeasurableSet.iInter hUpper
  exact hLower.inter hU

private noncomputable def twoWallKernel (n : ℕ) : Kernel (TwoWallParams n) (UnitBlock n) :=
  normalizedSectionKernel ((rescaledMelonFreeBridgeKernel n).comap Prod.fst measurable_fst)
    (jointUnitEvent n) (measurableSet_jointUnitEvent n)

private theorem twoWallKernel_apply {n : ℕ} (p : TwoWallParams n) :
    twoWallKernel n p = unitConditioned p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  simp only [twoWallKernel, normalizedSectionKernel, Kernel.coe_mk, Kernel.comap_apply,
    rescaledMelonFreeBridgeKernel_apply, jointUnitEvent, unitConditioned, unitProduct,
    ProbabilityTheory.cond, Set.preimage_ofPred_eq]
  rfl

private theorem physical_test_measurable {m : ℕ} {a b : ℝ} (hab : a < b)
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    Measurable (fun p : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ×
      (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)) =>
      ∫ z, f z ∂physicalInteriorBlockBridgeLaw hab p.1.1 p.1.2 p.2.1 p.2.2) := by
  let params : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ×
      (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)) → TwoWallParams (m + 1) :=
    fun p => ((⟨b - a, sub_pos.mpr hab⟩, (normalizePins p.1.1, normalizePins p.1.2)),
      (normalizeWall hab p.2.1, normalizeWall hab p.2.2))
  have hX := (continuous_normalizePins m).measurable
  have hW := (continuous_normalizeWall hab).measurable
  have hp : Measurable params := (measurable_const.prodMk
    ((hX.comp measurable_fst.fst).prodMk (hX.comp measurable_fst.snd))).prodMk
      ((hW.comp measurable_snd.fst).prodMk (hW.comp measurable_snd.snd))
  -- Measurability of the normalized section kernel gives measurability of its test.
  have hm : Measurable (fun p => ∫ z, f (restoreBlock hab z) ∂twoWallKernel (m + 1) p) :=
    ((f.continuous.comp (continuous_restoreBlock hab)).stronglyMeasurable.integral_kernel).measurable
  convert hm.comp hp using 1
  funext p
  rw [Function.comp_apply, twoWallKernel_apply]
  exact physical_test_eq hab p.1.1 p.1.2 p.2.1 p.2.2 f
private theorem physical_test_integrable_bound {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (lo hi : C(Set.Icc a b, ℝ))
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    Integrable f (physicalInteriorBlockBridgeLaw hab x y lo hi) ∧
      ‖∫ z, f z ∂physicalInteriorBlockBridgeLaw hab x y lo hi‖ ≤ ‖f‖ := by
  -- The literal normalized restriction has mass at most one, even at zero acceptance.
  have hmass : physicalInteriorBlockBridgeLaw hab x y lo hi Set.univ ≤ 1 := by
    change (ProbabilityTheory.cond _ _) Set.univ ≤ 1
    exact MeasureTheory.prob_le_one
  let : IsFiniteMeasure (physicalInteriorBlockBridgeLaw hab x y lo hi) :=
    ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  refine ⟨f.integrable (μ := physicalInteriorBlockBridgeLaw hab x y lo hi), (norm_integral_le_of_norm_le_const (μ := physicalInteriorBlockBridgeLaw hab x y lo hi) (f := fun z => f z)
    (ae_of_all _ f.norm_coe_le_norm)).trans ?_⟩
  have hreal : (physicalInteriorBlockBridgeLaw hab x y lo hi).real Set.univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hmass
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hreal (norm_nonneg f)


private theorem weighted_limit_of_pointwise
    (Q : ℕ → ProbabilityMeasure LineEnsemble) (P : ProbabilityMeasure LineEnsemble)
    (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ, StrictAnti (fun i : ℕ => L i t))
    (J : LineEnsemble → ℝ) (hJ : Measurable J) (B : ℝ) (hb : ∀ L, ‖J L‖ ≤ B)
    (hpointwise : ∀ u : ℕ → LineEnsemble,
      Tendsto (fun n => u (n + 1)) atTop (𝓝 (u 0)) →
      (∀ t : ℝ, StrictAnti (fun i : ℕ => u 0 i t)) →
      Tendsto (fun n => J (u (n + 1))) atTop (𝓝 (J (u 0)))) :
    Tendsto (fun n => ∫ L, J L ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, J L ∂(P : Measure LineEnsemble))) := by
  obtain ⟨μ, hμ, hPmap, hQmap, hae⟩ := exists_topBlock_ordered_representation Q P hQ hstrict
  have hpoint : ∀ᵐ u ∂μ, Tendsto (fun n => J (u (n + 1))) atTop (𝓝 (J (u 0))) := by
    filter_upwards [hae] with u hu
    exact hpointwise u hu.1 hu.2
  -- The product of the sup norms dominates on the common probability space.
  have hdom : Tendsto (fun n => ∫ u, J (u (n + 1)) ∂μ) atTop (𝓝 (∫ u, J (u 0) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hJ.comp (measurable_pi_apply (n + 1))).aestronglyMeasurable)
      (integrable_const _) (fun _ => ae_of_all _ fun u => hb _) hpoint
  have hread (k : ℕ) : (∫ u, J (u k) ∂μ) = ∫ L, J L ∂μ.map (fun u => u k) :=
    (integral_map (measurable_pi_apply k).aemeasurable hJ.aestronglyMeasurable).symm
  simpa only [hread, hQmap, hPmap] using hdom

/-- Corwin–Hammond Proposition 3.7 passes eventual finite interior-block Gibbs
test identities to the ordered weak limit of the padded melon laws. Equation
(17) gives the eventual finite input. Both
expectations converge and both neighboring walls enter the bridge law. -/
theorem rescaledMelon_interiorBlock_test_limit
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
    let e := fun (L : LineEnsemble) => φ (fun p => L p.val.val.1 p.val.val.2)
    let x := fun (L : LineEnsemble) (i : Fin (m + 1)) => L (j + i.val) a
    let y := fun (L : LineEnsemble) (i : Fin (m + 1)) => L (j + i.val) b
    let lo := fun (L : LineEnsemble) =>
      (L (j + m + 1)).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))
    let hi := fun (L : LineEnsemble) =>
      (L (j - 1)).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))
    let K := fun L => physicalInteriorBlockBridgeLaw hab (x L) (y L) (lo L) (hi L)
    let H := fun L => e L * f (interiorRestriction j m a b L)
    let J := fun L => e L * ∫ z, f z ∂K L
    (∀ L, Integrable f (K L)) ∧
    (∀ n, Integrable H (Q n : Measure LineEnsemble) ∧ Integrable J (Q n : Measure LineEnsemble)) ∧
    Integrable H (P : Measure LineEnsemble) ∧ Integrable J (P : Measure LineEnsemble) ∧
    Tendsto (fun n => ∫ L, H L ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, H L ∂(P : Measure LineEnsemble))) ∧
    Tendsto (fun n => ∫ L, J L ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, J L ∂(P : Measure LineEnsemble))) ∧
    ((∀ᶠ n in atTop, ∫ L, H L ∂(Q n : Measure LineEnsemble) =
      ∫ L, J L ∂(Q n : Measure LineEnsemble)) →
      ∫ L, H L ∂(P : Measure LineEnsemble) = ∫ L, J L ∂(P : Measure LineEnsemble)) := by
  intro e x y lo hi K H J
  -- The interior side is a bounded continuous test of the original path law.
  obtain ⟨hHn, hHP, hleft⟩ :=
    tendsto_interiorBlock_exterior_interior_test Q P hQ j m a b F φ f
  have he : Continuous e := φ.continuous.comp (continuous_pi fun p =>
    (continuous_eval_const p.val.val.2).comp (continuous_apply p.val.val.1))
  have hx : Continuous x := continuous_pi fun i =>
    (continuous_eval_const a).comp (continuous_apply (j + i.val))
  have hy : Continuous y := continuous_pi fun i =>
    (continuous_eval_const b).comp (continuous_apply (j + i.val))
  have hlo : Continuous lo :=
    (ContinuousMap.continuous_precomp _).comp (continuous_apply (j + m + 1))
  have hhi : Continuous hi := (ContinuousMap.continuous_precomp _).comp (continuous_apply (j - 1))
  have hK (L : LineEnsemble) := physical_test_integrable_bound hab (x L) (y L) (lo L) (hi L) f
  have hparams : Measurable (fun L : LineEnsemble => ((x L, y L), (lo L, hi L))) :=
    ((hx.prodMk hy).prodMk (hlo.prodMk hhi)).measurable
  let p := fun L : LineEnsemble => ((x L, y L), (lo L, hi L))
  let g := fun q : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ×
      (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)) =>
    ∫ z, f z ∂physicalInteriorBlockBridgeLaw hab q.1.1 q.1.2 q.2.1 q.2.2
  have hg : Measurable g := physical_test_measurable hab f
  have ht : Measurable (g ∘ p) := hg.comp hparams
  have hJ : Measurable J := by
    change Measurable (fun L => e L * (g ∘ p) L)
    exact he.measurable.mul ht
  have hb (L : LineEnsemble) : ‖J L‖ ≤ ‖φ‖ * ‖f‖ := by
    change ‖e L * (∫ z, f z ∂K L)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (hK L).2 (norm_nonneg _) (norm_nonneg _)
  have hiJ (M : Measure LineEnsemble) [IsFiniteMeasure M] : Integrable J M :=
    (integrable_const (‖φ‖ * ‖f‖)).mono' hJ.aestronglyMeasurable (ae_of_all _ hb)
  -- The actual limiting block witnesses strict admissibility on the common representation.
  have hright := weighted_limit_of_pointwise Q P hQ hstrict J hJ _ hb (by
    intro u hu ho
    let z := interiorRestriction j m a b (u 0)
    have hz : ((∀ i t, lo (u 0) t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)) ∧
        ∀ i t, z i t < hi (u 0) t :=
      ⟨⟨fun i t => ho t (by have := i.isLt; omega),
        fun t _ _ hij => ho t (Nat.add_lt_add_left hij _)⟩, fun i t => ho t (by omega)⟩
    have hk := physical_test_limit hab (x (u 0)) (y (u 0)) (lo (u 0)) (hi (u 0))
      (fun n => x (u (n + 1))) (fun n => y (u (n + 1)))
      (fun n => lo (u (n + 1))) (fun n => hi (u (n + 1)))
      (hx.continuousAt.tendsto.comp hu) (hy.continuousAt.tendsto.comp hu)
      (hlo.continuousAt.tendsto.comp hu) (hhi.continuousAt.tendsto.comp hu)
      z (fun _ => rfl) (fun _ => rfl) hz f
    exact (he.continuousAt.tendsto.comp hu).mul hk)
  refine ⟨fun L => (hK L).1, fun n => ⟨hHn n, hiJ _⟩, hHP, hiJ _, hleft, hright, ?_⟩
  intro hfinite
  -- The finite test identity transfers from the actual padded marginals.
  have hactual (G : LineEnsemble → ℝ) (n : ℕ) :=
    congrArg (fun M : Measure LineEnsemble => ∫ L, G L ∂M) (hpad n)
  have hfinite' := hfinite
  simp only [hactual] at hfinite' hleft hright
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright hfinite'

end PathLaws.DL
