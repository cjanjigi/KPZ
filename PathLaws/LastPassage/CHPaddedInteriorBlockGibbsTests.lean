module

public import PathLaws.LastPassage.CHPaddedTopBlockGibbsTests

/-! Finite exterior observations for interior blocks of the padded melon. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PathLaws.DL

/-- The rank `j + m + 1`, every finite exterior rank, and the DOV
`T:airy-line` clock are eventually available. When `j > 0`, the rank bound
also puts both neighboring rows `j - 1` and `j + m + 1` in the ensemble. -/
theorem padded_interior_melon_eventual_rows_clock (j m : ℕ)
    (F : Finset (ℕ × ℝ)) (A : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (j + m + 1 < n + 1) ∧ (∀ p ∈ F, p.1 < n + 1) ∧
        0 < rescaledMelonTime ⟨n + 1, Nat.succ_pos n⟩ A := by
  exact padded_melon_eventual_rows_clock (j + m) F A

/-- The finite exterior evaluations for an interior block factor through
`rescaledMelonSubwindowObserve`. This is the finite exterior factorization
derived in Lean for the padded application of the finite resampling
invariance in Corwin–Hammond (17). -/
theorem padded_interior_exterior_evaluations_factor
    {n j m : ℕ} {A B a b : ℝ}
    (F : Finset (BrownianBridgeGibbs.ExteriorIndex j m a b))
    (hrank : ∀ p ∈ F, p.1.1 < n + 1)
    (htime : ∀ p ∈ F, p.1.2 ∈ Set.Icc A B) :
    let I : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i => j ≤ i.val ∧ i.val ≤ j + m
    ∃ g : RescaledMelonSubwindowObservation I A B a b → F → ℝ,
      Measurable g ∧ ∀ L : ℕ → C(ℝ, ℝ), ∀ p : F,
        g (rescaledMelonSubwindowObserve I A B a b
          (rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val))) p =
            L p.1.1.1 p.1.1.2 := by
  classical
  intro I
  let i : F → Fin (n + 1) := fun p => ⟨p.1.1.1, hrank p.1 p.2⟩
  let t : F → Set.Icc A B := fun p => ⟨p.1.1.2, htime p.1 p.2⟩
  have hex (p : F) (hp : i p ∈ I) : t p ≤ a ∨ b ≤ t p := by
    have hi : p.1.1.1 ∈ Set.Icc j (j + m) := (Finset.mem_filter.mp hp).2
    have hn : ¬ p.1.1.2 ∈ Set.Ioo a b := fun ht => p.1.2 ⟨hi, ht⟩
    simpa only [Set.mem_Ioo, not_and_or, not_lt] using hn
  obtain ⟨g, hg, he⟩ := evaluations_factor_subwindow_observe I A B a b i t hex
  refine ⟨fun o p => Real.sqrt 2 * g o p, ?_, ?_⟩
  · exact Measurable.of_eval fun p => ((measurable_pi_apply p).comp hg).const_mul _
  · intro L p
    dsimp only
    erw [he]
    change Real.sqrt 2 * (L p.1.1.1 p.1.1.2 / Real.sqrt 2) = _
    field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]


private def interiorRowEquiv {n j m : ℕ} (hk : j + m < n + 1) :
    Fin (m + 1) ≃ {i : Fin (n + 1) //
      i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j ≤ i.val ∧ i.val ≤ j + m)} where
  toFun i := ⟨⟨j + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j ≤ j + i.val ∧ j + i.val ≤ j + m; omega⟩⟩
  invFun i := ⟨i.1.val - j, by have := (Finset.mem_filter.mp i.2).2; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by apply Subtype.ext; apply Fin.ext; have := (Finset.mem_filter.mp i.2).2; simp; omega

private theorem interior_boundary_order {n j m : ℕ} (hj : 0 < j)
    (hk : j + m + 1 < n + 1) {A B a b : ℝ}
    (ha : A ≤ a) (hb : b ≤ B)
    (X : Fin (n + 1) → C(Set.Icc A B, ℝ))
    (hX : ∀ t, StrictAnti (fun i => X i t))
    (z : {i : Fin (n + 1) //
      i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j ≤ i.val ∧ i.val ≤ j + m)} →
        C(Set.Icc a b, ℝ)) :
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => j ≤ i.val ∧ i.val ≤ j + m
    let e := interiorRowEquiv (n := n) (j := j) (m := m) (by omega)
    rescaledMelonSubwindowBoundaryOrder ha hb (rescaledMelonSubwindowObserve I A B a b X) z ↔
      (∀ t, StrictAnti (fun i => z (e i) t)) ∧
      (∀ i (t : Set.Icc a b), X ⟨j + m + 1, hk⟩ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩ < z (e i) t) ∧
      (∀ i (t : Set.Icc a b), z (e i) t < X ⟨j - 1, by omega⟩ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩) := by
  classical
  intro I e
  let o := rescaledMelonSubwindowObserve I A B a b X
  let w := fun i : {i // i ∈ I} => (⟨fun t : Set.Icc a b =>
    X i.1 ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩, by fun_prop⟩ : C(Set.Icc a b, ℝ))
  -- The original selected paths witness full order for the same exterior.
  have hw : rescaledMelonSubwindowOrder ha hb o w := by
    intro t x y hxy
    have hrow (i : Fin (n + 1)) :
        (if hi : i ∈ I then w ⟨i, hi⟩ t else o.2 ⟨i, hi⟩
          ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩) =
        X i ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩ := by split <;> rfl
    change (if hi : y ∈ I then w ⟨y, hi⟩ t else o.2 ⟨y, hi⟩ _) <
      (if hi : x ∈ I then w ⟨x, hi⟩ t else o.2 ⟨x, hi⟩ _)
    rw [hrow y, hrow x]
    exact hX _ hxy
  -- The witness converts adjacent boundary comparisons into full order.
  rw [← rescaledMelonSubwindowOrder_iff_boundary ha hb o w z hw]
  have hm (i : Fin (n + 1)) : i ∈ I ↔ j ≤ i.val ∧ i.val ≤ j + m := by simp [I]
  have hl : (⟨j + m + 1, hk⟩ : Fin (n + 1)) ∉ I := by rw [hm]; change ¬ (j ≤ j + m + 1 ∧ j + m + 1 ≤ j + m); omega
  have hu : (⟨j - 1, by omega⟩ : Fin (n + 1)) ∉ I := by rw [hm]; change ¬ (j ≤ j - 1 ∧ j - 1 ≤ j + m); omega
  constructor
  · intro hz
    -- Restrict full order to the selected rows and their two neighbors.
    refine ⟨?_, ?_, ?_⟩
    · intro t x y hxy
      have h := hz t (show (e x).1 < (e y).1 from by change j + x.val < j + y.val; omega)
      dsimp only at h
      simpa only [show (e x).1 ∈ I from (e x).2, show (e y).1 ∈ I from (e y).2, dite_eq_left] using h
    · intro i t
      have h := hz t (show (e i).1 < (⟨j + m + 1, hk⟩ : Fin (n + 1)) from by
        change j + i.val < j + m + 1; omega)
      dsimp only at h
      simpa only [show (e i).1 ∈ I from (e i).2, dite_eq_left, dite_eq_right hl, o, rescaledMelonSubwindowObserve] using h
    · intro i t
      have h := hz t (show (⟨j - 1, by omega⟩ : Fin (n + 1)) < (e i).1 from by
        change j - 1 < j + i.val; omega)
      dsimp only at h
      simpa only [show (e i).1 ∈ I from (e i).2, dite_eq_left, dite_eq_right hu, o, rescaledMelonSubwindowObserve] using h
  · rintro ⟨ho, hlo, hup⟩ t x y hxy
    -- Compare each complementary row with its nearest neighboring wall.
    dsimp only
    by_cases hx : x ∈ I
    · rw [dite_eq_left hx]
      by_cases hy : y ∈ I
      · rw [dite_eq_left hy]
        let ix : Fin (m + 1) := e.symm ⟨x, hx⟩
        let iy : Fin (m + 1) := e.symm ⟨y, hy⟩
        have hij : ix < iy := by
          change x.val - j < y.val - j
          have := (hm x).1 hx
          omega
        have h := ho t hij
        dsimp only [ix, iy] at h
        simpa only [Equiv.apply_symm_apply] using h
      · rw [dite_eq_right hy]
        have hx' := (hm x).1 hx
        have hy' := (hm y).not.mp hy
        have hyl : j + m + 1 ≤ y.val := by omega
        have hwall : X y ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩ ≤
            X ⟨j + m + 1, hk⟩ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩ :=
          (hX _).antitone hyl
        have h := hlo (e.symm ⟨x, hx⟩) t
        simpa only [Equiv.apply_symm_apply, o, rescaledMelonSubwindowObserve] using hwall.trans_lt h
    · rw [dite_eq_right hx]
      by_cases hy : y ∈ I
      · rw [dite_eq_left hy]
        have hx' := (hm x).not.mp hx
        have hy' := (hm y).1 hy
        have hxu : x.val ≤ j - 1 := by omega
        have hwall : X ⟨j - 1, by omega⟩ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩ ≤
            X x ⟨t.1, ha.trans t.2.1, t.2.2.trans hb⟩ :=
          (hX _).antitone hxu
        have h := hup (e.symm ⟨y, hy⟩) t
        simpa only [Equiv.apply_symm_apply, o, rescaledMelonSubwindowObserve] using h.trans_le hwall
      · rw [dite_eq_right hy]
        exact hX _ hxy

private theorem measurableSet_two_wall {m : ℕ} {a b : ℝ}
    (lo hi : C(Set.Icc a b, ℝ)) :
    MeasurableSet {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ t, StrictAnti (fun i => z i t)) ∧
      (∀ i t, lo t < z i t) ∧ ∀ i t, z i t < hi t} := by
  -- Reverse the increasing-order event and use compactness for both walls.
  have hord := (PathLaws.measurableSet_ordered_paths (n := m + 1) (a := a) (b := b)).preimage
    (show Measurable (fun (z : Fin (m + 1) → C(Set.Icc a b, ℝ)) i => z i.rev) from
      Measurable.of_eval fun i => measurable_pi_apply i.rev)
  have hw (w : C(Set.Icc a b, ℝ)) (upper : Bool) (i : Fin (m + 1)) :
      MeasurableSet {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
        ∀ t, if upper then z i t < w t else w t < z i t} := by
    cases upper
    · have hc : IsClosed {p : (Fin (m + 1) → C(Set.Icc a b, ℝ)) × Set.Icc a b |
          p.1 i p.2 ≤ w p.2} := isClosed_le (by fun_prop) (by fun_prop)
      convert (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl using 1
      ext z
      simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, not_exists, not_le]
    · have hc : IsClosed {p : (Fin (m + 1) → C(Set.Icc a b, ℝ)) × Set.Icc a b |
          w p.2 ≤ p.1 i p.2} := isClosed_le (by fun_prop) (by fun_prop)
      convert (isClosedMap_fst_of_compactSpace _ hc).measurableSet.compl using 1
      ext z
      simp only [↓reduceIte, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, not_exists, not_le]
  convert hord.inter ((MeasurableSet.iInter (hw lo false)).inter
    (MeasurableSet.iInter (hw hi true))) using 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
    Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨ho, hl, hu⟩
    refine ⟨?_, hl, hu⟩
    intro t i j hij
    exact ho t (Fin.rev_lt_rev.mpr hij)
  · rintro ⟨ho, hl, hu⟩
    refine ⟨?_, hl, hu⟩
    intro t i j hij
    simpa only [Fin.rev_rev] using ho t (Fin.rev_lt_rev.mpr hij)

private theorem interior_scaled_order {n j m : ℕ} (hj : 0 < j)
    (hk : j + m + 1 < n + 1) {A B a b : ℝ} (ha : A ≤ a) (hb : b ≤ B)
    (L : ℕ → C(ℝ, ℝ))
    (hord : ∀ t : Set.Icc A B, StrictAnti
      (fun i : Fin (n + 1) => L i.val t.val / Real.sqrt 2))
    (z : {i : Fin (n + 1) //
      i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j ≤ i.val ∧ i.val ≤ j + m)} →
        C(Set.Icc a b, ℝ)) :
    let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => j ≤ i.val ∧ i.val ≤ j + m
    let e := interiorRowEquiv (n := n) (j := j) (m := m) (by omega)
    let s := fun i => Real.sqrt 2 • z (e i)
    rescaledMelonSubwindowBoundaryOrder ha hb (rescaledMelonSubwindowObserve I A B a b
      (rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val))) z ↔
      (∀ t, StrictAnti (fun i => s i t)) ∧
      (∀ i (t : Set.Icc a b), L (j + m + 1) t.val < s i t) ∧
      (∀ i (t : Set.Icc a b), s i t < L (j - 1) t.val) := by
  intro I e s
  -- Reindex the finite block first, then undo the common positive height scale.
  have h := interior_boundary_order hj hk ha hb
    (rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val)) hord z
  dsimp only at h
  rw [h]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rintro ⟨ho, hl, hu⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t x y hxy
      exact mul_lt_mul_of_pos_left (ho t hxy) hs
    · intro i t
      simpa only [s, ContinuousMap.smul_apply, smul_eq_mul, mul_comm] using
        (div_lt_iff₀ hs).mp (hl i t)
    · intro i t
      simpa only [s, ContinuousMap.smul_apply, smul_eq_mul, mul_comm] using
        (lt_div_iff₀ hs).mp (hu i t)
  · rintro ⟨ho, hl, hu⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t x y hxy
      exact (mul_lt_mul_iff_of_pos_left hs).mp (ho t hxy)
    · intro i t
      apply (div_lt_iff₀ hs).mpr
      simpa only [s, ContinuousMap.smul_apply, smul_eq_mul, mul_comm] using hl i t
    · intro i t
      apply (lt_div_iff₀ hs).mpr
      simpa only [s, ContinuousMap.smul_apply, smul_eq_mul, mul_comm] using hu i t

/-- Derive a finite weighted-test form of the invariance invoked in
Corwin–Hammond (17), for the actual padded DOV `T:airy-line` laws and an
interior block. Padding, finite exterior factorization, and transport to the
physical variance-two bridges are Lean derivations for this application.
The finite resampling invariance is supplied by
`rescaledBrownianMelon_subwindow_block_gibbs` (Corwin–Hammond (17)); the
physical bridge product is conditioned on strict row order and clearance
from both actual neighboring rows. -/
theorem padded_interior_block_gibbs_tests
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (j m : ℕ) (hj : 0 < j) {a b : ℝ} (hab : a < b)
    (F : Finset (BrownianBridgeGibbs.ExteriorIndex j m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    let V := fun L : ℕ → C(ℝ, ℝ) => Measure.pi fun i : Fin (m + 1) =>
      (brownianBridgeLaw hab (L (j + i.val) a) (L (j + i.val) b)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
    let E := fun L : ℕ → C(ℝ, ℝ) => {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
      (∀ t, StrictAnti (fun i => z i t)) ∧ (∀ i t, L (j + m + 1) t.val < z i t) ∧ ∀ i t, z i t < L (j - 1) t.val}
    let D := fun L => (V L (E L))⁻¹ • (V L).restrict (E L)
    let H := fun L : ℕ → C(ℝ, ℝ) => φ (fun p : F => L p.1.1.1 p.1.1.2)
    let Y := BrownianBridgeGibbs.interiorRestriction j m a b
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ᵐ L ∂(Q n).toMeasure, 0 < V L (E L) ∧ Integrable f (D L)) ∧
      Integrable (fun L => H L * f (Y L)) (Q n).toMeasure ∧
      Integrable (fun L => H L * (∫ z, f z ∂D L)) (Q n).toMeasure ∧
      (∫ L, H L * f (Y L) ∂(Q n).toMeasure) =
        ∫ L, H L * (∫ z, f z ∂D L) ∂(Q n).toMeasure := by
  classical
  intro V E D H Y
  -- Enclose all observation times and both endpoints in one deterministic window.
  let R := |a| + |b| + ∑ p ∈ F, |p.1.2|
  let A := -R
  let B := R
  have ha : A ≤ a := by
    dsimp [A, R]
    linarith [neg_abs_le a, abs_nonneg b, Finset.sum_nonneg (s := F) (fun p _ => abs_nonneg p.1.2)]
  have hb : b ≤ B := by
    dsimp [B, R]
    linarith [le_abs_self b, abs_nonneg a, Finset.sum_nonneg (s := F) (fun p _ => abs_nonneg p.1.2)]
  have ht (p) (hp : p ∈ F) : p.1.2 ∈ Set.Icc A B := by
    have h := Finset.single_le_sum (f := fun p : BrownianBridgeGibbs.ExteriorIndex j m a b =>
      |p.1.2|) (fun p _ => abs_nonneg p.1.2) hp
    dsimp [A, B, R]
    exact ⟨by linarith [neg_abs_le p.1.2, abs_nonneg a, abs_nonneg b],
      by linarith [le_abs_self p.1.2, abs_nonneg a, abs_nonneg b]⟩
  filter_upwards [padded_interior_melon_eventual_rows_clock j m (F.image Subtype.val) A] with n hn
  obtain ⟨hk, hr, hc⟩ := hn
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => j ≤ i.val ∧ i.val ≤ j + m
  let X := fun L : ℕ → C(ℝ, ℝ) =>
    rescaledMelonNormalizedWindow A B (fun i : Fin (n + 1) => L i.val)
  let P := (Q n).toMeasure.map X
  let O := rescaledMelonSubwindowObserve I A B a b
  let U := rescaledMelonSubwindowSegment I ha hb
  have hX : Measurable X := (measurable_rescaledMelonNormalizedWindow A B).comp
    (.of_eval fun i => measurable_pi_apply i.val)
  have hO := measurable_rescaledMelonSubwindowObserve I A B a b
  have hU := measurable_rescaledMelonSubwindowSegment I ha hb
  have hP := padded_melon_normalized_window_law Q hQ n A B
  change P = _ at hP
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (P.map O) := (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  -- Use the accepted subwindow Gibbs law under the normalized compact pushforward.
  obtain ⟨K, hK, hκ, hjoint, _⟩ := rescaledBrownianMelon_subwindow_block_gibbs n I ha hab hb hc
  let := hK

  erw [← hP] at hjoint hκ
  obtain ⟨g, hg, hfactor⟩ := padded_interior_exterior_evaluations_factor F
    (fun p hp => hr p.val (Finset.mem_image_of_mem _ hp)) ht
  let e := interiorRowEquiv (n := n) (j := j) (m := m) (by omega)
  let r : ({i // i ∈ I} → C(Set.Icc a b, ℝ)) ≃ᵐ (Fin (m + 1) → C(Set.Icc a b, ℝ)) :=
    MeasurableEquiv.piCongrLeft (fun _ => C(Set.Icc a b, ℝ)) e.symm
  let S := fun z : Fin (m + 1) → C(Set.Icc a b, ℝ) => fun i => Real.sqrt 2 • z i
  have hS : Measurable S := .of_eval fun i =>
    (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  have hY (L) : S (r (U (X L))) = Y L := by
    ext i t
    have hr : r (U (X L)) i = U (X L) (e i) := by
      change MeasurableEquiv.piCongrLeft (fun _ => C(Set.Icc a b, ℝ)) e.symm (U (X L)) i = _
      conv_lhs => rw [← e.symm_apply_apply i]
      exact MeasurableEquiv.piCongrLeft_apply_apply e.symm _ (e i)
    change Real.sqrt 2 * (r (U (X L)) i) t = L (j + i.val) t.val
    rw [hr]
    change Real.sqrt 2 * (L (j + i.val) t.val / Real.sqrt 2) = L (j + i.val) t.val
    rw [mul_comm, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hH (L) : φ (g (O (X L))) = H L := congrArg φ (funext (hfactor L))
  have horder : ∀ᵐ L ∂(Q n).toMeasure, ∀ t : Set.Icc A B, StrictAnti (fun i => X L i t) := by
    have ho := rescaledMelonNormalizedWindow_ordered ⟨n + 1, Nat.succ_pos n⟩ hc (B := B)
    erw [← hP] at ho
    filter_upwards [ae_of_ae_map hX.aemeasurable ho] with L hL t i j hij
    have h := hL t (Fin.rev_lt_rev.mpr hij)
    change X L j.rev.rev t < X L i.rev.rev t at h
    simpa only [Fin.rev_rev] using h
  -- Reindex the bridge product, identify both walls, and undo normalization.
  have hbridge : ∀ᵐ L ∂(Q n).toMeasure,
      0 < V L (E L) ∧ ((K (O (X L))).map r).map S = D L := by
    rw [Measure.map_map hO hX] at hκ
    filter_upwards [ae_of_ae_map (hO.comp hX).aemeasurable hκ, horder] with L hL ho
    let M := Measure.pi fun i : Fin (m + 1) =>
      (brownianBridgeLaw hab (L (j + i.val) a / Real.sqrt 2) (L (j + i.val) b / Real.sqrt 2)
        standardWienerPathLaw : Measure C(Set.Icc a b, ℝ))
    let G := Measure.pi fun i : {i // i ∈ I} =>
      (brownianBridgeLaw hab (L i.1.val a / Real.sqrt 2) (L i.1.val b / Real.sqrt 2)
        standardWienerPathLaw : Measure C(Set.Icc a b, ℝ))
    let T := {z | rescaledMelonSubwindowBoundaryOrder ha hb (O (X L)) z}
    change 0 < G T ∧ K (O (X L)) = (G T)⁻¹ • G.restrict T at hL
    have hE : MeasurableSet (E L) :=
      measurableSet_two_wall ((L (j + m + 1)).restrict _) ((L (j - 1)).restrict _)
    have hT : r ⁻¹' (S ⁻¹' E L) = T := by
      ext z
      simpa [r, e, S, E, T, O, X, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using (interior_scaled_order hj hk ha hb L ho z).symm
    -- The selected-row equivalence sends each endpoint bridge to its physical rank.
    have hG : G.map r = M := by
      have hh := Measure.pi_map_piCongrLeft e.symm (fun i : Fin (m + 1) =>
        (brownianBridgeLaw hab (L (j + i.val) a / Real.sqrt 2) (L (j + i.val) b / Real.sqrt 2)
          standardWienerPathLaw : Measure C(Set.Icc a b, ℝ)))
      convert hh using 2
      dsimp only [G]
      congr 1
      funext i
      have hi : j + (e.symm i).val = i.1.val := by
        change j + (i.1.val - j) = i.1.val
        have h := (Finset.mem_filter.mp i.2).2
        omega
      rw [hi]
    have hm : M (S ⁻¹' E L) = G T := by
      rw [← hG, Measure.map_apply r.measurable (hE.preimage hS), hT]
    have hscale := map_smul_physical_bridge_product_restrict hab m
      (fun i => L (j + i.val) a) (fun i => L (j + i.val) b) standardWienerPathLaw (E L) hE
    change (M.restrict (S ⁻¹' E L)).map S = (V L).restrict (E L) at hscale
    have hmass : M (S ⁻¹' E L) = V L (E L) := by
      have h := congrArg (fun μ : Measure (Fin (m + 1) → C(Set.Icc a b, ℝ)) => μ Set.univ) hscale
      rwa [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    refine ⟨by rw [← hmass, hm]; exact hL.1, ?_⟩
    rw [hL.2, Measure.map_smul _ r.measurable.aemeasurable, ← hm, ← hT,
      ← Measure.restrict_map r.measurable (hE.preimage hS), hG]
    exact map_smul_physical_bridge_product_conditioned hab m
      (fun i => L (j + i.val) a) (fun i => L (j + i.val) b) standardWienerPathLaw (E L) hE
  -- The bounded product test is integrable under the joint law.
  let J := fun p : RescaledMelonSubwindowObservation I A B a b ×
      ({i // i ∈ I} → C(Set.Icc a b, ℝ)) => φ (g p.1) * f (S (r p.2))
  have hJ : Measurable J := (φ.continuous.measurable.comp (hg.comp measurable_fst)).mul
    (f.continuous.measurable.comp (hS.comp (r.measurable.comp measurable_snd)))
  have hJi : Integrable J ((P.map O) ⊗ₘ K) := by
    apply Integrable.of_bound hJ.aestronglyMeasurable (‖φ‖ * ‖f‖)
    exact ae_of_all _ fun p => (norm_mul _ _).le.trans
      (mul_le_mul (φ.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  let j := fun o => ∫ z, J (o, z) ∂K o
  have hji : Integrable j (P.map O) := hJi.integral_compProd
  have hj : Measurable j := hJ.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hleft : (fun L => J (O (X L), U (X L))) = fun L => H L * f (Y L) := by
    funext L
    exact congrArg₂ (· * ·) (hH L) (congrArg f (hY L))
  have hright : (fun L => j (O (X L))) =ᵐ[(Q n).toMeasure]
      fun L => H L * (∫ z, f z ∂D L) := by
    filter_upwards [hbridge] with L hL
    change (∫ z, φ (g (O (X L))) * f (S (r z)) ∂K (O (X L))) = _
    rw [integral_const_mul, hH L, ← hL.2,
      integral_map hS.aemeasurable f.continuous.aestronglyMeasurable]
    refine congrArg (H L * ·) ?_
    exact (integral_map r.measurable.aemeasurable
      (f.continuous.measurable.comp hS).aestronglyMeasurable).symm
  have hOX : Measurable (O ∘ X) := hO.comp hX
  have hOUX : Measurable (fun L => (O (X L), U (X L))) := (hO.prodMk hU).comp hX
  have hpush : (Q n).toMeasure.map (fun L => (O (X L), U (X L))) = (P.map O) ⊗ₘ K := by
    rw [← hjoint, Measure.map_map (hO.prodMk hU) hX]
    rfl
  have hpushO : (Q n).toMeasure.map (O ∘ X) = P.map O := (Measure.map_map hO hX).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hbridge] with L hL
    have : IsProbabilityMeasure (((K (O (X L))).map r).map S) :=
      (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2
        ((Measure.isProbabilityMeasure_map_iff r.measurable.aemeasurable).2 inferInstance)
    exact ⟨hL.1, hL.2 ▸ f.integrable _⟩
  · rw [← hleft]
    exact (integrable_map_measure hJ.aestronglyMeasurable hOUX.aemeasurable).mp (by rw [hpush]; exact hJi)
  · exact ((integrable_map_measure hj.aestronglyMeasurable hOX.aemeasurable).mp
      (by rw [hpushO]; exact hji)).congr hright
  · rw [← hleft]
    calc
      _ = ∫ p, J p ∂((Q n).toMeasure.map (fun L => (O (X L), U (X L)))) :=
        (integral_map hOUX.aemeasurable hJ.aestronglyMeasurable).symm
      _ = ∫ o, j o ∂P.map O := by rw [hpush]; exact Measure.integral_compProd hJi
      _ = ∫ L, j (O (X L)) ∂(Q n).toMeasure := by
        rw [← hpushO]
        exact integral_map hOX.aemeasurable hj.aestronglyMeasurable
      _ = _ := integral_congr_ae hright

end PathLaws.DL
