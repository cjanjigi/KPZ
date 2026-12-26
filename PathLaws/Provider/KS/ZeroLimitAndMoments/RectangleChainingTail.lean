module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingSideLengthSide
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingIncrementPremise
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ChainingExponent
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.RectangleChainingSup
import PathLaws.Provider.KS.ZeroLimitAndMoments.RectangleChainingTailAux2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-! The arbitrary-rectangle tail in Dunlap–Sørensen's Lemma A.1, with KS-E51. -/

@[expose] public section

namespace PathLaws.KS
open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology
private theorem coordinate_step {d : ℕ} {x y : Fin d → ℝ} {i : Fin d}
    (hxy : ∀ j, j ≠ i → x j = y j) :
    y = x + (y i - x i) • chainingCoordinate i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [chainingCoordinate]
  · simp [chainingCoordinate, Pi.single_eq_of_ne hj, hxy j hj]

section Increment
variable {d : {d : ℕ // 0 < d}}
    {I : Fin d.val → {J : Set ℝ // chainingSide J}} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(↥(chainingRectangle (fun i => (I i).val)), ℝ)) (hH : Measurable H)
    (α : Fin d.val → Ioo (0 : ℝ) 1) (β r : Fin d.val → Ioi (0 : ℝ)) (C : ℝ)
    (c : Ioi (0 : ℝ))
variable (hinc : chainingIncrementPremise d I ⟨P, inferInstance⟩ ⟨H, hH⟩ α β r C c)
include hinc

private theorem increment_dist
    (p q : ↥(chainingRectangle (fun i => (I i).val))) (i : Fin d.val)
    (hpq : ∀ j, j ≠ i → p.val j = q.val j)
    (hu : q.val i - p.val i ∈ Ioc (0 : ℝ) (r i).val) (m : ℝ) (hm : 0 ≤ m) :
    P {ω | m * (q.val i - p.val i) ^ (α i).val ≤ dist (H ω p) (H ω q)} ≤
      ENNReal.ofReal (C * Real.exp (-c.val * m ^ (β i).val)) := by
  have hstep := coordinate_step hpq
  have hq := hstep ▸ q.property
  have he : (⟨p.val + (q.val i - p.val i) • chainingCoordinate i, hq⟩ :
      ↥(chainingRectangle (fun j => (I j).val))) = q := Subtype.ext hstep.symm
  have h := hinc.2 i p ⟨_, hu⟩ hq ⟨m, hm⟩
  unfold chainingIncrementEvent at h
  simpa only [Real.dist_eq, abs_sub_comm (H _ p), Subtype.coe_mk, ProbabilityMeasure.coe_mk, he] using h

private theorem increment_two_radii
    (c' : ℝ) (hc' : ∀ i, c' ≤ c.val * (1 / 2 : ℝ) ^ (β i).val)
    (p q : ↥(chainingRectangle (fun i => (I i).val))) (i : Fin d.val)
    (hpq : ∀ j, j ≠ i → p.val j = q.val j)
    (hu : q.val i - p.val i ∈ Ioc (0 : ℝ) (2 * (r i).val)) (m : ℝ) (hm : 0 ≤ m) :
    P {ω | m * (q.val i - p.val i) ^ (α i).val ≤ dist (H ω p) (H ω q)} ≤
      ENNReal.ofReal ((2 * C) * Real.exp (-c' * m ^ (β i).val)) := by
  let u := q.val i - p.val i
  let z := Function.update p.val i (p.val i + u / 2)
  have hz : z ∈ chainingRectangle (fun j => (I j).val) := by
    intro j _
    by_cases hj : j = i
    · subst j
      dsimp only [z]
      rw [Function.update_self]
      exact (I i).property.1.out (p.property i (mem_univ i)) (q.property i (mem_univ i))
        ⟨by linarith only [hu.1], by dsimp only [u]; linarith only [hu.1]⟩
    · dsimp only [z]
      rw [Function.update_of_ne hj]
      exact p.property j (mem_univ j)
  let z' : ↥(chainingRectangle (fun j => (I j).val)) := ⟨z, hz⟩
  have hpz : z'.val i - p.val i = u / 2 := by simp [z', z]
  have hzq : q.val i - z'.val i = u / 2 := by simp only [z', z, Function.update_self, u]; ring
  have hhalf : u / 2 ∈ Ioc (0 : ℝ) (r i).val := ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hpz' (j : Fin d.val) (hj : j ≠ i) : p.val j = z'.val j :=
    (Function.update_of_ne hj _ _).symm
  have hzq' (j : Fin d.val) (hj : j ≠ i) : z'.val j = q.val j :=
    (Function.update_of_ne hj _ _).trans (hpq j hj)
  have h₁ := increment_dist P H hH α β r C c hinc p z' i hpz' (hpz.symm ▸ hhalf) (m / 2) (by positivity)
  have h₂ := increment_dist P H hH α β r C c hinc z' q i hzq' (hzq.symm ▸ hhalf) (m / 2) (by positivity)
  let E₁ := {ω | m / 2 * (z'.val i - p.val i) ^ (α i).val ≤ dist (H ω p) (H ω z')}
  let E₂ := {ω | m / 2 * (q.val i - z'.val i) ^ (α i).val ≤ dist (H ω z') (H ω q)}
  have hsub : {ω | m * u ^ (α i).val ≤ dist (H ω p) (H ω q)} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_contra! h
    have htri := dist_triangle (H ω p) (H ω z') (H ω q)
    have ha := Real.rpow_le_rpow hhalf.1.le (show u / 2 ≤ u by linarith only [hu.1]) (α i).2.1.le
    have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ m / 2 by positivity)
    rcases not_or.mp h with ⟨h₁', h₂'⟩
    change ¬_ ≤ _ at h₁' h₂'
    rw [hpz] at h₁'; rw [hzq] at h₂'
    exact (not_lt_of_ge hω) (htri.trans_lt (by linarith only [lt_of_not_ge h₁', lt_of_not_ge h₂', ha']))
  have hC := hinc.1
  have hbound : C * Real.exp (-c.val * (m / 2) ^ (β i).val) ≤
      C * Real.exp (-c' * m ^ (β i).val) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    rw [show m / 2 = (1 / 2 : ℝ) * m by ring, Real.mul_rpow (by norm_num) hm, ← mul_assoc, neg_mul, neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (hc' i) (Real.rpow_nonneg hm _))
  calc
    _ ≤ P E₁ + P E₂ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C * Real.exp (-c' * m ^ (β i).val)) +
        ENNReal.ofReal (C * Real.exp (-c' * m ^ (β i).val)) :=
      add_le_add (h₁.trans (ENNReal.ofReal_le_ofReal hbound)) (h₂.trans (ENNReal.ofReal_le_ofReal hbound))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end Increment
private theorem log_radius_compare {a β R u : ℝ} (ha : 0 < a) (hβ : 0 < β) (hR : 0 < R)
    (hu : 0 < u) (huR : u ≤ R ^ (1 / a)) :
    Real.log (2 * (2 * R) ^ (1 / a) / u) ^ (1 / β) ≤
      (1 + 1 / a) ^ (1 / β) * Real.log (2 * R ^ (1 / a) / u) ^ (1 / β) := by
  have hlog : Real.log 2 ≤ Real.log (2 * R ^ (1 / a) / u) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hu).2 (mul_le_mul_of_nonneg_left huR (by norm_num)))
  have hl := (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans hlog
  have hpow : 0 < (2 : ℝ) ^ (1 / a) := by positivity
  have harg : 0 < 2 * R ^ (1 / a) / u := by positivity
  rw [Real.mul_rpow (by norm_num) hR.le, mul_left_comm, mul_div_assoc,
    Real.log_mul hpow.ne' harg.ne', Real.log_rpow (by norm_num),
    ← Real.mul_rpow (by positivity : 0 ≤ 1 + 1 / a) hl]
  exact Real.rpow_le_rpow (add_nonneg (by positivity) hl)
    (by linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / a by positivity)]) (by positivity)

private theorem cover_index {l w r x y : ℝ} (hr : 0 < r)
    (hx : x ∈ Icc l (l + w)) (hy : y ∈ Icc l (l + w)) (hxy : |y - x| ≤ r) :
    ∃ k : Fin (⌊w / r⌋₊ + 1), x ∈ Icc (l + k.val * r) (min (l + w) (l + k.val * r + 2 * r)) ∧
      y ∈ Icc (l + k.val * r) (min (l + w) (l + k.val * r + 2 * r)) := by
  let z := (min x y - l) / r
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr (le_min hx.1 hy.1)) hr.le
  have hzw : z ≤ w / r := (div_le_div_iff_of_pos_right hr).2 (by
    linarith only [min_le_left x y, hx.2])
  let k : Fin (⌊w / r⌋₊ + 1) := ⟨⌊z⌋₊, Nat.lt_succ_iff.mpr (Nat.floor_mono hzw)⟩
  have hlo := (le_div_iff₀ hr).1 (Nat.floor_le hz)
  have hhi := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one z)
  rw [add_mul, one_mul] at hhi
  have hmax : max x y ≤ min x y + r := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h]; linarith only [(abs_le.mp hxy).2]
    · rw [max_eq_left h, min_eq_right h]; linarith only [(abs_le.mp hxy).1]
  have hl : l + k.val * r ≤ min x y := by linarith only [hlo]
  have hu : max x y ≤ l + k.val * r + 2 * r := by linarith only [hmax, hhi]
  exact ⟨k, ⟨hl.trans (min_le_left ..), le_min hx.2 ((le_max_left ..).trans hu)⟩,
    ⟨hl.trans (min_le_right ..), le_min hy.2 ((le_max_right ..).trans hu)⟩⟩

private theorem radius_bounds (d : {d : ℕ // 0 < d})
    (α : Fin d.val → Ioo (0 : ℝ) 1) (r : Fin d.val → Ioi (0 : ℝ)) :
    let R := chainingRadius d α r
    0 < R ∧ ∀ i, (r i).val ≤ R ^ (1 / (α i).val) := by
  let R := chainingRadius d α r
  have h (i : Fin d.val) : (r i).val ^ (α i).val ≤ R :=
    Finset.le_sup' (f := fun i => (r i).val ^ (α i).val) (Finset.mem_univ i)
  let j : Fin d.val := ⟨0, d.property⟩
  refine ⟨(Real.rpow_pos_of_pos (r j).property _).trans_le (h j), fun i => ?_⟩
  simpa only [one_div, Real.rpow_rpow_inv (r i).property.le (α i).property.1.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg (r i).property.le _) (h i) (div_nonneg zero_le_one (α i).property.1.le)

/-- The KS-E51 corrected rectangle covering and rescaling step for `lem:chaining`. -/
private theorem closed_rectangle_good (d : {d : ℕ // 0 < d})
    (α : Fin d.val → Ioo (0 : ℝ) 1) (β : Fin d.val → Ioi (0 : ℝ)) (c : Ioi (0 : ℝ)) :
    ∃ D A γ : ℝ, 0 < D ∧ 0 < A ∧ 0 < γ ∧
      ∀ (I : Fin d.val → {J : Set ℝ // chainingSide J}) (r : Fin d.val → Ioi (0 : ℝ))
        {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → C(↥(chainingRectangle (fun i => (I i).val)), ℝ)) (hH : Measurable H) (C : ℝ),
        chainingIncrementPremise d I ⟨P, inferInstance⟩ ⟨H, hH⟩ α β r C c →
        ∀ (l w : Fin d.val → ℝ), (∀ i, 0 ≤ w i) →
          (∀ i, Icc (l i) (l i + w i) ⊆ (I i).val) →
          ∀ t : ℝ, 1 ≤ t → ∃ E : Set Ω,
            P E ≤ ENNReal.ofReal (C * A * Real.exp (-γ * t ^ (chainingExponent d β)) *
              ∏ i, (1 + w i / (r i).val)) ∧
            ∀ ω ∉ E, ∀ (x y : ↥(chainingRectangle (fun i => (I i).val))),
              (∀ i, x.val i ∈ Icc (l i) (l i + w i)) →
              (∀ i, y.val i ∈ Icc (l i) (l i + w i)) →
              chainingPairDomain (fun i => (r i).val) x y →
              dist (H ω x) (H ω y) ≤ D * t *
                ∑ i, |y.val i - x.val i| ^ (α i).val *
                  Real.log (2 * (chainingRadius d α r) ^ (1 / (α i).val) /
                    |y.val i - x.val i|) ^ (1 / (β i).val) := by
  classical
  let a := fun i => (α i).val
  let b := fun i => (β i).val
  have ha (i : Fin d.val) : a i ∈ Ioo (0 : ℝ) 1 := (α i).property
  have hb (i : Fin d.val) : 0 < b i := (β i).property
  let η := c.val * (∏ i, (1 / 2 : ℝ) ^ b i)
  have hη : 0 < η := mul_pos c.property (Finset.prod_pos fun _ _ => by positivity)
  have hηle (i : Fin d.val) : η ≤ c.val * (1 / 2 : ℝ) ^ b i := by
    apply mul_le_mul_of_nonneg_left _ c.property.le
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_left (by positivity) (Finset.prod_le_one₀ (fun _ _ => by positivity)
      (fun j _ => Real.rpow_le_one (by norm_num) (by norm_num) (hb j).le))
  have hβmin (i : Fin d.val) : chainingExponent d β ≤ b i :=
    Finset.inf'_le (f := b) (Finset.mem_univ i)
  obtain ⟨D, A, γ, hD, hA, hγ, hcube⟩ :=
    rectangleChaining_unit_cube d.property a b ha hb _ hβmin η hη
  let L := ∑ i, (1 + 1 / a i) ^ (1 / b i)
  have hLi (i : Fin d.val) : (1 + 1 / a i) ^ (1 / b i) ≤ L :=
    Finset.single_le_sum (f := fun i => (1 + 1 / a i) ^ (1 / b i))
      (fun i _ => Real.rpow_nonneg (by have := (ha i).1; positivity) _) (Finset.mem_univ i)
  have hLpos : 0 < L := (Real.rpow_pos_of_pos (by have := (ha ⟨0, d.property⟩).1; positivity) _).trans_le
    (hLi ⟨0, d.property⟩)
  refine ⟨D * L, 2 * A, γ, mul_pos hD hLpos, by positivity, hγ, ?_⟩
  intro I r Ω _ P _ H hH C hinc l w hw hsub t ht
  have hC := hinc.1
  let R := chainingRadius d α r
  have hr (i : Fin d.val) : 0 < (r i).val := (r i).property
  obtain ⟨hRpos, hrR⟩ := radius_bounds d α r
  let s := fun i => (2 * R) ^ (1 / a i)
  have hs (i : Fin d.val) : 0 < s i := Real.rpow_pos_of_pos (by positivity) _
  have hsa (i : Fin d.val) : s i ^ a i = 2 * R := by
    simpa only [s, one_div] using Real.rpow_inv_rpow (by positivity : 0 ≤ 2 * R) (ha i).1.ne'
  have hrs (i : Fin d.val) : 2 * (r i).val ≤ s i := by
    dsimp only [s]
    rw [Real.mul_rpow (by norm_num) hRpos.le]
    have hi : (1 : ℝ) ≤ 1 / a i := (le_div_iff₀ (ha i).1).2 (by simpa only [one_mul] using (ha i).2.le)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / a i) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hi
    exact mul_le_mul h2 (hrR i) (hr i).le (by positivity)
  -- Use two adjacent mesh cells per coordinate so a short pair lies in a single box.
  let J := ∀ i, Fin (⌊w i / (r i).val⌋₊ + 1)
  let low := fun (k : J) i => l i + (k i).val * (r i).val
  let high := fun (k : J) i => min (l i + w i) (low k i + 2 * (r i).val)
  have hl (k : J) (i : Fin d.val) : l i ≤ low k i :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hr i).le)
  have hlh (k : J) (i : Fin d.val) : low k i ≤ high k i := by
    have hk : (k i).val ≤ ⌊w i / (r i).val⌋₊ := Nat.lt_succ_iff.mp (k i).isLt
    have hk' : ((k i).val : ℝ) ≤ w i / (r i).val :=
      (by exact_mod_cast hk : ((k i).val : ℝ) ≤ (⌊w i / (r i).val⌋₊ : ℝ)).trans
        (Nat.floor_le (div_nonneg (hw i) (hr i).le))
    exact le_min (add_le_add_right ((le_div_iff₀ (hr i)).1 hk') _) (le_add_of_nonneg_right (by have := hr i; positivity))
  let π := fun (k : J) (x : Fin d.val → ℝ) =>
    (⟨fun i => (Set.projIcc (low k i) (high k i) (hlh k i) (low k i + s i * x i) : ℝ),
      fun i _ => hsub i ⟨(hl k i).trans (Set.projIcc _ _ _ _).property.1,
        (Set.projIcc _ _ _ _).property.2.trans (min_le_left _ _)⟩⟩ :
      ↥(chainingRectangle (fun i => (I i).val)))
  let F := fun (k : J) ω x => H ω (π k x) / (2 * R)
  have hF (k : J) (ω : Ω) : Continuous (F k ω) := by
    apply ((H ω).continuous.comp ?_).div_const
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_subtype_val.comp
      (continuous_projIcc.comp (continuous_const.add (continuous_const.mul (continuous_apply i))))
  have hdist (k : J) (ω : Ω) (x y : Fin d.val → ℝ) :
      dist (F k ω x) (F k ω y) = dist (H ω (π k x)) (H ω (π k y)) / (2 * R) := by
    simp only [F, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (show 0 < 2 * R by positivity)]
  have hπ (k : J) (x : Fin d.val → ℝ) (i : Fin d.val) (y : ℝ) (hxy : x i < y) :
      let u := (π k (Function.update x i y)).val i - (π k x).val i
      0 ≤ u ∧ u ≤ s i * (y - x i) ∧ u ≤ 2 * (r i).val := by
    have hc := rectangleChaining_projIcc_sub_le (low k i) (high k i) (low k i + s i * x i) (low k i + s i * y)
      (hlh k i) (add_le_add_right (mul_le_mul_of_nonneg_left hxy.le (hs i).le) _)
    have hb := (Set.projIcc (low k i) (high k i) (hlh k i) (low k i + s i * y)).property.2.trans
      (min_le_right _ _)
    have hl' := (Set.projIcc (low k i) (high k i) (hlh k i) (low k i + s i * x i)).property.1
    dsimp only at hc ⊢
    simp only [π, Function.update_self]
    exact ⟨hc.1, hc.2.trans_eq (by ring), by linarith only [hb, hl']⟩
  have hedge (k : J) (x : Fin d.val → ℝ) (i : Fin d.val) (y : ℝ) (hxy : x i < y)
      (m : ℝ) (hm : 0 < m) :
      P {ω | m * (y - x i) ^ a i ≤ dist (F k ω x) (F k ω (Function.update x i y))} ≤
        ENNReal.ofReal ((2 * C) * Real.exp (-η * m ^ b i)) := by
    let p := π k x
    let q := π k (Function.update x i y)
    let u := q.val i - p.val i
    rcases hπ k x i y hxy with ⟨hu, hu', hu''⟩
    have hpq (j : Fin d.val) (hj : j ≠ i) : p.val j = q.val j := by
      simp only [p, q, π, Function.update_of_ne hj]
    rcases hu.eq_or_lt with he | hu
    · have hpq' : p = q := Subtype.ext (funext fun j => by
        by_cases hj : j = i
        · subst j; exact (sub_eq_zero.mp he.symm).symm
        · exact hpq j hj)
      have hpos := mul_pos hm (Real.rpow_pos_of_pos (sub_pos.mpr hxy) (a i))
      have hempty : {ω | m * (y - x i) ^ a i ≤ dist (F k ω x) (F k ω (Function.update x i y))} = ∅ := by
        ext ω
        rw [mem_empty_iff_false]
        change _ ≤ _ ↔ False
        rw [hdist, show π k x = π k (Function.update x i y) from hpq', dist_self, zero_div]
        exact ⟨fun h => (not_le_of_gt hpos) h, False.elim⟩
      rw [hempty, measure_empty]
      exact zero_le
    · refine (measure_mono ?_).trans (increment_two_radii P H hH α β r C c hinc η hηle
        p q i hpq ⟨hu, hu''⟩ m hm.le)
      intro ω hω
      change m * u ^ a i ≤ dist (H ω p) (H ω q)
      have hpow := Real.rpow_le_rpow hu.le hu' (ha i).1.le
      rw [Real.mul_rpow (hs i).le (sub_nonneg.mpr hxy.le), hsa] at hpow
      change m * (y - x i) ^ a i ≤ _ at hω
      rw [hdist, le_div_iff₀ (show 0 < 2 * R by positivity)] at hω
      exact (mul_le_mul_of_nonneg_left hpow hm.le).trans ((by
        convert hω using 1; ring) : m * ((2 * R) * (y - x i) ^ a i) ≤ _)
  choose E hE hEgood using fun k : J => hcube P (F k) (2 * C) (mul_pos (by norm_num) hC) (hF k)
    (fun x i y _ _ hxy m hm => hedge k x i y hxy m hm) t ht
  refine ⟨⋃ k, E k, ?_, ?_⟩
  · refine (rectangleChaining_measure_iUnion P E hE).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcJ : (Fintype.card J : ℝ) ≤ ∏ i, (1 + w i / (r i).val) := by
      simp only [J, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
        (add_comm _ _).le.trans (add_le_add_right (Nat.floor_le (div_nonneg (hw i) (hr i).le)) 1))
    calc
      _ ≤ (∏ i, (1 + w i / (r i).val)) * ((2 * C) * A * Real.exp (-γ * t ^ chainingExponent d β)) :=
        mul_le_mul_of_nonneg_right hcJ (by positivity)
      _ = _ := by ring
  · intro ω hω x y hx hy hxy
    have hfind (i : Fin d.val) := cover_index (hr i) (hx i) (hy i) (hxy i).2
    choose k hxk hyk using hfind
    have ho : ω ∉ E k := fun h => hω (mem_iUnion.2 ⟨k, h⟩)
    let box := fun (z : Fin d.val → ℝ) => ∀ i, z i ∈ Icc (low k i) (high k i)
    let normalize := fun (z : Fin d.val → ℝ) i => (z i - low k i) / s i
    have hback (z : Fin d.val → ℝ) (hz : box z) : (π k (normalize z)).val = z := by
      ext i
      dsimp only [π, normalize]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hs i).ne', add_sub_cancel]
      exact congrArg Subtype.val (Set.projIcc_of_mem _ (hz i))
    have hnorm (z : Fin d.val → ℝ) (hz : box z) (i : Fin d.val) :
        normalize z i ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (hz i).1) (hs i).le,
      (div_le_one (hs i)).2 (by
        have h := (hz i).2.trans (min_le_right _ _)
        linarith only [h, hrs i])⟩
    have hcoord (p q : ↥(chainingRectangle (fun i => (I i).val))) (hp : box p.val) (hq : box q.val)
        (i : Fin d.val) (hpq : ∀ j, j ≠ i → p.val j = q.val j)
        (hu : 0 < q.val i - p.val i) (hu' : q.val i - p.val i ≤ (r i).val) :
        dist (H ω p) (H ω q) ≤ (D * L) * t *
          ((q.val i - p.val i) ^ a i *
            Real.log (2 * R ^ (1 / a i) / (q.val i - p.val i)) ^ (1 / b i)) := by
      let u := q.val i - p.val i
      have hnpq (j) (hj : j ≠ i) : normalize p.val j = normalize q.val j := by dsimp only [normalize]; rw [hpq j hj]
      have hud : normalize q.val i - normalize p.val i = u / s i := by dsimp only [normalize, u]; ring
      have h := hEgood k ω ho (normalize p.val) (normalize q.val) i (hnorm _ hp) (hnorm _ hq) hnpq
        (sub_pos.mp (hud.symm ▸ div_pos hu (hs i)))
      rw [hdist, show π k (normalize p.val) = p from Subtype.ext (hback _ hp),
        show π k (normalize q.val) = q from Subtype.ext (hback _ hq), hud,
        div_le_iff₀ (show 0 < 2 * R by positivity)] at h
      have hscale : (u / s i) ^ a i * (2 * R) = u ^ a i := by
        rw [Real.div_rpow hu.le (hs i).le, hsa, div_mul_cancel₀ _ (by positivity : (2 : ℝ) * R ≠ 0)]
      have hphysical : dist (H ω p) (H ω q) ≤ D * t *
          (u ^ a i * Real.log (2 * s i / u) ^ (1 / b i)) := by
        refine h.trans_eq ?_
        rw [show 2 / (u / s i) = 2 * s i / u by field_simp, ← hscale]
        ring
      have hlog := log_radius_compare (ha i).1 (hb i) hRpos hu (hu'.trans (hrR i))
      have hbase : 0 ≤ Real.log (2 * R ^ (1 / a i) / u) ^ (1 / b i) :=
        Real.rpow_nonneg (Real.log_nonneg ((le_div_iff₀ hu).2 (by
          have huR := hu'.trans (hrR i)
          linarith only [hu, huR]))) _
      refine hphysical.trans ?_
      have hlog' := hlog.trans (mul_le_mul_of_nonneg_right (hLi i) hbase)
      have ht0 : 0 ≤ t := zero_le_one.trans ht
      convert mul_le_mul_of_nonneg_left hlog'
        (show 0 ≤ D * t * u ^ a i by positivity) using 1 <;> ring
    let W := fun i => (D * L) * t * (|y.val i - x.val i| ^ a i *
      Real.log (2 * R ^ (1 / a i) / |y.val i - x.val i|) ^ (1 / b i))
    let lifted := fun (z : ∀ i, Icc (low k i) (high k i)) =>
      (⟨fun i => (z i).val, fun i _ => hsub i ⟨(hl k i).trans (z i).property.1,
        (z i).property.2.trans (min_le_left _ _)⟩⟩ :
        ↥(chainingRectangle (fun i => (I i).val)))
    let x₀ : ∀ i, Icc (low k i) (high k i) := fun i => ⟨x.val i, hxk i⟩
    let y₀ : ∀ i, Icc (low k i) (high k i) := fun i => ⟨y.val i, hyk i⟩
    have hpath := rectangleChaining_coordinate_path (fun z => H ω (lifted z)) x₀ y₀ W
    rw [Finset.mul_sum]
    refine (hpath ?_).trans_eq rfl
    intro i z _
    let p := lifted (Function.update z i (x₀ i))
    let q := lifted (Function.update z i (y₀ i))
    have hp : box p.val := fun j => (Function.update z i (x₀ i) j).property
    have hq : box q.val := fun j => (Function.update z i (y₀ i) j).property
    have hsame (j : Fin d.val) (hj : j ≠ i) : p.val j = q.val j := by
      simp only [p, q, lifted, Function.update_of_ne hj]
    have hpi : p.val i = x.val i := by simp only [p, lifted, Function.update_self, x₀]
    have hqi : q.val i = y.val i := by simp only [q, lifted, Function.update_self, y₀]
    change dist (H ω p) (H ω q) ≤ W i
    by_cases h : x.val i ≤ y.val i
    · have habs := abs_of_nonneg (sub_nonneg.mpr h)
      simpa only [hpi, hqi, W, habs] using hcoord p q hp hq i hsame
        (by rw [hpi, hqi, ← habs]; exact (hxy i).1)
        (by rw [hpi, hqi, ← habs]; exact (hxy i).2)
    · have habs : |y.val i - x.val i| = x.val i - y.val i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      rw [dist_comm]
      simpa only [hpi, hqi, W, habs] using hcoord q p hq hp i (fun j hj => (hsame j hj).symm)
        (by rw [hpi, hqi, ← habs]; exact (hxy i).1)
        (by rw [hpi, hqi, ← habs]; exact (hxy i).2)

private theorem side_interior {I : Set ℝ} {b : ℝ} (hI : chainingSideLength I b) :
    Ioo (sInf I) (sInf I + b) ⊆ I := by
  obtain ⟨hconn, hbelow, habove, hb, hb0⟩ := hI
  have hne : I.Nonempty := by
    by_contra! h; exact hb0.ne' (by simpa [h] using hb)
  rw [hb, add_sub_cancel]
  exact IsConnected.Ioo_csInf_csSup_subset ⟨hne, hconn.isPreconnected⟩ hbelow habove

/-- Dunlap–Sørensen Lemma A.1 (`lem:chaining`) cites Dauvergne–Virág Lemma 3.3.
Here a dyadic normalized-cube argument supplies the estimate, KS-E51 supplies the
corrected rectangle covering, and exhaustion yields the stated supremum. -/
theorem rectangleChaining_tail_provider {d : ℕ} (hd : 0 < d)
    (α β : Fin d → ℝ) (hα : ∀ i, α i ∈ Ioo (0 : ℝ) 1) (hβ : ∀ i, 0 < β i)
    (c : ℝ) (hc : 0 < c) :
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧
      ∀ (I : Fin d → Set ℝ) (b r : Fin d → ℝ),
        (hI : ∀ i, chainingSideLength (I i) (b i)) →
        (hr : ∀ i, 0 < r i) →
        ∀ (C : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (H : Ω → C(↥(chainingRectangle I), ℝ)), (hH : Measurable H) →
          let d' : {d : ℕ // 0 < d} := ⟨d, hd⟩
          let I' := fun i => ⟨I i, (hI i).side⟩
          let α' := fun i => ⟨α i, hα i⟩
          let β' := fun i => ⟨β i, hβ i⟩
          let r' := fun i => ⟨r i, hr i⟩
          chainingIncrementPremise d' I' ⟨P, inferInstance⟩ ⟨H, hH⟩ α' β' r' C ⟨c, hc⟩ →
          ∀ m : ℝ, 0 ≤ m →
            P {ω | ENNReal.ofReal m ≤ rectangleChainingSup d' I' (H ω) α' β' r'} ≤
              ENNReal.ofReal
                (C * C₀ * Real.exp (-c₁ * m ^ (chainingExponent d' β')) *
                  ∏ i, (1 + b i / r i)) := by
  classical
  let d' : {d : ℕ // 0 < d} := ⟨d, hd⟩
  let α' : Fin d → Ioo (0 : ℝ) 1 := fun i => ⟨α i, hα i⟩
  let β' : Fin d → Ioi (0 : ℝ) := fun i => ⟨β i, hβ i⟩
  let β₀ := chainingExponent d' β'
  let j : Fin d := ⟨0, hd⟩
  have hfin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j, Finset.mem_univ j⟩
  have hβ₀ : 0 < β₀ := (Finset.lt_inf'_iff hfin).2 (fun i _ => hβ i)
  obtain ⟨D, A, γ, hD, hA, hγ, hclosed⟩ := closed_rectangle_good d' α' β' ⟨c, hc⟩
  let C₀ := max A (Real.exp γ)
  let c₁ := γ / (2 * D) ^ β₀
  refine ⟨C₀, c₁, hA.trans_le (le_max_left ..), by dsimp only [c₁]; positivity, ?_⟩
  intro I b r hI hr C Ω _ P _ H hH
  dsimp only
  intro hinc m hm
  let I' : Fin d → {J : Set ℝ // chainingSide J} := fun i => ⟨I i, (hI i).side⟩
  let r' : Fin d → Ioi (0 : ℝ) := fun i => ⟨r i, hr i⟩
  let a := fun i => sInf (I i)
  have hb (i : Fin d) := (hI i).2.2.2.2
  have hinside (i : Fin d) : Ioo (a i) (a i + b i) ⊆ I i := side_interior (hI i)
  have houtside (i : Fin d) : I i ⊆ Icc (a i) (a i + b i) := by
    have h := subset_Icc_csInf_csSup (hI i).2.1 (hI i).2.2.1
    rwa [show sSup (I i) = a i + b i by rw [(hI i).2.2.2.1]; dsimp only [a]; ring] at h
  have hC : 0 < C := hinc.1
  let T := ↥(chainingRectangle I)
  let B := ∏ i, (1 + b i / r i)
  have hB : 1 ≤ B := Finset.one_le_prod₀ fun i _ =>
    le_add_of_nonneg_right (div_nonneg (hb i).le (hr i).le)
  let t := m / (2 * D)
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  change P {ω | ENNReal.ofReal m ≤ rectangleChainingSup d' I' (H ω) α' β' r'} ≤
    ENNReal.ofReal (C * C₀ * Real.exp (-c₁ * m ^ β₀) * B)
  have hrate : -c₁ * m ^ β₀ = -γ * t ^ β₀ := by
    dsimp only [c₁, t]; rw [Real.div_rpow hm (by positivity)]; ring
  by_cases ht : 1 ≤ t
  · -- Exhaust the rectangle by nested closed subrectangles, using a shared contraction.
    let ε := fun n : ℕ => ((n : ℝ) + 3)⁻¹
    have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
    have hε' (n : ℕ) : 2 * ε n < 1 := by
      dsimp only [ε]
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hεmono : Antitone ε := fun n N h =>
      (inv_le_inv₀ (by positivity) (by positivity)).2 (add_le_add_left (by exact_mod_cast h) _)
    let l := fun n i => a i + ε n * b i
    let w := fun n i => (1 - 2 * ε n) * b i
    have hw (n : ℕ) (i : Fin d) : 0 ≤ w n i := mul_nonneg (sub_nonneg.mpr (hε' n).le) (hb i).le
    have hwle (n : ℕ) (i : Fin d) : w n i ≤ b i :=
      mul_le_of_le_one_left (hb i).le (sub_le_self _ (mul_nonneg (by norm_num) (hε n).le))
    have hu (n : ℕ) (i : Fin d) : l n i + w n i = a i + b i - ε n * b i := by dsimp only [l, w]; ring
    have hsub (n : ℕ) (i : Fin d) : Icc (l n i) (l n i + w n i) ⊆ I i := by
      intro x hx
      have hεb := mul_pos (hε n) (hb i)
      apply hinside i
      rw [hu] at hx
      exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ hεb) hx.1,
        hx.2.trans_lt (sub_lt_self _ hεb)⟩
    let V := chainingPairDomain (I := I) r
    let R := chainingRadius d' α' r'
    obtain ⟨hRpos, hrR⟩ := radius_bounds d' α' r'
    let E := fun n => {ω | ∃ (p q : T), (∀ i, p.val i ∈ Icc (l n i) (l n i + w n i)) ∧
      (∀ i, q.val i ∈ Icc (l n i) (l n i + w n i)) ∧ V p q ∧
      m / 2 * (∑ i, |q.val i - p.val i| ^ α i *
        Real.log (2 * R ^ (1 / α i) / |q.val i - p.val i|) ^ (1 / β i)) < dist (H ω p) (H ω q)}
    have hDt : D * t = m / 2 := by dsimp only [t]; field_simp
    have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (C * A * Real.exp (-γ * t ^ β₀) * B) := by
      obtain ⟨E', hE', hgood⟩ := hclosed I' r' P H hH C hinc (l n) (w n) (hw n) (hsub n) t ht
      refine (measure_mono ?_).trans (hE'.trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro ω ⟨p, q, hp, hq, hpq, hlt⟩
        by_contra hω
        have h := hgood ω hω p q hp hq hpq
        rw [hDt] at h
        exact (not_lt_of_ge h) hlt
      · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ =>
          add_nonneg zero_le_one (div_nonneg (hw n i) (hr i).le)) (fun i _ =>
          add_le_add_right (div_le_div_of_nonneg_right (hwle n i) (hr i).le) 1)) (by positivity)
    have hEmono : Monotone E := by
      intro n N hn ω
      rintro ⟨p, q, hp, hq, hpq, hab⟩
      have hs (i : Fin d) :
          Icc (l n i) (l n i + w n i) ⊆ Icc (l N i) (l N i + w N i) := by
        have he := mul_le_mul_of_nonneg_right (hεmono hn) (hb i).le
        apply Icc_subset_Icc (add_le_add_right he _)
        rw [hu, hu]
        exact sub_le_sub_left he _
      exact ⟨p, q, fun i => hs i (hp i), fun i => hs i (hq i), hpq, hab⟩
    -- Approximate each admissible pair while preserving the coordinate radius bounds.
    let f := fun (n : ℕ) (p : T) i => l n i + (1 - 2 * ε n) * (p.val i - a i)
    have hf (n : ℕ) (p : T) (i : Fin d) : f n p i ∈ Icc (l n i) (l n i + w n i) := by
      have hp := houtside i (p.property i (mem_univ i))
      have hk := sub_nonneg.mpr (hε' n).le
      refine ⟨le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr hp.1)), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2
        (hp.2.trans_eq (add_comm _ _))) hk) _
    let g := fun (n : ℕ) (p : T) => (⟨f n p, fun i _ => hsub n i (hf n p i)⟩ : T)
    have hlim (p : T) : Tendsto (fun n => g n p) atTop (𝓝 p) := by
      have he : Tendsto ε atTop (𝓝 0) := by
        apply tendsto_inv_atTop_zero.comp
        exact tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3))
          tendsto_natCast_atTop_atTop
      apply tendsto_subtype_rng.2
      apply tendsto_pi_nhds.2
      intro i
      have hl := ((tendsto_const_nhds (x := a i)).add (he.mul_const (b i))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (he.const_mul 2)).mul_const (p.val i - a i))
      simpa only [g, f, l, zero_mul, mul_zero, add_zero, sub_zero, one_mul, add_sub_cancel] using hl
    have hsubE : {ω | ENNReal.ofReal m ≤ rectangleChainingSup d' I' (H ω) α' β' r'} ⊆ ⋃ n, E n := by
      intro ω hω
      by_contra hbad
      have hpoint (p q : T) (hpq : V p q) :
          dist (H ω p) (H ω q) ≤ m / 2 * ∑ i, |q.val i - p.val i| ^ α i *
            Real.log (2 * R ^ (1 / α i) / |q.val i - p.val i|) ^ (1 / β i) := by
        have hval (z : T) (i : Fin d) := (continuous_apply i).continuousAt.tendsto.comp
          (tendsto_subtype_rng.1 (hlim z))
        refine le_of_tendsto_of_tendsto' (g := fun n => m / 2 *
          ∑ i, |(g n q).val i - (g n p).val i| ^ α i * Real.log (2 * R ^ (1 / α i) /
            |(g n q).val i - (g n p).val i|) ^ (1 / β i))
          (((H ω).continuous.continuousAt.tendsto.comp (hlim p)).dist
            ((H ω).continuous.continuousAt.tendsto.comp (hlim q)))
          ((tendsto_finsetSum _ fun i _ => ?_).const_mul (m / 2)) ?_
        · have hδ := ((hval q i).sub (hval p i)).abs
          have hlog := (tendsto_const_nhds.div hδ (hpq i).1.ne').log
            (div_pos (show 0 < 2 * R ^ (1 / α i) by positivity) (hpq i).1).ne'
          exact (hδ.rpow_const (.inr (hα i).1.le)).mul
            (hlog.rpow_const (.inr (div_nonneg zero_le_one (hβ i).le)))
        · intro n
          have hpq' : V (g n p) (g n q) := by
            intro i
            have he : (g n q).val i - (g n p).val i = (1 - 2 * ε n) * (q.val i - p.val i) := by
              dsimp only [g, f]; ring
            rw [he, abs_mul, abs_of_pos (sub_pos.mpr (hε' n))]
            exact ⟨mul_pos (sub_pos.mpr (hε' n)) (hpq i).1,
              (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans (hpq i).2⟩
          exact le_of_not_gt fun h => hbad (mem_iUnion.2 ⟨n, g n p, g n q, hf n p, hf n q, hpq', h⟩)
      have hsup : rectangleChainingSup d' I' (H ω) α' β' r' ≤ ENNReal.ofReal (m / 2) := by
        refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ENNReal.ofReal_le_ofReal ?_
        refine (div_le_iff₀ ?_).2 ?_
        · refine Finset.sum_pos (fun i _ => ?_) hfin
          have hu := (hpq i).1
          have huR := (hpq i).2.trans (hrR i)
          exact mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos
            (Real.log_pos ((lt_div_iff₀ hu).2 (by linarith only [hu, huR]))) _)
        · simpa only [Real.dist_eq, abs_sub_comm (H ω p)] using hpoint p q hpq
      have hmpos : 0 < m := (show (0 : ℝ) < 2 * D by positivity).trans_le
        (by simpa only [one_mul] using (le_div_iff₀ (show 0 < 2 * D by positivity)).1 ht)
      exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hmpos).2 (by linarith only [hmpos])))
        (hω.trans hsup)
    refine (measure_mono hsubE).trans ?_
    rw [hEmono.measure_iUnion, hrate]
    apply iSup_le
    intro n
    exact (hE n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left A _) hC.le) (by positivity)) (zero_le_one.trans hB)))
  · -- For small thresholds use the increment premise at zero to recover C ≥ 1.
    let p : T := ⟨fun i => a i + b i / 2, fun i _ => hinside i
      ⟨by linarith only [hb i], by linarith only [hb i]⟩⟩
    let u := min (r j) (b j / 4)
    have hu : 0 < u := lt_min (hr j) (by linarith only [hb j])
    have hq : p.val + u • chainingCoordinate j ∈ chainingRectangle I := by
      intro i _
      by_cases hi : i = j
      · subst i
        apply hinside j
        simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainingCoordinate, Pi.single_eq_same, mul_one]
        exact ⟨by linarith only [hb j, hu], by linarith only [hb j, min_le_right (r j) (b j / 4)]⟩
      · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chainingCoordinate, Pi.single_eq_of_ne hi,
          mul_zero, add_zero] using p.property i (mem_univ i)
    have hzero := hinc.2 j p ⟨u, hu, min_le_left _ _⟩ hq ⟨0, le_rfl⟩
    unfold chainingIncrementEvent at hzero
    have hC' : 1 ≤ C := by
      simpa only [ProbabilityMeasure.coe_mk, Subtype.coe_mk, zero_mul, abs_nonneg,
        ofPred_true, measure_univ, Real.zero_rpow (hβ j).ne',
        mul_zero, Real.exp_zero, mul_one, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hC.le] using hzero
    have htβ : t ^ β₀ ≤ 1 := Real.rpow_le_one ht0 (le_of_not_ge ht) hβ₀.le
    have hsmall : 1 ≤ C₀ * Real.exp (-γ * t ^ β₀) := by
      have h := Real.exp_le_exp.mpr (show -γ ≤ -γ * t ^ β₀ from by nlinarith only [mul_le_mul_of_nonneg_left htβ hγ.le])
      calc
        1 = Real.exp γ * Real.exp (-γ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul (le_max_right _ _) h (by positivity) (hA.trans_le (le_max_left ..)).le
    rw [hrate]
    exact prob_le_one.trans (by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc C]
      exact (one_le_mul_of_one_le_of_one_le hC' hsmall).trans
        (le_mul_of_one_le_right (by positivity) hB))
end PathLaws.KS
end
