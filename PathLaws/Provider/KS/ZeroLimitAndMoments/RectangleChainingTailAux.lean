module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Continuity
import PathLaws.KolmogorovChentsov.Chaining
import PathLaws.KolmogorovChentsov.DyadicCellTail
import PathLaws.KolmogorovChentsov.AnisotropicClippedMeshTelescoping

/-! Dyadic coordinate paths for Dunlap–Sørensen's Lemma A.1 (KS-E51). -/

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-- Coordinate telescoping for the normalized-cube argument for `lem:chaining`. -/
theorem rectangleChaining_coordinate_path {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    (F : (∀ i, A i) → ℝ) (x y : ∀ i, A i) (W : ι → ℝ)
    (h : ∀ (i : ι) (z : ∀ i, A i), (∀ j, z j = x j ∨ z j = y j) →
      dist (F (Function.update z i (x i))) (F (Function.update z i (y i))) ≤ W i) :
    dist (F x) (F y) ≤ ∑ i, W i := by
  have hstep (s : Finset ι) :
      dist (F x) (F (s.piecewise y x)) ≤ ∑ i ∈ s, W i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z := s.piecewise y x
      have hx : Function.update z i (x i) = z := by
        apply Function.update_eq_self_iff.2
        simp [z, hi]
      have hy : Function.update z i (y i) = (insert i s).piecewise y x :=
        (Finset.piecewise_insert s y x i).symm
      have hz : ∀ j, z j = x j ∨ z j = y j := by
        intro j
        by_cases hj : j ∈ s
        · exact Or.inr (Finset.piecewise_eq_of_mem _ _ _ hj)
        · exact Or.inl (Finset.piecewise_eq_of_notMem _ _ _ hj)
      rw [Finset.sum_insert hi]
      have he := h i z hz
      rw [hx, hy] at he
      exact (dist_triangle _ (F z) _).trans ((add_le_add ih he).trans_eq (add_comm _ _))
  simpa only [Finset.piecewise_univ] using hstep Finset.univ

private noncomputable def vertex {d : ℕ} (L k : Fin d → ℕ) : Fin d → ℝ :=
  fun i => (k i : ℝ) / 2 ^ L i

private theorem vertex_mem {d : ℕ} {L k : Fin d → ℕ}
    (hk : ∀ i, k i ≤ 2 ^ L i) (i : Fin d) : vertex L k i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by dsimp [vertex]; positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast hk i

private theorem vertex_update {d : ℕ} (L k : Fin d → ℕ) (i : Fin d) (a : ℕ) :
    vertex L (Function.update k i a) =
      Function.update (vertex L k) i ((a : ℝ) / 2 ^ L i) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [vertex]
  · simp [vertex, Function.update_of_ne h]

private theorem grid_path {d : ℕ} (F : (Fin d → ℝ) → ℝ) (L x y : Fin d → ℕ)
    (hx : ∀ i, x i ≤ 2 ^ L i) (hy : ∀ i, y i ≤ 2 ^ L i)
    (hxy : ∀ i, x i ≤ y i) (W : Fin d → ℝ)
    (hW : ∀ (k : Fin d → ℕ) (i : Fin d), (∀ j, k j ≤ 2 ^ L j) → k i < 2 ^ L i →
      dist (F (vertex L k)) (F (vertex L (Function.update k i (k i + 1)))) ≤ W i) :
    dist (F (vertex L x)) (F (vertex L y)) ≤ ∑ i, ((y i - x i : ℕ) : ℝ) * W i := by
  apply rectangleChaining_coordinate_path (F ∘ vertex L) x y
  intro i z hz
  have hzi (j : Fin d) : z j ≤ 2 ^ L j := by
    rcases hz j with h | h
    · rw [h]; exact hx j
    · rw [h]; exact hy j
  let chain := fun n : ℕ => F (vertex L (Function.update z i n))
  have hchain := dist_le_Ico_sum_of_dist_le (f := chain) (d := fun _ => W i) (hxy i) (by
    intro n _ hn
    have hbound (j : Fin d) : Function.update z i n j ≤ 2 ^ L j := by
      by_cases h : j = i
      · subst j
        simpa only [Function.update_self] using hn.le.trans (hy i)
      · simpa only [Function.update_of_ne h] using hzi j
    have he := hW (Function.update z i n) i hbound (by
      simpa only [Function.update_self] using hn.trans_le (hy i))
    simpa only [chain, Function.update_self, Function.update_idem, Nat.succ_eq_add_one] using he)
  simpa only [chain, Function.comp_apply, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] using hchain

private noncomputable def roundIndex (L : ℕ) (x : ℝ) : ℕ := ⌊x * 2 ^ L⌋₊

private theorem roundIndex_le (L : ℕ) {x : ℝ} (hx : x ≤ 1) : roundIndex L x ≤ 2 ^ L := by
  apply Nat.floor_le_of_le
  push_cast
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (2 : ℝ) ^ L)

private theorem embed_roundIndex (L k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    roundIndex L x * 2 ^ k ≤ roundIndex (L + k) x ∧
    roundIndex (L + k) x - roundIndex L x * 2 ^ k ≤ 2 ^ k := by
  have hlo : (roundIndex L x : ℝ) ≤ x * 2 ^ L := Nat.floor_le (by positivity)
  have hhi : x * 2 ^ L < (roundIndex L x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have h0 : roundIndex L x * 2 ^ k ≤ roundIndex (L + k) x := by
    apply Nat.le_floor
    push_cast
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlo hp.le
  have h1 : roundIndex (L + k) x ≤ (roundIndex L x + 1) * 2 ^ k := by
    apply Nat.floor_le_of_le
    push_cast
    rw [pow_add, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right hhi hp).le
  rw [Nat.add_mul, one_mul] at h1
  exact ⟨h0, Nat.sub_le_of_le_add (h1.trans_eq (add_comm _ _))⟩

private theorem roundIndex_dist (L : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hd : y - x ≤ 1 / (2 : ℝ) ^ L) :
    roundIndex L x ≤ roundIndex L y ∧ roundIndex L y - roundIndex L x ≤ 1 := by
  have hp : 0 < (2 : ℝ) ^ L := by positivity
  have h : y * 2 ^ L ≤ x * 2 ^ L + 1 := by
    have h' := (le_div_iff₀ hp).1 hd
    rwa [sub_mul, sub_le_iff_le_add, add_comm] at h'
  have h' := Nat.floor_mono h
  rw [← Nat.cast_one (R := ℝ), Nat.floor_add_natCast (mul_nonneg hx hp.le)] at h'
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hxy hp.le), Nat.sub_le_of_le_add (h'.trans_eq (add_comm _ _))⟩

private theorem round_tendsto {d : ℕ} (ρ : Fin d → ℕ) (hρ : ∀ i, 0 < ρ i)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Tendsto (fun n : ℕ => vertex (fun i => ρ i * n) (fun i => roundIndex (ρ i * n) (x i)))
      atTop (𝓝 x) := by
  apply tendsto_pi_nhds.2
  intro i
  have h0 : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ (ρ i * n)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hmul : Tendsto (fun n : ℕ => ρ i * n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (hρ i)) tendsto_id
    simpa only [one_div, inv_pow, Function.comp_def] using h.comp hmul
  have hlo (n : ℕ) : vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (x j)) i ≤ x i := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (ρ i * n))).2
    exact Nat.floor_le (mul_nonneg (hx i) (by positivity))
  have hhi (n : ℕ) : x i - 1 / (2 : ℝ) ^ (ρ i * n) ≤
      vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (x j)) i := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (ρ i * n))).2
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    exact (sub_le_iff_le_add.2 (Nat.lt_floor_add_one _).le)
  have hlim := (tendsto_const_nhds (x := x i)).sub h0
  rw [sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hhi hlo

private theorem summable_level_weight {q p : ℝ} (hq : 0 < q) (hq' : q < 1)
    : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p * q ^ n) := by
  let k := ⌈p⌉₊
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  have h := ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).comp_injective
    Nat.succ_injective).mul_right q⁻¹
  apply h.of_nonneg_of_le (fun n => by positivity)
  intro n
  have hpow : ((n : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n)) (Nat.le_ceil p)
  change ((n : ℝ) + 1) ^ p * q ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ k * q ^ (n + 1) * q⁻¹
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne',
    mul_one]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

private noncomputable def levelWeight (q p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ p * q ^ n

private theorem levelWeight_tail {q p : ℝ} (hq : 0 < q) (hq' : q < 1) (hp : 0 ≤ p) (n : ℕ) :
    (∑' j : ℕ, levelWeight q p (n + j)) ≤ levelWeight q p n * ∑' j : ℕ, levelWeight q p j := by
  have h : Summable (levelWeight q p) := summable_level_weight hq hq'
  rw [← h.tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (h.comp_injective (fun _ _ h => Nat.add_left_cancel h)) (h.mul_left _)
  intro j
  have hj : ((n + j : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((j : ℝ) + 1) := by
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j)]
  have hpow := Real.rpow_le_rpow (by positivity) hj hp
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
  unfold levelWeight
  rw [pow_add, mul_mul_mul_comm (((n : ℝ) + 1) ^ p)]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

private theorem levelWeight_compare {q Q p P : ℝ} (hq : 0 < q) (hQ : q < Q) (hP : 0 ≤ P) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, levelWeight q p n ≤ B * levelWeight Q P n := by
  have hQ0 := hq.trans hQ
  let s := q / Q
  have hs : 0 < s := div_pos hq hQ0
  have hs' : s < 1 := (div_lt_one hQ0).2 hQ
  have hsum : Summable (levelWeight s p) := summable_level_weight hs hs'
  have hs0 (j : ℕ) : 0 ≤ levelWeight s p j := by unfold levelWeight; positivity
  have hsum0 : 0 ≤ ∑' j, levelWeight s p j := tsum_nonneg hs0
  refine ⟨1 + ∑' j, levelWeight s p j, add_pos_of_pos_of_nonneg zero_lt_one hsum0, fun n => ?_⟩
  have hn := hsum.le_tsum n (fun j _ => hs0 j)
  have hpoly : 1 ≤ ((n : ℝ) + 1) ^ P := Real.one_le_rpow
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) hP
  have hbase : levelWeight q p n = levelWeight s p n * Q ^ n := by
    unfold levelWeight s
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hQ0.ne')]
  rw [hbase]
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  unfold levelWeight
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (add_nonneg zero_le_one hsum0) hpoly)

private theorem mesh_power (ρ n : ℕ) (a : ℝ) :
    (1 / (2 : ℝ) ^ (ρ * n)) ^ a = ((2 : ℝ) ^ (-((ρ : ℝ) * a))) ^ n := by
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  push_cast
  ring

private theorem log_scale {a p u : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ n : ℕ, u ≤ 1 / (2 : ℝ) ^ n ∧
      levelWeight ((2 : ℝ) ^ (-a)) p n ≤
        ((2 : ℝ) ^ a * (Real.log 2)⁻¹ ^ p) * (u ^ a * Real.log (2 / u) ^ p) := by
  obtain ⟨n, hlo, hhi⟩ := PathLaws.exists_scale_of_pos_of_le hu hu'
  refine ⟨n, hhi, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := PathLaws.clipped_level_le_log_ratio 1 u n hu (by
    simpa only [one_mul, one_div, inv_pow] using hhi)
  have hp' : (n : ℝ) + 1 ≤ (Real.log 2)⁻¹ * Real.log (2 / u) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hlog2]
    simpa only [mul_one] using hlog
  have hw := Real.rpow_le_rpow (by positivity) hp' hp
  rw [Real.mul_rpow (by positivity) (Real.log_nonneg ((le_div_iff₀ hu).2 (by linarith only [hu'])))] at hw
  have hmesh : 1 / (2 : ℝ) ^ n ≤ 2 * u := by
    have h := mul_lt_mul_of_pos_left hlo (show (0 : ℝ) < 2 by norm_num)
    have he : 2 * (1 / (2 : ℝ) ^ (n + 1)) = 1 / (2 : ℝ) ^ n := by
      rw [pow_succ']; field_simp
    exact (he ▸ h).le
  have hdecay := Real.rpow_le_rpow (by positivity) hmesh ha
  rw [Real.mul_rpow (by norm_num) hu.le] at hdecay
  have he : (1 / (2 : ℝ) ^ n) ^ a = ((2 : ℝ) ^ (-a)) ^ n := by
    simpa only [one_mul, Nat.cast_one] using mesh_power 1 n a
  rw [he] at hdecay
  unfold levelWeight
  calc
    _ ≤ _ := mul_le_mul hw hdecay (by positivity)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Real.log_nonneg
        ((le_div_iff₀ hu).2 (by linarith only [hu']))) _))
    _ = _ := by ring

private theorem round_step {d : ℕ} (ρ : Fin d → ℕ) (F : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (n : ℕ) (W : Fin d → ℝ)
    (hW0 : ∀ j, 0 ≤ W j)
    (hW : ∀ (k : Fin d → ℕ) (j : Fin d), (∀ l, k l ≤ 2 ^ (ρ l * (n + 1))) →
      k j < 2 ^ (ρ j * (n + 1)) →
      dist (F (vertex (fun l => ρ l * (n + 1)) k))
        (F (vertex (fun l => ρ l * (n + 1)) (Function.update k j (k j + 1)))) ≤ W j) :
    dist (F (vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (x j))))
      (F (vertex (fun j => ρ j * (n + 1)) (fun j => roundIndex (ρ j * (n + 1)) (x j))))
      ≤ ∑ j, (2 : ℝ) ^ (ρ j) * W j := by
  let k := fun j => roundIndex (ρ j * n) (x j) * 2 ^ ρ j
  let l := fun j => roundIndex (ρ j * (n + 1)) (x j)
  have hkl (j : Fin d) : k j ≤ l j ∧ l j - k j ≤ 2 ^ ρ j := by
    simpa only [k, l, Nat.mul_succ] using embed_roundIndex (ρ j * n) (ρ j) (hx j).1
  have hl (j : Fin d) : l j ≤ 2 ^ (ρ j * (n + 1)) := roundIndex_le _ (hx j).2
  have he : vertex (fun j => ρ j * (n + 1)) k =
      vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (x j)) := by
    ext j
    dsimp only [vertex, k]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_succ, pow_add,
      mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ ρ j ≠ 0)]
  rw [← he]
  exact (grid_path F _ k l (fun j => (hkl j).1.trans (hl j)) hl (fun j => (hkl j).1) W hW).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast (hkl j).2) (hW0 j))

private theorem round_bridge {d : ℕ} {i : Fin d} (ρ : Fin d → ℕ) (hi : ρ i = 1)
    (F : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ)
    (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1)
    (hxy : ∀ j, j ≠ i → x j = y j) (hord : x i ≤ y i)
    (n : ℕ) (hn : y i - x i ≤ 1 / (2 : ℝ) ^ n) (W : Fin d → ℝ) (hW0 : ∀ j, 0 ≤ W j)
    (hW : ∀ (k : Fin d → ℕ) (j : Fin d), (∀ l, k l ≤ 2 ^ (ρ l * n)) → k j < 2 ^ (ρ j * n) →
      dist (F (vertex (fun l => ρ l * n) k))
        (F (vertex (fun l => ρ l * n) (Function.update k j (k j + 1)))) ≤ W j) :
    dist (F (vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (x j))))
      (F (vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (y j)))) ≤ W i := by
  let k := fun j => roundIndex (ρ j * n) (x j)
  let l := fun j => roundIndex (ρ j * n) (y j)
  have hkl : k i ≤ l i ∧ l i - k i ≤ 1 := by
    simpa only [k, l, hi, one_mul] using roundIndex_dist n (hx i).1 hord hn
  have he (j : Fin d) (hj : j ≠ i) : k j = l j := by dsimp only [k, l]; rw [hxy j hj]
  refine (grid_path F _ k l (fun j => roundIndex_le _ (hx j).2) (fun j => roundIndex_le _ (hy j).2)
    (fun j => by
      by_cases hj : j = i
      · subst j; exact hkl.1
      · exact (he j hj).le) W hW).trans ?_
  rw [Finset.sum_eq_single i]
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl.2) (hW0 i)).trans_eq (one_mul _)
  · intro j _ hj
    rw [he j hj, Nat.sub_self, Nat.cast_zero, zero_mul]
  · simp

private theorem dyadic_coordinate {d : ℕ} (i : Fin d) (ρ : Fin d → ℕ) (hρ : ∀ j, 0 < ρ j)
    (hi : ρ i = 1) (a p w : Fin d → ℝ) (ha : ∀ j, 0 < a j) (hp : ∀ j, 0 ≤ p j)
    (hw : ∀ j, 0 ≤ w j) (hρa : ∀ j, j ≠ i → a i < (ρ j : ℝ) * a j) :
    ∃ D : ℝ, 0 < D ∧ ∀ (F : (Fin d → ℝ) → ℝ), Continuous F → ∀ (t : ℝ), 0 ≤ t →
      (∀ n (k : Fin d → ℕ) (j : Fin d), (∀ l, k l ≤ 2 ^ (ρ l * n)) →
        k j < 2 ^ (ρ j * n) →
        dist (F (vertex (fun l => ρ l * n) k))
          (F (vertex (fun l => ρ l * n) (Function.update k j (k j + 1)))) ≤
          t * w j * levelWeight ((2 : ℝ) ^ (-((ρ j : ℝ) * a j))) (p j) n) →
      ∀ x y, (∀ j, x j ∈ Icc (0 : ℝ) 1) → (∀ j, y j ∈ Icc (0 : ℝ) 1) →
        (∀ j, j ≠ i → x j = y j) → x i < y i →
        dist (F x) (F y) ≤ D * t * ((y i - x i) ^ a i * Real.log (2 / (y i - x i)) ^ p i) := by
  let q := (2 : ℝ) ^ (-a i)
  let v := levelWeight q (p i)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (ha i))
  have hv : Summable v := summable_level_weight hq hq'
  have hv0 (n : ℕ) : 0 ≤ v n := by dsimp [v, levelWeight]; positivity
  have hcompare (j : Fin d) : ∃ B : ℝ, 0 < B ∧ ∀ n,
      levelWeight ((2 : ℝ) ^ (-((ρ j : ℝ) * a j))) (p j) n ≤ B * v n := by
    by_cases hj : j = i
    · subst j
      refine ⟨1, zero_lt_one, fun n => ?_⟩
      simp only [hi, Nat.cast_one, one_mul, v, q, le_refl]
    · exact levelWeight_compare (by positivity)
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg (hρa j hj))) (hp i)
  choose B hB hcompare using hcompare
  let S := ∑ j, (2 : ℝ) ^ ρ j * w j * B j
  let T := ∑' j, v j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hw j)) (hB j).le
  have hT : 0 ≤ T := tsum_nonneg hv0
  let L := (2 : ℝ) ^ a i * (Real.log 2)⁻¹ ^ p i
  have hL : 0 < L := mul_pos (by positivity)
    (Real.rpow_pos_of_pos (inv_pos.mpr (Real.log_pos (by norm_num))) _)
  have hwi0 := hw i
  have hD : 0 < 1 + 2 * S * T + w i := by positivity
  refine ⟨(1 + 2 * S * T + w i) * L, mul_pos hD hL, ?_⟩
  intro F hF t ht hEdge x y hx hy hxy hlt
  let u := y i - x i
  have hu : 0 < u := sub_pos.mpr hlt
  have hu1 : u ≤ 1 := sub_le_iff_le_add.2 ((hy i).2.trans (le_add_of_nonneg_right (hx i).1))
  obtain ⟨n, hn, hlog⟩ := log_scale (ha i).le (hp i) hu hu1
  let W := fun n j => t * w j * levelWeight ((2 : ℝ) ^ (-((ρ j : ℝ) * a j))) (p j) n
  have hW0 (n : ℕ) (j : Fin d) : 0 ≤ W n j :=
    mul_nonneg (mul_nonneg ht (hw j)) (by unfold levelWeight; positivity)
  let R := fun (z : Fin d → ℝ) (n : ℕ) =>
    F (vertex (fun j => ρ j * n) (fun j => roundIndex (ρ j * n) (z j)))
  -- Telescoping the rounding of each endpoint gives the fine-scale contribution.
  have herr (z : Fin d → ℝ) (hz : ∀ j, z j ∈ Icc (0 : ℝ) 1) :
      dist (R z n) (F z) ≤ t * S * T * v n := by
    have hlim : Tendsto (R z) atTop (𝓝 (F z)) :=
      hF.continuousAt.tendsto.comp (round_tendsto ρ hρ z (fun j => (hz j).1))
    have hstep (k : ℕ) : dist (R z k) (R z (k + 1)) ≤ (t * S) * v (k + 1) := by
      refine (round_step ρ F z hz k (W (k + 1)) (hW0 _) (hEdge _)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (hcompare j (k + 1))
        (show 0 ≤ (2 : ℝ) ^ ρ j * (t * w j) from mul_nonneg (by positivity) (mul_nonneg ht (hw j)))
      dsimp only [W]
      convert h using 1 <;> ring
    have h := dist_le_tsum_of_dist_le_of_tendsto _ hstep
      ((hv.comp_injective Nat.succ_injective).mul_left (t * S)) hlim n
    have htS : 0 ≤ t * S := mul_nonneg ht hS
    have hvshift : Summable (fun k : ℕ => v (n + (k + 1))) :=
      hv.comp_injective (fun _ _ h => Nat.succ.inj (Nat.add_left_cancel h))
    simp_rw [Nat.add_assoc] at h
    rw [hvshift.tsum_mul_left] at h
    refine h.trans ?_
    have hshift : (∑' k : ℕ, v (n + (k + 1))) ≤ ∑' k : ℕ, v (n + k) := by
      have hsn : Summable (fun k : ℕ => v (n + k)) :=
        hv.comp_injective (fun _ _ h => Nat.add_left_cancel h)
      have hs := hsn.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at hs
      exact
        (le_add_of_nonneg_left (hv0 (n + 0))).trans_eq hs
    exact (mul_le_mul_of_nonneg_left (hshift.trans (levelWeight_tail hq hq' (hp i) n)) htS).trans_eq
      (by ring)
  -- Only coordinate i changes between the two rounded endpoints at the starting level.
  have hbridge := round_bridge ρ hi F x y hx hy hxy hlt.le n hn (W n) (hW0 n) (hEdge n)
  change dist (R x n) (R y n) ≤ W n i at hbridge
  have hwi : W n i = t * w i * v n := by simp only [W, v, hi, Nat.cast_one, one_mul, q]
  have htotal : dist (F x) (F y) ≤ (1 + 2 * S * T + w i) * t * v n := by
    have htri := dist_triangle4 (F x) (R x n) (R y n) (F y)
    rw [dist_comm (F x) (R x n)] at htri
    rw [hwi] at hbridge
    nlinarith only [htri, herr x hx, herr y hy, hbridge, mul_nonneg ht (hv0 n)]
  exact htotal.trans ((mul_le_mul_of_nonneg_left hlog (mul_nonneg hD.le ht)).trans_eq (by ring))

/-- The finite union bound for bad edges in the normalized-cube argument for `lem:chaining`. -/
theorem rectangleChaining_measure_iUnion {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (E : ι → Set Ω) {A : ℝ}
    (h : ∀ i, P (E i) ≤ ENNReal.ofReal A) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * A) := by
  refine (measure_iUnion_fintype_le P E).trans ?_
  calc
    _ ≤ ∑ _ : ι, ENNReal.ofReal A := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul
      (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem count_vertices {d : ℕ} (ρ : Fin d → ℕ) (K n : ℕ) (hK : ∀ i, ρ i ≤ K)
    (hK0 : 0 < K) :
    Fintype.card (∀ i, Fin (2 ^ (ρ i * n) + 1)) ≤ 2 ^ (K * d * (n + 1)) := by
  rw [Fintype.card_pi]
  have h (i : Fin d) : Fintype.card (Fin (2 ^ (ρ i * n) + 1)) ≤ 2 ^ (K * (n + 1)) := by
    rw [Fintype.card_fin]
    calc
      _ ≤ 2 ^ (ρ i * n + 1) := by
        rw [pow_succ, Nat.mul_two]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (by rw [Nat.mul_succ]; exact Nat.add_le_add (Nat.mul_le_mul_right n (hK i)) hK0)
  calc
    _ ≤ ∏ _ : Fin d, 2 ^ (K * (n + 1)) := Finset.prod_le_prod fun i _ => h i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
                congr 1
                ac_rfl

private theorem level_probability {b β c B t : ℝ} (hβ : 0 < β) (hb : b ≤ β) (hc : 0 < c)
    (hB : 0 < B) (ht : 1 ≤ t) (n : ℕ) :
    Real.exp (-c * (t * (B * ((n : ℝ) + 1)) ^ (1 / β)) ^ β) ≤
      Real.exp (-(c * B / 2) * t ^ b) * Real.exp (-(c * B / 2) * ((n : ℝ) + 1)) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hn1 : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [Real.mul_rpow ht0 (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hβ.ne', Real.rpow_one]
  have h1 : t ^ b ≤ t ^ β := Real.rpow_le_rpow_of_exponent_le ht hb
  have h2 : 1 ≤ t ^ β := Real.one_le_rpow ht hβ.le
  calc
    _ = Real.exp (-(c * B) * t ^ β * ((n : ℝ) + 1)) := by congr 1; ring
    _ ≤ Real.exp (-(c * B / 2) * t ^ β) *
        Real.exp (-(c * B / 2) * ((n : ℝ) + 1)) :=
      PathLaws.exp_neg_mul_le_split (by positivity) h2 hn1
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      exact mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr (by positivity)))) (Real.exp_pos _).le

/-- Dunlap–Sørensen cite Dauvergne–Virág Lemma 3.3 for `lem:chaining`. This
normalized-cube estimate supplies its own dyadic derivation, with coordinate bounds
outside the countable union of bad edges. -/
theorem rectangleChaining_unit_cube {d : ℕ} (hd : 0 < d)
    (a β : Fin d → ℝ) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1) (hβ : ∀ i, 0 < β i)
    (b : ℝ) (hb : ∀ i, b ≤ β i) (c : ℝ) (hc : 0 < c) :
    ∃ D A γ : ℝ, 0 < D ∧ 0 < A ∧ 0 < γ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → (Fin d → ℝ) → ℝ)
        (C : ℝ), 0 < C → (∀ ω, Continuous (F ω)) →
        (∀ (x : Fin d → ℝ) (i : Fin d) (y : ℝ), (∀ j, x j ∈ Icc (0 : ℝ) 1) →
          y ∈ Icc (0 : ℝ) 1 → x i < y → ∀ m : ℝ, 0 < m →
            P {ω | m * (y - x i) ^ a i ≤ dist (F ω x) (F ω (Function.update x i y))} ≤
              ENNReal.ofReal (C * Real.exp (-c * m ^ β i))) →
        ∀ t : ℝ, 1 ≤ t → ∃ E : Set Ω,
          P E ≤ ENNReal.ofReal (C * A * Real.exp (-γ * t ^ b)) ∧
          ∀ ω ∉ E, ∀ (x y : Fin d → ℝ) (i : Fin d),
            (∀ j, x j ∈ Icc (0 : ℝ) 1) → (∀ j, y j ∈ Icc (0 : ℝ) 1) →
            (∀ j, j ≠ i → x j = y j) → x i < y i →
            dist (F ω x) (F ω y) ≤ D * t *
              ((y i - x i) ^ a i * Real.log (2 / (y i - x i)) ^ (1 / β i)) := by
  let K := 1 + ∑ j, ⌈1 / a j⌉₊
  let ρ := fun i j : Fin d => if j = i then 1 else K
  have hK : 0 < K := Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)
  have hρ (i j : Fin d) : 0 < ρ i j := by dsimp [ρ]; split <;> omega
  have hρK (i j : Fin d) : ρ i j ≤ K := by dsimp [ρ]; split <;> omega
  have hρa (i j : Fin d) (hij : j ≠ i) : a i < (ρ i j : ℝ) * a j := by
    have hk : ⌈1 / a j⌉₊ ≤ ∑ k, ⌈1 / a k⌉₊ := Finset.single_le_sum (f := fun k => ⌈1 / a k⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hcj : (⌈1 / a j⌉₊ : ℝ) < K := by
      dsimp only [K]; exact_mod_cast (Nat.lt_succ_of_le hk).trans_le (by omega : _ ≤ 1 + _)
    have hja := (div_lt_iff₀ (ha j).1).1 ((Nat.le_ceil _).trans_lt hcj)
    simpa only [ρ, ite_eq_right hij] using (ha i).2.trans hja
  let M := K * d
  let γ := (M : ℝ) * Real.log 2 + 1
  let B := 2 * γ / c
  have hγ : 0 < γ := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) zero_lt_one
  have hB : 0 < B := div_pos (mul_pos (by norm_num) hγ) hc
  have hγB : c * B / 2 = γ := by dsimp [B]; field_simp
  let p := fun j => 1 / β j
  let w := fun j => B ^ p j
  have hD (i : Fin d) := dyadic_coordinate i (ρ i) (hρ i) (ite_eq_left rfl) a p w
    (fun j => (ha j).1) (fun j => div_nonneg zero_le_one (hβ j).le)
    (fun j => Real.rpow_nonneg hB.le _) (hρa i)
  choose D hD0 hD using hD
  let D₀ := ∑ j, D j
  have hDle (i : Fin d) : D i ≤ D₀ :=
    Finset.single_le_sum (fun j _ => (hD0 j).le) (Finset.mem_univ i)
  have hDpos : 0 < D₀ := (hD0 ⟨0, hd⟩).trans_le (hDle ⟨0, hd⟩)
  let q := Real.exp (-1)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let A := (d : ℝ) ^ 2 * (1 - q)⁻¹
  have hA : 0 < A := mul_pos (pow_pos (by exact_mod_cast hd) _) (inv_pos.mpr (sub_pos.mpr hq'))
  refine ⟨D₀, A, γ, hDpos, hA, hγ, ?_⟩
  intro Ω _ P F C hC hF hinc t ht
  let Kₙ := fun n i => ∀ j, Fin (2 ^ (ρ i j * n) + 1)
  let e := fun n i j (k : Kₙ n i) =>
    let L := fun l => ρ i l * n
    let v := fun l => (k l).val
    {ω | v j < 2 ^ L j ∧ t * (B * ((n : ℝ) + 1)) ^ p j * (1 / (2 : ℝ) ^ L j) ^ a j ≤
      dist (F ω (vertex L v)) (F ω (vertex L (Function.update v j (v j + 1))))}
  let E := ⋃ n, ⋃ i, ⋃ j, ⋃ k, e n i j k
  let U := C * Real.exp (-γ * t ^ b)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  -- Count the edges at each scale and retain the summable exponential factor.
  have he (n i j) (k : Kₙ n i) :
      P (e n i j k) ≤ ENNReal.ofReal (U * Real.exp (-γ * ((n : ℝ) + 1))) := by
    let L := fun l => ρ i l * n
    let v := fun l => (k l).val
    by_cases hk : v j < 2 ^ L j
    · have hv (l : Fin d) : v l ≤ 2 ^ L l := Nat.lt_succ_iff.mp (k l).isLt
      let y := ((v j + 1 : ℕ) : ℝ) / 2 ^ L j
      have hv' (l : Fin d) : Function.update v j (v j + 1) l ≤ 2 ^ L l := by
        by_cases hl : l = j
        · subst l; simpa only [Function.update_self] using Nat.succ_le_of_lt hk
        · simpa only [Function.update_of_ne hl] using hv l
      have hy : y ∈ Icc (0 : ℝ) 1 := by
        simpa only [vertex, Function.update_self, y] using vertex_mem hv' j
      have hdist : y - vertex L v j = 1 / (2 : ℝ) ^ L j := by
        simp only [y, vertex, Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]
      have hpos : vertex L v j < y := sub_pos.mp (hdist.symm ▸ by positivity)
      have h := hinc (vertex L v) j y (vertex_mem hv) hy hpos
        (t * (B * ((n : ℝ) + 1)) ^ p j) (mul_pos (zero_lt_one.trans_le ht) (by positivity))
      rw [hdist, ← vertex_update] at h
      refine (le_trans (measure_mono ?_) h).trans (ENNReal.ofReal_le_ofReal ?_)
      · intro ω hω
        exact hω.2
      · dsimp only [U, p]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hγB ▸ level_probability (hβ j) (hb j) hc hB ht n) hC.le
    · have hempty : e n i j k = ∅ := by
        ext ω
        change (v j < 2 ^ L j ∧ _) ↔ False
        exact ⟨fun h => hk h.1, False.elim⟩
      rw [hempty, measure_empty]
      exact zero_le
  have hlevel (n : ℕ) :
      P (⋃ i, ⋃ j, ⋃ k, e n i j k) ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * U * q ^ n) := by
    have hk (i j : Fin d) : P (⋃ k, e n i j k) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (M * (n + 1)) * (U * Real.exp (-γ * ((n : ℝ) + 1)))) :=
      (rectangleChaining_measure_iUnion P _ (he n i j)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by exact_mod_cast count_vertices (ρ i) K n (hρK i) hK) (by positivity)))
    have hj (i : Fin d) := rectangleChaining_measure_iUnion P _ (hk i)
    have h := rectangleChaining_measure_iUnion P _ hj
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Fintype.card_fin]
    have hpow : (2 : ℝ) ^ (M * (n + 1)) = Real.exp (((M * (n + 1) : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have heq : ((M * (n + 1) : ℕ) : ℝ) * Real.log 2 - γ * ((n : ℝ) + 1) =
        -(n : ℝ) - 1 := by dsimp [γ]; push_cast; ring
    have hdecay : (2 : ℝ) ^ (M * (n + 1)) * Real.exp (-γ * ((n : ℝ) + 1)) ≤ q ^ n := by
      rw [hpow, ← Real.exp_add, show -γ * ((n : ℝ) + 1) = -(γ * ((n : ℝ) + 1)) by ring,
        ← sub_eq_add_neg, heq, show q = Real.exp (-1) from rfl, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      _ = (d : ℝ) ^ 2 * U * ((2 : ℝ) ^ (M * (n + 1)) * Real.exp (-γ * ((n : ℝ) + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdecay (by positivity)
  refine ⟨E, (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hlevel).trans ?_), ?_⟩
  · have hsum := summable_geometric_of_lt_one hq.le hq'
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left _),
      hsum.tsum_mul_left, tsum_geometric_of_lt_one hq.le hq']
    apply ENNReal.ofReal_le_ofReal
    dsimp [A, U]
    ring_nf
    exact le_rfl
  · intro ω hω x y i hx hy hxy hlt
    have hedges (n : ℕ) (k : Fin d → ℕ) (j : Fin d)
        (hk : ∀ l, k l ≤ 2 ^ (ρ i l * n)) (hj : k j < 2 ^ (ρ i j * n)) :
        dist (F ω (vertex (fun l => ρ i l * n) k))
          (F ω (vertex (fun l => ρ i l * n) (Function.update k j (k j + 1)))) ≤
          t * w j * levelWeight ((2 : ℝ) ^ (-((ρ i j : ℝ) * a j))) (p j) n := by
      let v : Kₙ n i := fun l => ⟨k l, Nat.lt_succ_iff.mpr (hk l)⟩
      have hm : ω ∉ e n i j v := fun he => hω
        (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨v, he⟩⟩⟩⟩)
      have h := le_of_lt (lt_of_not_ge (fun hge => hm ⟨hj, hge⟩))
      dsimp only [w, levelWeight]
      rw [Real.mul_rpow hB.le (by positivity), mesh_power, mul_assoc t] at h
      simpa only [v, mul_assoc] using h
    exact (hD i (F ω) (hF ω) t (zero_le_one.trans ht) hedges x y hx hy hxy hlt).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDle i) (zero_le_one.trans ht))
        (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _) (Real.rpow_nonneg
          (Real.log_nonneg ((le_div_iff₀ (sub_pos.mpr hlt)).2 (by linarith only [(hx i).1, (hy i).2]))) _)))


end PathLaws.KS

end
