module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
open Set
namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.9, (36): a Lipschitz majorant agreeing with the
wall at the endpoints gives the uniform wall bound used for the raised tubes. -/
theorem ch_wall_bound {l r : ℝ} (hlr : l < r) {K : NNReal} {n : ℕ}
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f g : C(Icc l r, ℝ)) (hg : LipschitzWith K g)
    (hfg : ∀ t, f t ≤ g t)
    (hleft : g ⟨l, ⟨le_rfl, hlr.le⟩⟩ = f ⟨l, ⟨le_rfl, hlr.le⟩⟩)
    (hright : g ⟨r, ⟨hlr.le, le_rfl⟩⟩ = f ⟨r, ⟨hlr.le, le_rfl⟩⟩)
    (hxwall : f ⟨l, ⟨le_rfl, hlr.le⟩⟩ ≤ x 0)
    (hywall : f ⟨r, ⟨hlr.le, le_rfl⟩⟩ ≤ y 0) :
    ∀ t, f t ≤ max (x (Fin.last n)) (y (Fin.last n)) + (K : ℝ) * (r - l) := by
  intro t
  -- Compare the majorant at t with its value at the left endpoint.
  have hd := hg.dist_le_mul t ⟨l, ⟨le_rfl, hlr.le⟩⟩
  have hdist : dist t (⟨l, ⟨le_rfl, hlr.le⟩⟩ : Icc l r) ≤ r - l := by
    change |(t : ℝ) - l| ≤ r - l
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
    linarith [t.property.2]
  have hscale := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
  rw [Real.dist_eq] at hd
  have hval := (abs_le.mp hd).2
  have htop := hx.monotone (Fin.le_last (0 : Fin (n + 1)))
  have hd' := hg.dist_le_mul t ⟨r, ⟨hlr.le, le_rfl⟩⟩
  have hdist' : dist t (⟨r, ⟨hlr.le, le_rfl⟩⟩ : Icc l r) ≤ r - l := by
    change |(t : ℝ) - r| ≤ r - l
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    linarith [t.property.1]
  have hscale' := mul_le_mul_of_nonneg_left hdist' K.coe_nonneg
  rw [Real.dist_eq] at hd'
  have hval' := (abs_le.mp hd').2
  rw [hright] at hval'
  have htop' := hy.monotone (Fin.le_last (0 : Fin (n + 1)))
  have hrightbound : f t ≤ y (Fin.last n) + (K : ℝ) * (r - l) := by
    linarith [hfg t]
  calc
    f t ≤ g t := hfg t
    _ ≤ f ⟨l, ⟨le_rfl, hlr.le⟩⟩ + (K : ℝ) * (r - l) := by
      rw [hleft] at hval
      linarith
    _ ≤ max (x (Fin.last n)) (y (Fin.last n)) + (K : ℝ) * (r - l) := by
      linarith [hrightbound, le_max_left (x (Fin.last n)) (y (Fin.last n)),
        le_max_right (x (Fin.last n)) (y (Fin.last n))]

/-- Corwin–Hammond Lemma 5.9, (36)–(37): the common raised endpoints dominate the original endpoints and the disjoint tubes imply strict ordering and wall avoidance. -/
theorem ch_raised_bridge_tubes {l r K : ℝ} (hlr : l < r) (hK : 0 ≤ K)
    {n : ℕ} (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (f : C(Icc l r, ℝ))
    (hwall : ∀ t, f t ≤ max (x (Fin.last n)) (y (Fin.last n)) + K*(r-l)) :
    let z (i : Fin (n+1)) := max (x (Fin.last n)) (y (Fin.last n)) + K*(r-l) +
      (2*(i.val : ℝ)+1)*Real.sqrt (r-l)
    StrictMono z ∧ (∀ i, x i ≤ z i ∧ y i ≤ z i) ∧
      ∀ (P : Fin (n+1) → C(Icc l r, ℝ)),
        (∀ i t, |P i t - z i| < Real.sqrt (r-l)) →
        (∀ t, StrictMono (fun i => P i t)) ∧ ∀ i t, f t < P i t := by
  have hs : 0 < Real.sqrt (r - l) := Real.sqrt_pos.2 (sub_pos.mpr hlr)
  have hKd : 0 ≤ K * (r - l) :=
    mul_nonneg hK (sub_nonneg.mpr hlr.le)
  -- Place the centers at odd multiples of the tube radius above the wall bound.
  let z : Fin (n + 1) → ℝ := fun i =>
    max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) +
      (2 * (i.val : ℝ) + 1) * Real.sqrt (r - l)
  change StrictMono z ∧ (∀ i, x i ≤ z i ∧ y i ≤ z i) ∧
    ∀ (P : Fin (n + 1) → C(Icc l r, ℝ)),
      (∀ i t, |P i t - z i| < Real.sqrt (r - l)) →
      (∀ t, StrictMono (fun i => P i t)) ∧ ∀ i t, f t < P i t
  have hz : StrictMono z := by
    intro i j hij
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast (show i.val < j.val from hij)
    have hcoef : 2 * (i.val : ℝ) + 1 < 2 * (j.val : ℝ) + 1 := by
      linarith
    dsimp [z]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hcoef hs) _
  refine ⟨hz, ?_, ?_⟩
  -- Both original endpoint vectors lie below their common raised endpoints.
  · intro i
    have hicoef : 0 < (2 * (i.val : ℝ) + 1) * Real.sqrt (r - l) := by
      apply mul_pos _ hs
      have hi0 : (0 : ℝ) ≤ i.val := by positivity
      linarith
    constructor
    · calc
        x i ≤ x (Fin.last n) := hx.monotone (Fin.le_last i)
        _ ≤ max (x (Fin.last n)) (y (Fin.last n)) := le_max_left _ _
        _ ≤ max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) := by
          linarith
        _ ≤ max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) +
            (2 * (i.val : ℝ) + 1) * Real.sqrt (r - l) := by
          linarith
        _ = z i := by rfl
    · calc
        y i ≤ y (Fin.last n) := hy.monotone (Fin.le_last i)
        _ ≤ max (x (Fin.last n)) (y (Fin.last n)) := le_max_right _ _
        _ ≤ max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) := by
          linarith
        _ ≤ max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) +
            (2 * (i.val : ℝ) + 1) * Real.sqrt (r - l) := by
          linarith
        _ = z i := by rfl
  · intro P hP
    constructor
    -- Strict deviations and the two-radius gap give strict row ordering.
    · intro t i j hij
      have hi := abs_lt.mp (hP i t)
      have hj := abs_lt.mp (hP j t)
      have hgap_nat : i.val + 1 ≤ j.val := by
        exact Nat.succ_le_of_lt (show i.val < j.val from hij)
      have hgap' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast hgap_nat
      have hzgap : z i + 2 * Real.sqrt (r - l) ≤ z j := by
        have hnonneg : 0 ≤ (j.val : ℝ) - (i.val : ℝ) - 1 := by
          linarith
        have hprod := mul_nonneg hnonneg hs.le
        dsimp [z]
        nlinarith
      calc
        P i t < z i + Real.sqrt (r - l) := by linarith [hi.2]
        _ ≤ z j - Real.sqrt (r - l) := by linarith [hzgap]
        _ < P j t := by linarith [hj.1]
    -- The lower edge of the bottom tube is the wall bound.
    · intro i t
      have hdev := abs_lt.mp (hP i t)
      have hi0 : (0 : ℝ) ≤ i.val := by positivity
      have hprod : 0 ≤ 2 * (i.val : ℝ) * Real.sqrt (r - l) :=
        mul_nonneg (mul_nonneg (by norm_num) hi0) hs.le
      have hlow :
          max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) ≤
            z i - Real.sqrt (r - l) := by
        dsimp [z]
        nlinarith
      calc
        f t ≤ max (x (Fin.last n)) (y (Fin.last n)) + K * (r - l) := hwall t
        _ ≤ z i - Real.sqrt (r - l) := hlow
        _ < P i t := by linarith [hdev.1]

end PathLaws.DL
