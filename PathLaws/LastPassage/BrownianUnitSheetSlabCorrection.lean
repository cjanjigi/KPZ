module

public import PathLaws.LastPassage.BrownianUnitSheetSlabNormalization

import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL

/-- The signed deterministic discrepancy in the accepted DOV (1.1) versus
E:last-pass unit-slab comparison has this exact form.  The matched-coordinate
power identity is `brownian_unit_slab_coordinate_scale` (DOV (1.1), E:last-pass). -/
theorem brownian_unit_slab_centering_correction_identity
    (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    (n : ℝ) ^ ((1 : ℝ) / 6) *
      (2 * Real.sqrt ((n : ℝ) + 1) +
        2 * ((((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3) * y -
          (((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3) * x) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) -
        Real.sqrt (n : ℝ) * (2 + 2 * (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3))) =
      2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) *
        (1 + (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)) := by
  -- Identify the rescaled spatial increment using the accepted scale relation.
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := brownian_unit_slab_coordinate_scale n hn
  let N : ℝ := (n : ℝ) + 1
  let q : ℝ := (N / n) ^ ((1 : ℝ) / 3)
  have hN : 0 < N := by dsimp [N]; positivity
  have hcoord : q * N ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    simpa [N, q] using hs
  have hroot : N ^ ((1 : ℝ) / 2) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
  have hpowN : N ^ ((1 : ℝ) / 6) = N ^ (-(1 : ℝ) / 3) * Real.sqrt N := by
    rw [← hroot, ← Real.rpow_add hN]
    congr 1
    norm_num
  have hq : q * N ^ ((1 : ℝ) / 6) = (n : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt N := by
    rw [hpowN]
    calc
      q * (N ^ (-(1 : ℝ) / 3) * Real.sqrt N) =
          (q * N ^ (-(1 : ℝ) / 3)) * Real.sqrt N := by ring
      _ = _ := by rw [hcoord]
  change (n : ℝ) ^ ((1 : ℝ) / 6) *
      (2 * Real.sqrt N + 2 * (q * y - q * x) * N ^ ((1 : ℝ) / 6) -
        Real.sqrt (n : ℝ) * (2 + 2 * (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3))) = _
  rw [show q * y - q * x = q * (y - x) by ring]
  have hqmul : q * (y - x) * N ^ ((1 : ℝ) / 6) =
      (y - x) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt N) := by
    calc
      q * (y - x) * N ^ ((1 : ℝ) / 6) = (y - x) * (q * N ^ ((1 : ℝ) / 6)) := by ring
      _ = _ := by rw [hq]
  have hqmul2 : 2 * (q * (y - x)) * N ^ ((1 : ℝ) / 6) =
      2 * (y - x) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt N) := by
    calc
      2 * (q * (y - x)) * N ^ ((1 : ℝ) / 6) =
          2 * (q * (y - x) * N ^ ((1 : ℝ) / 6)) := by ring
      _ = _ := by rw [hqmul]; ring
  rw [hqmul2]
  rw [Real.sqrt_eq_rpow]
  ring

/-- Rationalizing the roots gives a uniform pointwise bound on the exact
centering correction (DOV (1.1), E:last-pass). -/
theorem brownian_unit_slab_centering_correction_bound
    (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    |2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
      (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) *
      (1 + (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3))| ≤
        2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (1 + |y - x|) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ) =
      1 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) := by
    have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hsn := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    have hden : Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [hden]
    nlinarith
  rw [hs]
  have hden : (n : ℝ) ^ ((1 : ℝ) / 6) /
      (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    have hp : (n : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt (n : ℝ) =
        (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← hsqrt, ← Real.rpow_add hn0]
      congr 1
      norm_num
    have hdenom : (n : ℝ) ^ ((1 : ℝ) / 6) ≤
        (n : ℝ) ^ (-(1 : ℝ) / 3) *
          (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) := by
      have hsqrt : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
      rw [mul_add, hp]
      nlinarith [mul_nonneg (Real.rpow_nonneg hn0.le (-(1 : ℝ) / 3)) hsqrt]
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ))).2 hdenom
  have hpow : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hn0.le _
  have hpow1 : (n : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  have habs : |1 + (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)| ≤
      1 + |y - x| * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    calc
      _ ≤ |1| + |(y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)| := abs_add_le _ _
      _ = _ := by rw [abs_one, abs_mul, abs_of_nonneg hpow]
  have hcoef : |2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
      (1 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)))| ≤
      2 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 6)),
      abs_of_pos (by positivity : 0 < 1 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)))]
    have hh := mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  rw [abs_mul]
  calc
    _ = |2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
        (1 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)))| *
          |1 + (y - x) * (n : ℝ) ^ (-(1 : ℝ) / 3)| := by rfl
    _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) *
        (1 + |y - x| * (n : ℝ) ^ (-(1 : ℝ) / 3)) :=
      mul_le_mul hcoef habs (abs_nonneg _) (by positivity)
    _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (1 + |y - x|) := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left hpow1 (abs_nonneg (y - x))

/-- The exact correction vanishes uniformly on every compact spatial set,
using its pointwise bound and boundedness of compact projections (DOV (1.1),
E:last-pass). -/
theorem brownian_unit_slab_centering_correction_uniform_tendsto
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ K,
      |2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
        (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) *
        (1 + (p.2 - p.1) * (n : ℝ) ^ (-(1 : ℝ) / 3))| < ε := by
  intro ε hε
  let f : ℝ × ℝ → ℝ := fun p => |p.2 - p.1|
  have hf : Continuous f := continuous_abs.comp (continuous_snd.sub continuous_fst)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
  let C := max M 0
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) using 1
    funext n
    congr 1
    norm_num
  have hC : 0 ≤ C := le_max_right _ _
  filter_upwards [hpow.eventually (eventually_lt_nhds
    (show 0 < ε / (2 * (1 + C)) by positivity)), Filter.eventually_ge_atTop 1] with n hn hn1 p hp
  have hdist : |p.2 - p.1| ≤ C := (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hb := brownian_unit_slab_centering_correction_bound n hn1 p.1 p.2
  have hn0 : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  calc
    _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (1 + |p.2 - p.1|) := hb
    _ ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 3) * (1 + C) := by gcongr
    _ < ε := by
      have hmul := mul_lt_mul_of_pos_right hn (by positivity : 0 < 2 * (1 + C))
      have hden : 0 < 2 * (1 + C) := by positivity
      field_simp at hmul
      nlinarith

/-- Both exact unit-slab scaling factors tend to one (DOV (1.1), E:last-pass). -/
theorem brownian_unit_slab_scale_factors_tendsto :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1) / n) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 6) /
      ((n : ℝ) + 1) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hinv
    have ht' : Tendsto (fun k : ℕ => 1 + (k : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using ht
    apply Filter.Tendsto.congr' ?_ ht'
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    field_simp
  have hpow (a : ℝ) : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / n) ^ a)
      atTop (𝓝 (1 ^ a)) := by
    exact (Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)).tendsto.comp hratio
  constructor
  · simpa using hpow ((1 : ℝ) / 3)
  · have hpow' := hpow (-(1 : ℝ) / 6)
    have hEq : ∀ᶠ k : ℕ in atTop,
        (k : ℝ) ^ ((1 : ℝ) / 6) / ((k : ℝ) + 1) ^ ((1 : ℝ) / 6) =
          (((k : ℝ) + 1) / k) ^ (-(1 : ℝ) / 6) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with k hk
      have hkn : 0 < (k : ℝ) := by exact_mod_cast hk
      have hneg : (-(1 : ℝ) / 6) = -((1 : ℝ) / 6) := by ring
      rw [hneg, Real.rpow_neg (by positivity : 0 ≤ ((k : ℝ) + 1) / k) ((1 : ℝ) / 6),
        Real.div_rpow (by positivity) hkn.le]
      field_simp
    have hconv := hpow'.congr' (Filter.EventuallyEq.symm hEq)
    simpa using hconv

end PathLaws.DL
