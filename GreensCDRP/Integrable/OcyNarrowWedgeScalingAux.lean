module

public import KPZErgodicity.Main.Shape.CghOcyUnitTemperature

@[expose] public section

open Filter Topology

namespace KPZErgodicity.GridTail

/-- In the Horizon-to-BCF comparison of the proof plan, the sampled BCF rank
`ocyJumpCount k d + 1` differs from the Horizon level by at most one. BCF
`scalinglimit` supplies the target time and normalization. -/
theorem ocy_rank_bounds (d : Set.Ioi (0 : ℝ)) (k : ℕ+) :
    (d : ℝ) * (k : ℝ) < (ocyJumpCount k d : ℝ) + 1 ∧
      (ocyJumpCount k d : ℝ) + 1 ≤ (d : ℝ) * (k : ℝ) + 1 := by
  -- The jump count is the floor of the Horizon level.
  have hpos : 0 ≤ (d : ℝ) * (k : ℝ) := mul_nonneg d.2.le (by positivity)
  have hfloor : (ocyJumpCount k d : ℝ) = (⌊(d : ℝ) * (k : ℝ)⌋ : ℤ) := by
    change (↑(⌊(d : ℝ) * (k : ℝ)⌋.toNat) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hpos)
  rw [hfloor]
  constructor
  · exact Int.lt_floor_add_one _
  · linarith [Int.floor_le ((d : ℝ) * (k : ℝ))]

/-- The sampled rank divided by the Horizon level tends to one in the
Horizon-to-BCF comparison of the proof plan. BCF `scalinglimit` supplies the
target time and normalization. -/
theorem ocy_rank_ratio_tendsto (d : Set.Ioi (0 : ℝ)) :
    Tendsto (fun k : ℕ+ => ((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ)))
      atTop (𝓝 1) := by
  -- The floor ratio tends to one as the Horizon level tends to infinity.
  have hk : Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hl : Tendsto (fun k : ℕ+ => (d : ℝ) * (k : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos d.2).2 hk
  have hf := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hl
  have hi := tendsto_inv_atTop_zero.comp hl
  have hsum := hf.add hi
  have heq : (fun k : ℕ+ => ((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))) =
      fun k : ℕ+ => (⌊(d : ℝ) * (k : ℝ)⌋₊ : ℝ) / ((d : ℝ) * (k : ℝ)) +
        ((d : ℝ) * (k : ℝ))⁻¹ := by
    funext k
    simp only [ocyJumpCount, Int.floor_toNat, add_div, one_div]
  rw [heq]
  simpa only [Function.comp_def, add_zero] using hsum

/-- The inverse temperature matching the sampled BCF rank in the
Horizon-to-BCF comparison of the proof plan. -/
noncomputable def ocyAdjustedTemperature (d : Set.Ioi (0 : ℝ)) (k : ℕ+) :
    PathLaws.Polymer.SemiDiscrete.InverseTemperature :=
  ⟨(k : ℝ) ^ (-(1 / 4 : ℝ)) *
      (((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))) ^ (1 / 4 : ℝ),
    mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (div_pos (by positivity) (mul_pos d.2 (by positivity))) _)⟩

/-- The adjusted temperatures meet the unit-temperature hypothesis of H `thm:OCYtoSHE`. -/
theorem ocy_adjusted_temperature_tendsto (d : Set.Ioi (0 : ℝ)) :
    Tendsto (fun k : ℕ+ => (k : ℝ) ^ (1 / 4 : ℝ) *
      (ocyAdjustedTemperature d k).1) atTop (𝓝 1) := by
  -- The quarter powers of the refinement cancel.
  have heq : (fun k : ℕ+ => (k : ℝ) ^ (1 / 4 : ℝ) *
      (ocyAdjustedTemperature d k).1) = fun k : ℕ+ =>
      (((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))) ^ (1 / 4 : ℝ) := by
    funext k
    dsimp [ocyAdjustedTemperature]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < k)]
    simp
  rw [heq]
  simpa only [Real.one_rpow] using
    (ocy_rank_ratio_tendsto d).rpow_const (Or.inl one_ne_zero)

/-- The adjusted temperature's square gives the square-root rank ratio in the
Horizon-to-BCF normalization comparison of the proof plan. BCF `scalinglimit`
supplies the target normalization. -/
theorem ocy_adjusted_temperature_square (d : Set.Ioi (0 : ℝ)) (k : ℕ+) :
    (ocyAdjustedTemperature d k).1 ^ 2 * Real.sqrt (k : ℝ) =
      Real.sqrt (((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))) := by
  let x : ℝ := k
  let r : ℝ := ((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (by positivity) (mul_pos d.2 (by positivity))
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  -- Squaring the quarter powers produces the quotient of square roots.
  have hp : (ocyAdjustedTemperature d k).1 ^ 2 = (Real.sqrt x)⁻¹ * Real.sqrt r := by
    dsimp [ocyAdjustedTemperature]
    change (x ^ (-(1 / 4 : ℝ)) * r ^ (1 / 4 : ℝ)) ^ 2 = _
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hr.le]
    norm_num only [Nat.cast_ofNat, show (-(1 / 4 : ℝ)) * 2 = -(1 / 2 : ℝ) by norm_num,
      show (1 / 4 : ℝ) * 2 = (1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  change (ocyAdjustedTemperature d k).1 ^ 2 * Real.sqrt x = Real.sqrt r
  rw [hp]
  field_simp

/-- The adjusted temperature sends the Horizon duration to the target BCF
duration from `scalinglimit` in the Horizon-to-BCF comparison of the proof
plan. -/
theorem ocy_adjusted_temperature_duration (d : Set.Ioi (0 : ℝ)) (k : ℕ+) :
    (ocyAdjustedTemperature d k).1 ^ 2 * ((d : ℝ) * (k : ℝ)) =
      Real.sqrt ((d : ℝ) * ((ocyJumpCount k d : ℝ) + 1)) := by
  let n : ℝ := (ocyJumpCount k d : ℝ) + 1
  let l : ℝ := (d : ℝ) * (k : ℝ)
  let x : ℝ := (k : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hl : 0 < l := mul_pos d.2 hx
  -- The square-root rank ratio gives the temperature factor after division by √x.
  have ha : (ocyAdjustedTemperature d k).1 ^ 2 = Real.sqrt (n / l) / Real.sqrt x :=
    (eq_div_iff (Real.sqrt_pos.mpr hx).ne').mpr (ocy_adjusted_temperature_square d k)
  have hd : l / x = d.1 := mul_div_cancel_right₀ _ hx.ne'
  -- Multiplying by the original duration cancels the square roots of the level.
  change (ocyAdjustedTemperature d k).1 ^ 2 * l = Real.sqrt (d.1 * n)
  calc
    _ = (Real.sqrt n / Real.sqrt l / Real.sqrt x) * l := by rw [ha, Real.sqrt_div hn.le]
    _ = Real.sqrt n * (Real.sqrt l / Real.sqrt x) := by
      field_simp [(Real.sqrt_pos.mpr hl).ne', (Real.sqrt_pos.mpr hx).ne']
      exact (Real.sq_sqrt hl.le).symm
    _ = Real.sqrt (d.1 * n) := by
      rw [← Real.sqrt_div hl.le, hd, mul_comm, ← Real.sqrt_mul d.2.le]

/-- The rounding error in the Horizon-to-BCF exponential normalization
comparison is bounded by the reciprocal Horizon level. BCF `scalinglimit`
supplies the target normalization. -/
theorem ocy_normalization_log_bounds (d : Set.Ioi (0 : ℝ)) (k : ℕ+) :
    -((d : ℝ) * (k : ℝ))⁻¹ ≤
      ((ocyJumpCount k d : ℝ) + 1 - (d : ℝ) * (k : ℝ)) +
        ((ocyJumpCount k d : ℝ) + 1) *
          Real.log (((d : ℝ) * (k : ℝ)) / ((ocyJumpCount k d : ℝ) + 1)) ∧
    ((ocyJumpCount k d : ℝ) + 1 - (d : ℝ) * (k : ℝ)) +
        ((ocyJumpCount k d : ℝ) + 1) *
          Real.log (((d : ℝ) * (k : ℝ)) / ((ocyJumpCount k d : ℝ) + 1)) ≤ 0 := by
  let l : ℝ := (d : ℝ) * (k : ℝ)
  let n : ℝ := (ocyJumpCount k d : ℝ) + 1
  have hl : 0 < l := mul_pos d.2 (by positivity)
  have hn : 0 < n := by dsimp [n]; positivity
  have hround := ocy_rank_bounds d k
  change l < n ∧ n ≤ l + 1 at hround
  have hlogUpper := Real.log_le_sub_one_of_pos (div_pos hl hn)
  have hlogLower := Real.one_sub_inv_le_log_of_pos (div_pos hl hn)
  rw [inv_div] at hlogLower
  have hu := mul_le_mul_of_nonneg_left hlogUpper hn.le
  have hd : 0 ≤ n - l := (le_of_lt hround.1 |> sub_nonneg.mpr)
  have hd1 : n - l ≤ 1 := by linarith [hround.2]
  have hd2 : (n - l) ^ 2 ≤ 1 := by nlinarith
  have hlow := mul_le_mul_of_nonneg_left hlogLower hn.le
  constructor
  · change -l⁻¹ ≤ n - l + n * Real.log (l / n)
    have ha : -(1 / l) ≤ -((n - l) ^ 2 / l) := by
      apply neg_le_neg
      exact div_le_div_of_nonneg_right hd2 hl.le
    have hb : -((n - l) ^ 2 / l) ≤ n - l + n * Real.log (l / n) := by
      field_simp at hlow ⊢
      nlinarith [hlow]
    simpa only [one_div] using ha.trans hb
  · change n - l + n * Real.log (l / n) ≤ 0
    field_simp at hu
    nlinarith [hu]

/-- The rank-rounding correction in the Horizon-to-BCF normalization
comparison tends to one. BCF `scalinglimit` supplies the target
normalization. -/
theorem ocy_normalization_correction_tendsto (d : Set.Ioi (0 : ℝ)) :
    Tendsto (fun k : ℕ+ =>
      Real.sqrt (((ocyJumpCount k d : ℝ) + 1) / ((d : ℝ) * (k : ℝ))) *
      Real.exp (((ocyJumpCount k d : ℝ) + 1 - (d : ℝ) * (k : ℝ)) +
        ((ocyJumpCount k d : ℝ) + 1) *
          Real.log (((d : ℝ) * (k : ℝ)) / ((ocyJumpCount k d : ℝ) + 1))))
      atTop (𝓝 1) := by
  -- The logarithmic error is squeezed between minus the inverse level and zero.
  have hk : Tendsto (fun k : ℕ+ => (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hl : Tendsto (fun k : ℕ+ => (d : ℝ) * (k : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos d.2).2 hk
  have hi : Tendsto (fun k : ℕ+ => -((d : ℝ) * (k : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hl).neg
  have he : Tendsto (fun k : ℕ+ =>
      ((ocyJumpCount k d : ℝ) + 1 - (d : ℝ) * (k : ℝ)) +
        ((ocyJumpCount k d : ℝ) + 1) *
          Real.log (((d : ℝ) * (k : ℝ)) / ((ocyJumpCount k d : ℝ) + 1)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hi tendsto_const_nhds
      (fun k => (ocy_normalization_log_bounds d k).1)
      (fun k => (ocy_normalization_log_bounds d k).2)
  -- Continuity of the square root and exponential finishes the correction.
  have hs := (Real.continuous_sqrt.tendsto 1).comp (ocy_rank_ratio_tendsto d)
  have hexp := (Real.continuous_exp.tendsto 0).comp he
  simpa only [Function.comp_def, Real.sqrt_one, Real.exp_zero, mul_one] using hs.mul hexp

end KPZErgodicity.GridTail
end
