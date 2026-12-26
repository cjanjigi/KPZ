module

public import PathLaws.BrownianBridgeGibbs.BridgeTubeSupportMesh

/-! # Brownian bridge tube support -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace PathLaws.DL
/-- Every point in a monotone finite mesh interval belongs to a consecutive
closed cell. This finite-mesh coverage step supports the scalar tube argument
implicit in Aggarwal–Huang Definition 2.1. -/
theorem exists_mem_mesh_segment {n : ℕ} (hn : 0 < n) (τ : Fin (n + 1) → ℝ≥0)
    (hτ : Monotone τ) (u : ℝ) (hu₀ : (τ 0 : ℝ) ≤ u) (hu₁ : u ≤ (τ (Fin.last n) : ℝ)) :
    ∃ i : Fin n, (τ i.castSucc : ℝ) ≤ u ∧ u ≤ (τ i.succ : ℝ) := by
  -- Scan consecutive cells up to the first right endpoint above the point.
  have h (j : Fin (n + 1)) (hj : u ≤ (τ j : ℝ)) :
      u = (τ 0 : ℝ) ∨ ∃ i : Fin n, (τ i.castSucc : ℝ) ≤ u ∧ u ≤ (τ i.succ : ℝ) := by
    induction j using Fin.induction with
    | zero => exact Or.inl (le_antisymm hj hu₀)
    | succ i ih =>
      by_cases hleft : u ≤ (τ i.castSucc : ℝ)
      · exact ih hleft
      · exact Or.inr ⟨i, (le_of_not_ge hleft), hj⟩
  rcases h (Fin.last n) hu₁ with he | he
  · refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · exact he.symm.le
    · rw [he]
      exact hτ (Fin.zero_le _)
  · exact he

/-- The native Brownian bridge assigns positive mass to every open uniform
tube about a continuous path with the prescribed endpoints. The finite-mesh
argument fills the scalar support step implicit in Aggarwal–Huang Definition 2.1. -/
theorem brownianBridgeLaw_ball_pos (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : ℝ) (p : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hx : p ⟨0, le_rfl, hT.le⟩ = x) (hy : p ⟨T, T.coe_nonneg, le_rfl⟩ = y)
    {r : ℝ} (hr : 0 < r) :
    0 < (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) (Metric.ball p r) := by
  -- Uniform continuity controls the target's oscillation in each mesh cell.
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous p.continuous)
    (r / 4) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hη hT)
  let d : ℝ := T / (n + 1 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdη : d < η := by
    have hh := (lt_div_iff₀ hT).mp hn
    simpa only [d, one_div, div_eq_mul_inv, one_mul, mul_comm] using hh
  let τ (j : Fin (n + 1 + 1)) : ℝ≥0 := ⟨j.val * d, mul_nonneg (Nat.cast_nonneg _) hd.le⟩
  have ht : StrictMono τ := fun i j hij => by
    show (i.val : ℝ) * d < (j.val : ℝ) * d
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd
  have h0 : τ 0 = 0 := by
    apply NNReal.eq
    simp only [τ, Fin.val_zero, Nat.cast_zero, zero_mul, NNReal.coe_zero]
    rfl
  have hlast : τ (Fin.last (n + 1)) = T := by
    apply NNReal.eq
    change ((n + 1 : ℕ) : ℝ) * d = T
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)
  have hle (j) : τ j ≤ T := hlast ▸ ht.monotone (Fin.le_last j)
  let v (j : Fin (n + 1 + 1)) : Icc (0 : ℝ) (T : ℝ) :=
    ⟨τ j, (τ j).coe_nonneg, hle j⟩
  have hv₀ : v 0 = ⟨0, le_rfl, hT.le⟩ := Subtype.ext (congrArg NNReal.toReal h0)
  have hv₁ : v (Fin.last (n + 1)) = ⟨T, T.coe_nonneg, le_rfl⟩ :=
    Subtype.ext (congrArg NNReal.toReal hlast)
  let q (j : Fin (n + 1 + 1)) := p (v j) - x
  have hq : q 0 = 0 := by simp only [q, hv₀, hx, sub_self]
  -- Impose all endpoint errors and residual tubes on a single positive-mass event.
  have hmass := wiener_grid_and_suffixNoise_tubes_pos (n + 1) τ ht h0 q hq
    (show 0 < r / 8 by positivity) (show 0 < r / 4 by positivity)
  let B := brownianBridgePath hT x y
  change 0 < standardWienerPathLaw.toMeasure.map B (Metric.ball p r)
  rw [Measure.map_apply (measurable_brownianBridgePath hT x y) Metric.isOpen_ball.measurableSet]
  apply hmass.trans_le (measure_mono ?_)
  intro w hw
  rcases hw with ⟨hwgrid, hwseg⟩
  have hB (u : Icc (0 : ℝ) (T : ℝ)) :
      B w u = w ⟨u.1, u.2.1⟩ + x + ((u : ℝ) / T) * (y - x - w T) := by
    simp only [B, brownianBridgePath, ContinuousMap.coe_mk, sub_zero]
    change w ⟨u.1, u.2.1⟩ - ((u : ℝ) / T) * w T + x + ((u : ℝ) / T) * (y - x) = _
    ring
  have hterm : |y - x - w T| < r / 8 := by
    have h := hwgrid (Fin.last (n + 1))
    rw [hlast, show q (Fin.last (n + 1)) = y - x by change p (v _) - x = _; rw [hv₁, hy], abs_sub_comm] at h
    exact h
  -- The terminal Wiener error changes each bridge grid value by at most one grid tolerance.
  have hgrid (j) : |B w (v j) - p (v j)| ≤ r / 4 := by
    have hθ₀ : 0 ≤ (τ j : ℝ) / T := div_nonneg (τ j).coe_nonneg hT.le
    have hθ₁ : (τ j : ℝ) / T ≤ 1 := (div_le_one hT).mpr (hle j)
    have he : B w (v j) - p (v j) =
        (w (τ j) - q j) + ((τ j : ℝ) / T) * (y - x - w T) := by
      rw [hB]
      change w (τ j) + x + ((τ j : ℝ) / T) * _ - _ = _
      dsimp [q]
      ring
    rw [he]
    calc
      _ ≤ |w (τ j) - q j| + |((τ j : ℝ) / T) * (y - x - w T)| := abs_add_le _ _
      _ ≤ r / 8 + r / 8 := by
        rw [abs_mul, abs_of_nonneg hθ₀]
        exact add_le_add (hwgrid j).le
          ((mul_le_of_le_one_left (abs_nonneg _) hθ₁).trans hterm.le)
      _ = r / 4 := by ring
  -- Compare the bridge to its local chord, then compare that chord to the target.
  change dist (B w) p < r
  apply (ContinuousMap.dist_lt_iff hr).mpr
  intro u
  obtain ⟨i, hi₀, hi₁⟩ := exists_mem_mesh_segment (Nat.succ_pos n) τ ht.monotone u
    (by rw [h0]; exact u.2.1) (by rw [hlast]; exact u.2.2)
  let a := τ i.castSucc
  let b := τ i.succ
  let z : Icc (a : ℝ) (b : ℝ) := ⟨u, hi₀, hi₁⟩
  let θ : ℝ := ((u : ℝ) - a) / ((b : ℝ) - a)
  have hab : a < b := ht i.castSucc_lt_succ
  have hden : 0 < (b : ℝ) - a := sub_pos.mpr (show (a : ℝ) < b from hab)
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hi₀) hden.le
  have hθ₁ : θ ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hi₁ _)
  have hwidth : (b : ℝ) - a = d := by
    change (i.val + 1 : ℕ) * d - (i.val : ℝ) * d = d
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hoa : |p (v i.castSucc) - p u| ≤ r / 4 := by
    apply le_of_lt
    rw [← Real.dist_eq]
    apply hosc
    change dist (a : ℝ) (u : ℝ) < η
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr hi₀)]
    linarith
  have hob : |p (v i.succ) - p u| ≤ r / 4 := by
    apply le_of_lt
    rw [← Real.dist_eq]
    apply hosc
    change dist (b : ℝ) (u : ℝ) < η
    rw [Real.dist_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hi₁)]
    linarith
  have hchord := chord_sub_target_abs_le θ (B w (v i.castSucc)) (B w (v i.succ))
    (p (v i.castSucc)) (p (v i.succ)) (p u) (r / 4) (r / 4)
    hθ₀ hθ₁ (hgrid _) (hgrid _) hoa hob
  have hnoise : |BrownianBridgeGibbs.suffixNoise hab w z| < r / 4 := by
    have h := hwseg i
    rw [Metric.mem_ball, dist_zero_right] at h
    exact (ContinuousMap.norm_lt_iff _ (show 0 < r / 4 by positivity)).mp h z
  have he : B w u - p u =
      BrownianBridgeGibbs.suffixNoise hab w z +
        ((1 - θ) * B w (v i.castSucc) + θ * B w (v i.succ) - p u) := by
    rw [BrownianBridgeGibbs.suffixNoise_apply, hB, hB, hB]
    have htime : θ * ((b : ℝ) - a) = (u : ℝ) - a :=
      div_mul_cancel₀ _ hden.ne'
    change _ + x + ((u : ℝ) / T) * _ - _ =
      w ⟨u.1, u.2.1⟩ - w a - θ * (w b - w a) +
      ((1 - θ) * (w a + x + ((a : ℝ) / T) * _) +
        θ * (w b + x + ((b : ℝ) / T) * _) - p u)
    have hθtime : (1 - θ) * (a : ℝ) + θ * (b : ℝ) = u := by linarith
    linear_combination ((y - x - w T) / T) * (-hθtime)
  rw [Real.dist_eq, he]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Translation of `brownianBridgeLaw_ball_pos` to a general time interval;
the scalar support conclusion is the step implicit in Aggarwal–Huang Definition 2.1. -/
theorem brownianBridgeLaw_ball_pos_interval {a b : ℝ} (hab : a < b) (x y : ℝ)
    (p : C(Icc a b, ℝ)) (hx : p ⟨a, le_rfl, hab.le⟩ = x)
    (hy : p ⟨b, hab.le, le_rfl⟩ = y) {r : ℝ} (hr : 0 < r) :
    0 < (brownianBridgeLaw hab x y standardWienerPathLaw :
      Measure C(Icc a b, ℝ)) (Metric.ball p r) := by
  -- Translate the target and match the elapsed time in the two samplers.
  let T : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab.le⟩
  have hT : (0 : ℝ) < T := sub_pos.mpr hab
  have hmem (u : Icc (0 : ℝ) (T : ℝ)) : u.1 + a ∈ Icc a b := by
    constructor <;> linarith [u.2.1, u.2.2, show (T : ℝ) = b - a from rfl]
  let f : C(Icc (0 : ℝ) (T : ℝ), Icc a b) :=
    ⟨fun u => ⟨u.1 + a, hmem u⟩, (continuous_subtype_val.add continuous_const).subtype_mk hmem⟩
  have h₀ : f ⟨0, le_rfl, hT.le⟩ = ⟨a, le_rfl, hab.le⟩ := Subtype.ext (zero_add a)
  have h₁ : f ⟨T, T.coe_nonneg, le_rfl⟩ = ⟨b, hab.le, le_rfl⟩ := Subtype.ext (sub_add_cancel b a)
  have h := brownianBridgeLaw_ball_pos T hT x y (p.comp f)
    (by rw [ContinuousMap.comp_apply, h₀, hx]) (by rw [ContinuousMap.comp_apply, h₁, hy]) hr
  rw [show (brownianBridgeLaw hab x y standardWienerPathLaw : Measure C(Icc a b, ℝ)) =
      standardWienerPathLaw.toMeasure.map (brownianBridgePath hab x y) from rfl,
    Measure.map_apply (measurable_brownianBridgePath hab x y) Metric.isOpen_ball.measurableSet]
  change 0 < standardWienerPathLaw.toMeasure.map (brownianBridgePath hT x y)
    (Metric.ball (p.comp f) r) at h
  rw [Measure.map_apply (measurable_brownianBridgePath hT x y) Metric.isOpen_ball.measurableSet] at h
  refine h.trans_le (measure_mono fun w hw => (ContinuousMap.dist_lt_iff hr).mpr fun u => ?_)
  let v : Icc (0 : ℝ) (T : ℝ) := ⟨u.1 - a, sub_nonneg.mpr u.2.1, sub_le_sub_right u.2.2 a⟩
  have hv : f v = u := Subtype.ext (sub_add_cancel u.1 a)
  have hp := (ContinuousMap.dist_lt_iff hr).mp hw v
  simp only [ContinuousMap.comp_apply, hv, brownianBridgePath, ContinuousMap.coe_mk, sub_zero] at hp ⊢
  change dist (w ⟨u.1 - a, sub_nonneg.mpr u.2.1⟩ - (u.1 - a) / (b - a) * w T + x +
    (u.1 - a) / (b - a) * (y - x)) (p u) < r at hp ⊢
  exact hp

end PathLaws.DL
