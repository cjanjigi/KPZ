module

public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationFiniteLocus

@[expose] public section

open Filter Set
open scoped Topology

namespace PathLaws.KS

/-- The two slope limits control the deviation outside a bounded interval;
Dunlap–Sørensen, eq:Mdef, S lines 2213–2225. -/
theorem deviation_tail_bound (J : ℝ → ℝ) (θ ε : ℝ) (hε : 0 < ε)
    (hSlope : hasTwoEndSlopes (2 * θ) J) :
    ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| →
      |J x - J 0 - 2 * θ * x| - ε * |x| ≤ 0 := by
  rcases hSlope with ⟨hBot, hTop⟩
  have hTopEventually : ∀ᶠ x : ℝ in atTop,
      dist (J x / x) (2 * θ) < ε / 2 := by
    have h := hTop.eventually
      (Metric.ball_mem_nhds (2 * θ) (half_pos hε))
    simpa only [Metric.mem_ball] using h
  have hBotEventually : ∀ᶠ x : ℝ in atBot,
      dist (J x / x) (2 * θ) < ε / 2 := by
    have h := hBot.eventually
      (Metric.ball_mem_nhds (2 * θ) (half_pos hε))
    simpa only [Metric.mem_ball] using h
  rcases eventually_atTop.1 hTopEventually with ⟨a, ha⟩
  rcases eventually_atBot.1 hBotEventually with ⟨b, hb⟩
  let R : ℝ := |a| + |b| + (2 * |J 0|) / ε + 1
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hd : 0 ≤ (2 * |J 0|) / ε := div_nonneg (by positivity) hε.le
  have hRa : a ≤ R := by
    dsimp [R]
    nlinarith [le_abs_self a, abs_nonneg b, hd]
  have hRb : -R ≤ b := by
    dsimp [R]
    nlinarith [neg_abs_le b, abs_nonneg a, hd]
  have hRdiv : (2 * |J 0|) / ε ≤ R := by
    dsimp [R]
    linarith [abs_nonneg a, abs_nonneg b]
  have hJ0_R : |J 0| ≤ (ε / 2) * R := by
    have h := (div_le_iff₀ hε).mp hRdiv
    nlinarith
  refine ⟨R, ?_⟩
  intro x hRx
  have hquot : |J x / x - 2 * θ| < ε / 2 := by
    by_cases hx : 0 ≤ x
    · have hRx' : R ≤ x := by simpa [abs_of_nonneg hx] using hRx
      have h := ha x (hRa.trans hRx')
      simpa only [Real.dist_eq] using h
    · have hxlt : x < 0 := lt_of_not_ge hx
      have hRx' : R ≤ -x := by simpa [abs_of_neg hxlt] using hRx
      have hxR : x ≤ -R := by linarith
      have h := hb x (hxR.trans hRb)
      simpa only [Real.dist_eq] using h
  have hx0 : x ≠ 0 := abs_pos.mp (hRpos.trans_le hRx)
  have hscaled : (ε / 2) * R ≤ (ε / 2) * |x| :=
    mul_le_mul_of_nonneg_left hRx (by linarith : 0 ≤ ε / 2)
  have hJ0 : |J 0| ≤ (ε / 2) * |x| := hJ0_R.trans hscaled
  have hid : J x - 2 * θ * x = x * (J x / x - 2 * θ) := by
    field_simp [hx0]
  have hdiff : |J x - 2 * θ * x| < (ε / 2) * |x| := by
    calc
      |J x - 2 * θ * x| = |x| * |J x / x - 2 * θ| := by rw [hid, abs_mul]
      _ < |x| * (ε / 2) := mul_lt_mul_of_pos_left hquot (abs_pos.mpr hx0)
      _ = (ε / 2) * |x| := by ring
  have htri : |J x - J 0 - 2 * θ * x| ≤
      |J x - 2 * θ * x| + |J 0| := by
    rw [show J x - J 0 - 2 * θ * x = (J x - 2 * θ * x) + (-J 0) by ring]
    simpa only [abs_neg] using abs_add_le (J x - 2 * θ * x) (-J 0)
  have hstrict : |J x - J 0 - 2 * θ * x| < ε * |x| := by
    calc
      |J x - J 0 - 2 * θ * x| ≤ |J x - 2 * θ * x| + |J 0| := htri
      _ < (ε / 2) * |x| + (ε / 2) * |x| := add_lt_add_of_lt_of_le hdiff hJ0
      _ = ε * |x| := by ring
  linarith

end PathLaws.KS

end
