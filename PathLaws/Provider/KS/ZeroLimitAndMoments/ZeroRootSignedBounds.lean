module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelope
import Mathlib.Tactic

@[expose] public section

namespace PathLaws.KS

open Set

/-- The signed deviation and root bounds in `eq:positivepart` and `eq:negativepart`
of Lemma 5.1. -/
theorem zero_root_signed_bounds_provider (θ ε : ℝ) (J : deviationFiniteLocus θ ε) (b : ℝ)
    (hθ : 0 < θ) (hε : 0 < ε) (hεθ : ε < 2 * θ)
    (hMono : StrictMono J.val) (hb : J.val b = 0) :
    let M := deviationEnvelope θ ε J;
    (∀ x : ℝ, 0 ≤ x →
      -M + (2 * θ - ε) * x ≤ J.val x - J.val 0 ∧
      J.val x - J.val 0 ≤ M + (2 * θ + ε) * x) ∧
    (∀ x : ℝ, x ≤ 0 →
      -M + (2 * θ + ε) * x ≤ J.val x - J.val 0 ∧
      J.val x - J.val 0 ≤ M + (2 * θ - ε) * x) ∧
    (J.val 0 < 0 →
      (-M - J.val 0) / (2 * θ + ε) ≤ b ∧ b ≤ (M - J.val 0) / (2 * θ - ε)) ∧
    (0 < J.val 0 →
      (-M - J.val 0) / (2 * θ - ε) ≤ b ∧ b ≤ (M - J.val 0) / (2 * θ + ε)) := by
  dsimp only
  -- The defining supremum bounds the deviation at every point.
  have hdev (x : ℝ) : |J.val x - J.val 0 - 2 * θ * x| - ε * |x| ≤
      deviationEnvelope θ ε J := by
    exact le_csSup J.property ⟨x, rfl⟩
  -- Resolve the absolute values on each half-line.
  have hpos (x : ℝ) (hx : 0 ≤ x) :
      -deviationEnvelope θ ε J + (2 * θ - ε) * x ≤ J.val x - J.val 0 ∧
      J.val x - J.val 0 ≤ deviationEnvelope θ ε J + (2 * θ + ε) * x := by
    have h := hdev x
    rw [abs_of_nonneg hx] at h
    have h₁ := neg_abs_le (J.val x - J.val 0 - 2 * θ * x)
    have h₂ := le_abs_self (J.val x - J.val 0 - 2 * θ * x)
    constructor <;> linarith
  have hneg (x : ℝ) (hx : x ≤ 0) :
      -deviationEnvelope θ ε J + (2 * θ + ε) * x ≤ J.val x - J.val 0 ∧
      J.val x - J.val 0 ≤ deviationEnvelope θ ε J + (2 * θ - ε) * x := by
    have h := hdev x
    rw [abs_of_nonpos hx] at h
    have h₁ := neg_abs_le (J.val x - J.val 0 - 2 * θ * x)
    have h₂ := le_abs_self (J.val x - J.val 0 - 2 * θ * x)
    constructor <;> linarith
  have hminus : 0 < 2 * θ - ε := by linarith
  have hplus : 0 < 2 * θ + ε := by linarith
  refine ⟨hpos, hneg, ?_, ?_⟩
  · intro hzero
    -- A negative value at zero places the root on the positive half-line.
    have hbpos : 0 < b := by
      by_contra h
      have := hMono.monotone (le_of_not_gt h)
      rw [hb] at this
      linarith
    obtain ⟨hl, hu⟩ := hpos b (le_of_lt hbpos)
    rw [hb] at hl hu
    constructor
    · apply (div_le_iff₀ hplus).2
      linarith
    · apply (le_div_iff₀ hminus).2
      linarith
  · intro hzero
    -- A positive value at zero places the root on the negative half-line.
    have hbneg : b < 0 := by
      by_contra h
      have := hMono.monotone (le_of_not_gt h)
      rw [hb] at this
      linarith
    obtain ⟨hl, hu⟩ := hneg b (le_of_lt hbneg)
    rw [hb] at hl hu
    constructor
    · apply (div_le_iff₀ hminus).2
      linarith
    · apply (le_div_iff₀ hplus).2
      linarith

end PathLaws.KS

end
