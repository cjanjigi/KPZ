module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.ZeroRootSignedBounds
import Mathlib.Tactic

@[expose] public section

namespace PathLaws.KS

/-- The combined root bounds of `eq:btbd`, corrected by KS-E34. -/
theorem zero_root_combined_bounds_provider (θ ε : ℝ) (J : deviationFiniteLocus θ ε) (b : ℝ)
    (hθ : 0 < θ) (hε : 0 < ε) (hεθ : ε < 2 * θ)
    (hMono : StrictMono J.val) (hb : J.val b = 0) :
    let M := deviationEnvelope θ ε J;
    -M / (2 * θ - ε) + min (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε)) ≤ b ∧
    b ≤ M / (2 * θ - ε) + max (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε)) := by
  dsimp only
  -- The deviation at zero shows that the envelope is nonnegative.
  have hM : 0 ≤ deviationEnvelope θ ε J := by
    have h := le_csSup J.property (Set.mem_range_self (0 : ℝ))
    simpa [deviationEnvelope] using h
  have hm : 0 < 2 * θ - ε := by linarith
  have hcmp : deviationEnvelope θ ε J / (2 * θ + ε) ≤
      deviationEnvelope θ ε J / (2 * θ - ε) :=
    div_le_div_of_nonneg_left hM hm (by linarith)
  have hs := zero_root_signed_bounds θ ε J b hθ hε hεθ hMono hb
  dsimp only at hs
  -- Combine the signed estimates using the envelope comparison.
  rcases lt_trichotomy (J.val 0) 0 with hn | hz | hn
  · obtain ⟨hl, hu⟩ := hs.2.2.1 hn
    have hmin := min_le_right (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε))
    have hmax := le_max_left (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε))
    rw [sub_div] at hl hu
    simp only [neg_div] at hl hmin hmax ⊢
    constructor <;> linarith
  · -- Strict monotonicity makes zero the unique root.
    have hzroot : b = 0 := hMono.injective (hb.trans hz.symm)
    subst b
    rw [hz]
    simp only [neg_zero, zero_div, min_self, max_self, add_zero]
    have hq : 0 ≤ deviationEnvelope θ ε J / (2 * θ - ε) := div_nonneg hM (le_of_lt hm)
    rw [neg_div]
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := hs.2.2.2 hn
    have hmin := min_le_left (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε))
    have hmax := le_max_right (-J.val 0 / (2 * θ - ε)) (-J.val 0 / (2 * θ + ε))
    rw [sub_div] at hl hu
    simp only [neg_div] at hl hmin hmax ⊢
    constructor <;> linarith

end PathLaws.KS

end
