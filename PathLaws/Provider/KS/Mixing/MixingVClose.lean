module

public import PathLaws.Frozen.KS.Mixing.Decomposition
public import PathLaws.Frozen.KS.Mixing.MixingV
public import PathLaws.Frozen.KS.Mixing.CenteredMixingWeight
public import PathLaws.Frozen.KS.Spaces.SpatialCenterHeight

@[expose] public section

namespace PathLaws.KS

open Filter MeasureTheory
open scoped ENNReal Topology PathLaws.KS.SpaceInstances

namespace OpenMathHelpers

/-- If the first height is below the second, the logarithm of the sum of the
exponentials lies between the dominant height and that height plus `log 2`. -/
lemma log_add_exp_sub_dominant_bounds (a b : ℝ) (hab : a ≤ b) :
    0 ≤ Real.log (Real.exp a + Real.exp b) - b ∧
      Real.log (Real.exp a + Real.exp b) - b ≤ Real.log 2 := by
  have hpos : 0 < Real.exp a + Real.exp b := by positivity
  have hsum : Real.exp b ≤ Real.exp a + Real.exp b := by linarith [Real.exp_pos a]
  have hlower : b ≤ Real.log (Real.exp a + Real.exp b) := by
    calc
      b = Real.log (Real.exp b) := (Real.log_exp b).symm
      _ ≤ Real.log (Real.exp a + Real.exp b) := Real.log_le_log (Real.exp_pos b) hsum
  have htwo : Real.exp a + Real.exp b ≤ 2 * Real.exp b := by
    have h_exp : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    linarith
  have hupper : Real.log (Real.exp a + Real.exp b) ≤ Real.log 2 + b := by
    calc
      Real.log (Real.exp a + Real.exp b) ≤ Real.log (2 * Real.exp b) := Real.log_le_log hpos htwo
      _ = Real.log 2 + b := by
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos b).ne', Real.log_exp]
  exact ⟨sub_nonneg.mpr hlower, by linarith⟩

lemma centered_log_add_exp_close (a b : ℝ → ℝ) (x z : ℝ)
    (hx : a x ≤ b x) (hz : a z ≤ b z) :
    |(Real.log (Real.exp (a x) + Real.exp (b x)) -
        Real.log (Real.exp (a z) + Real.exp (b z))) - (b x - b z)| ≤ Real.log 2 := by
  obtain ⟨hx_lower, hx_upper⟩ := log_add_exp_sub_dominant_bounds (a x) (b x) hx
  obtain ⟨hz_lower, hz_upper⟩ := log_add_exp_sub_dominant_bounds (a z) (b z) hz
  apply abs_le.mpr
  constructor
  · -- The lower bound at x and upper bound at z give the lower comparison.
    linarith [hx_lower, hz_upper]
  · -- The upper bound at x and lower bound at z give the upper comparison.
    linarith [hx_upper, hz_lower]

lemma log_half_add_exp (a b : ℝ) :
    Real.log ((2 : ℝ)⁻¹ * Real.exp a + (2 : ℝ)⁻¹ * Real.exp b) =
      Real.log (Real.exp a + Real.exp b) - Real.log 2 := by
  calc
    Real.log ((2 : ℝ)⁻¹ * Real.exp a + (2 : ℝ)⁻¹ * Real.exp b) =
        Real.log ((2 : ℝ)⁻¹ * (Real.exp a + Real.exp b)) := by congr 1; ring
    _ = Real.log (2 : ℝ)⁻¹ + Real.log (Real.exp a + Real.exp b) :=
      Real.log_mul (by norm_num) (by positivity)
    _ = Real.log (Real.exp a + Real.exp b) - Real.log 2 := by rw [Real.log_inv]; ring

lemma centered_log_half_add_exp_close (a b : ℝ → ℝ) (x z : ℝ)
    (hx : a x ≤ b x) (hz : a z ≤ b z) :
    |(Real.log ((2 : ℝ)⁻¹ * Real.exp (a x) + (2 : ℝ)⁻¹ * Real.exp (b x)) -
        Real.log ((2 : ℝ)⁻¹ * Real.exp (a z) + (2 : ℝ)⁻¹ * Real.exp (b z))) -
      (b x - b z)| ≤ Real.log 2 := by
  -- Centering subtracts the two logarithms, so their half-weight offsets cancel.
  rw [log_half_add_exp, log_half_add_exp]
  convert centered_log_add_exp_close a b x z hx hz using 1; ring_nf

end OpenMathHelpers

/-- S `lem:Vclosetooneofthem`, lines 1931–1959: on each half-line, the centered
log-sum is within `log 2` of the dominant height. -/
theorem mixingV_close_provider (θ : Set.Ioi (0 : ℝ)) (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ X θ) :
    let fV := mixingV p.1 p.2
    (p.1.1 0 ≤ p.2.1 0 → ∀ x ≥ 0,
      |(spatialCenterHeight 0 fV).1 x - (spatialCenterHeight 0 p.2).1 x| ≤ Real.log 2) ∧
    (p.2.1 0 ≤ p.1.1 0 → ∀ x ≤ 0,
      |(spatialCenterHeight 0 fV).1 x - (spatialCenterHeight 0 p.1).1 x| ≤ Real.log 2) := by
  have hdiff : Monotone (fun y => p.2.1 y - p.1.1 y) := by
    have hp' := hp
    simp only [X, Set.mem_ofPred_eq] at hp'
    exact hp'.2.monotone
  have hhalf : (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by norm_num
  dsimp only
  constructor
  · intro h_zero x hx
    have hxx : p.1.1 x ≤ p.2.1 x := by
      have hd := hdiff (show (0 : ℝ) ≤ x from hx)
      change p.2.1 0 - p.1.1 0 ≤ p.2.1 x - p.1.1 x at hd
      linarith
    simpa [mixingV, spatialCenterHeight, spatialCenter, weightedV, hhalf,
      add_comm, mul_comm] using
      (PathLaws.KS.OpenMathHelpers.centered_log_half_add_exp_close
        (fun y => p.1.1 y) (fun y => p.2.1 y) x 0 hxx h_zero)
  · intro h_zero x hx
    have hxx : p.2.1 x ≤ p.1.1 x := by
      have hd := hdiff (show x ≤ (0 : ℝ) from hx)
      change p.2.1 x - p.1.1 x ≤ p.2.1 0 - p.1.1 0 at hd
      linarith
    -- On the minus branch, exchange the heights and apply the same comparison.
    simpa [mixingV, spatialCenterHeight, spatialCenter, weightedV, hhalf,
      add_comm, mul_comm] using
      (PathLaws.KS.OpenMathHelpers.centered_log_half_add_exp_close
        (fun y => p.2.1 y) (fun y => p.1.1 y) x 0 hxx h_zero)

end PathLaws.KS
