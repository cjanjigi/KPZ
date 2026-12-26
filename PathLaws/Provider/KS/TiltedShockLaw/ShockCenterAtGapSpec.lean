module

public import PathLaws.Frozen.KS.TiltedShockLaw.ShockCenterAtGap
public import PathLaws.Frozen.KS.TiltedShockLaw.IsShockCrossing
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
import PathLaws.Frozen.KS.ShockCenter.ShockZeroSpec
import PathLaws.Frozen.KS.TiltedShockLaw.GapInverseEqIff
import all PathLaws.Provider.KS.TiltedShockLaw.GapExistsUnique

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-- Center the offset pair at its unique crossing (S, `eq:bfdef`, `eq:piShdef`
and `lem:nuhatexpectation`, lines 1142–1154 and 1188–1192). -/
theorem shockCenterAtGap_spec_provider (θ : Ioi (0 : ℝ)) (p : X0 θ) (ζ : ℝ) :
    let q := (p.1.1, addHeightConstant p.1.2 (-ζ))
    ∃ hq : q ∈ X θ, shockZero θ q hq = gapInverse p ζ ∧
      isShockCrossing q.1 q.2 (gapInverse p ζ) ∧
      (shockCenterAtGap θ p ζ).1 = shockCenter θ q hq := by
  let q := (p.1.1, addHeightConstant p.1.2 (-ζ))
  have hq : q ∈ X θ := offset_mem_X θ p ζ
  -- The zero of the offset gap is the original inverse-gap coordinate.
  have h := shockZero_spec θ q hq
  have hzero : shockZero θ q hq = gapInverse p ζ := by
    rw [eq_comm, gapInverse_eq_iff]
    have hz : p.1.2.1 (shockZero θ q hq) + -ζ - p.1.1.1 (shockZero θ q hq) = 0 := h.1
    rwa [add_sub_right_comm, ← sub_eq_add_neg, sub_eq_zero] at hz
  refine ⟨hq, hzero, fun x => ?_, ?_⟩
  · rw [← hzero]
    exact ⟨fun hx => h.2 x (sub_eq_zero.mpr hx.symm), fun hx => hx ▸ (sub_eq_zero.mp h.1).symm⟩
  · -- Subtracting the value at the crossing cancels the plus-profile offset.
    rw [shockCenter, hzero]
    refine Prod.ext rfl (Subtype.ext (funext fun x => ?_))
    change p.1.2.1 (_ + x) - p.1.2.1 _ = (p.1.2.1 (_ + x) + -ζ) - (p.1.2.1 _ + -ζ)
    ring

end PathLaws.KS.TiltedShockLawLocal

end
