-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
import PathLaws.Provider.KS.ShockCenter.ShockCenterAddConstant

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- A common vertical shift preserves shock centering (S, Lemma 2.15,
`lem:shift_Sh`, lines 1228–1230).
Adding constants preserves the two end slopes. The common constant cancels in
the profile difference, hence preserves the zero, and cancels again in centering. -/
theorem shockCenter_add_constant (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz)
    (hp : p ∈ X θ) (c : ℝ) :
    let q := (addHeightConstant p.1 c, addHeightConstant p.2 c)
    ∃ hq : q ∈ X θ, shockCenter θ p hp = shockCenter θ q hq :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.KS.shockCenter_add_constant_provider θ p hp c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.KS

end
-- FROZEN_ANCHOR_SUFFIX_END
