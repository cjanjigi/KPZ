module

public import PathLaws.Frozen.KS.ShockCenter.ShockZeroExistsUnique

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The unique crossing coordinate 𝔟[f] (S, `eq:bfdef`, lines 1142–1146). -/
noncomputable def shockZero (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz)
    (hp : p ∈ X θ) : ℝ :=
  Classical.choose (shock_zero_existsUnique θ p hp)


end PathLaws.KS

end
