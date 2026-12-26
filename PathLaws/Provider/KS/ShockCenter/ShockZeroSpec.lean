module

public import PathLaws.Frozen.KS.ShockCenter.ShockZero

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

/-- The profiles agree precisely at the crossing coordinate (S, `eq:bfdef`, lines 1142–1146).
Use the defining property and uniqueness of the chosen zero. -/
theorem shockZero_spec_provider (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz) (hp : p ∈ X θ) :
    p.2.1 (shockZero θ p hp) - p.1.1 (shockZero θ p hp) = 0 ∧
      ∀ b : ℝ, p.2.1 b - p.1.1 b = 0 → b = shockZero θ p hp :=
  Classical.choose_spec (shock_zero_existsUnique θ p hp)


end PathLaws.KS

end
