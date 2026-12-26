module

public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationEnvelope

@[expose] public section

namespace PathLaws.KS

open Set

/-- Rational evaluations represent the deviation envelope, supplying an implicit step in `eq:Mdef`. -/
theorem deviationEnvelope_rational_provider (θ ε : ℝ) (J : deviationFiniteLocus θ ε)
    (hJ : Continuous J.val) :
    deviationEnvelope θ ε J =
      sSup (range (fun q : ℚ => |J.val q - J.val 0 - 2 * θ * q| - ε * |(q : ℝ)|)) := by
  -- The expression defining the envelope is continuous and bounded above.
  let f : ℝ → ℝ := fun x => |J.val x - J.val 0 - 2 * θ * x| - ε * |x|
  have hf : Continuous f := ((hJ.sub continuous_const).sub
    (continuous_const.mul continuous_id)).abs.sub (continuous_const.mul continuous_id.abs)
  have hb : BddAbove (range f) := J.property
  -- Apply the dense-set supremum theorem to the range of the rational cast.
  have hd := Rat.denseRange_cast.ciSup hf hb
  change sSup (range f) = sSup (range (fun q : ℚ => f q))
  rw [iSup_range' f (Rat.cast : ℚ → ℝ), ← sSup_range, ← sSup_range] at hd
  exact hd.symm

end PathLaws.KS

end
