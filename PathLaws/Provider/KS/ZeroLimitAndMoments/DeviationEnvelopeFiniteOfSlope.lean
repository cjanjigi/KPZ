module

public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.ZeroLimitAndMoments.DeviationFiniteLocus
public import PathLaws.Provider.KS.ZeroLimitAndMoments.DeviationEnvelopeFiniteOfSlopeAux

@[expose] public section

namespace PathLaws.KS

open Set
open scoped Topology

/-- The slope and continuity imply finiteness in `eq:Mdef`, S lines 2213–2225.
The slope limits bound both tails, and continuity bounds the remaining compact interval. -/
theorem deviationEnvelope_finite_of_slope_provider (J : ℝ → ℝ) (θ ε : ℝ) (hε : 0 < ε)
    (hJ : Continuous J)
    (hSlope : hasTwoEndSlopes (2 * θ) J) :
    J ∈ deviationFiniteLocus θ ε := by
  -- The two end limits give a common radius outside which the envelope is nonpositive.
  obtain ⟨R, hR⟩ := deviation_tail_bound J θ ε hε hSlope
  let f : ℝ → ℝ := fun x => |J x - J 0 - 2 * θ * x| - ε * |x|
  -- The envelope function is continuous on the compact central interval.
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hcompact : IsCompact (f '' Set.Icc (-R) R) :=
    isCompact_Icc.image hf
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  refine ⟨max M 0, ?_⟩
  rintro y ⟨x, rfl⟩
  by_cases hx : |x| ≤ R
  · have hxIcc : x ∈ Set.Icc (-R) R := by
      exact abs_le.mp hx
    have hfx : f x ∈ f '' Set.Icc (-R) R := ⟨x, hxIcc, rfl⟩
    exact le_trans (hM hfx) (le_max_left _ _)
  · have hRabs : R ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hfx : f x ≤ 0 := by
      dsimp [f]
      exact hR x hRabs
    exact le_trans hfx (le_max_right _ _)

end PathLaws.KS

end
