module

public import PathLaws.Frozen.KS.Spaces.HasTwoEndSlopes
public import PathLaws.Frozen.KS.Spaces.SpatialCenter

@[expose] public section

namespace PathLaws.KS

open Filter
open scoped Topology

private theorem center_limit (l : Filter ℝ) (x a : ℝ) (f : ℝ → ℝ)
    (h : Tendsto (fun y => f y / y) l (𝓝 a))
    (hs : Tendsto (fun y => x + y) l l)
    (hc : ∀ c : ℝ, Tendsto (fun y => c / y) l (𝓝 0))
    (hne : ∀ᶠ y : ℝ in l, y ≠ 0) :
    Tendsto (fun y => (f (x + y) - f x) / y) l (𝓝 a) := by
  -- Translate the argument; the shifted slope has the same limit.
  have hshift := h.comp hs
  -- The change of denominator contributes a factor tending to one.
  have hratio : Tendsto (fun y : ℝ => (x + y) / y) l (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ => x / y + 1) l (𝓝 (0 + 1)) :=
      (hc x).add tendsto_const_nhds
    apply (show Tendsto (fun y : ℝ => x / y + 1) l (𝓝 1) from by simpa using ht).congr'
    filter_upwards [hne] with y hy
    simp [add_div, hy]
  have hm := hshift.mul hratio
  -- The centering constant vanishes after division by the coordinate.
  have hz := hc (f x)
  -- Cancellation is valid eventually because the shifted coordinate escapes zero.
  have he : ∀ᶠ y in l, x + y ≠ 0 := hs.eventually hne
  have : Tendsto (fun y => (f (x + y) - f x) / y) l (𝓝 (a * 1 - 0)) := by
    apply (hm.sub hz).congr'
    filter_upwards [he] with y hy
    simp only [sub_div]
    dsimp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hy]
  simpa using this

/-- S, eq. (pidef) defines the spatial centering formula; this helper derives
preservation of the two slopes in eq. (Ythetadef) by shifting the quotient,
correcting its denominator, and subtracting the vanishing centering term. -/
theorem spatialCenter_slope_provider (x a : ℝ) (f : ↥GreensCDRP.ckpz)
    (h : hasTwoEndSlopes a f.1) :
    hasTwoEndSlopes a (spatialCenter x f.1) := by
  constructor
  · exact center_limit atBot x a f.1 h.1 (by simpa [add_comm] using tendsto_atBot_add_const_right atBot x tendsto_id) (fun c => tendsto_const_nhds.div_atBot tendsto_id) (eventually_ne_atBot 0)
  · exact center_limit atTop x a f.1 h.2 (by simpa [add_comm] using tendsto_atTop_add_const_right atTop x tendsto_id) (fun c => tendsto_const_nhds.div_atTop tendsto_id) (eventually_ne_atTop 0)

end PathLaws.KS
end
