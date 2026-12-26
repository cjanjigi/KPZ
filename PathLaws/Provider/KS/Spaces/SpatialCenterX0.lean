module

public import PathLaws.Provider.KS.Spaces.SpatialCenterX0Aux
public import PathLaws.Provider.KS.Spaces.SpatialCenterPinned
public import PathLaws.Frozen.KS.Spaces.X0

@[expose] public section

namespace PathLaws.KS

open Filter Set
open scoped Topology

/-- The centering formula is eq. (pidef), and scalar pinning is stated at
lines 816–818. Lean derives preservation of the two-end slopes and strict
increase, assembling these with the cited pinning claim into X₀ membership
(eq. (X0thetadef)). -/
theorem spatialCenter_X0_provider (θ : Set.Ioi (0 : ℝ)) (x : ℝ)
    (p : ↥GreensCDRP.ckpz × ↥GreensCDRP.ckpz)
    (hp : p ∈ X θ) :
    spatialCenterPair x p ∈ X0 θ := by
  -- A fixed translation and subtraction leave each end slope unchanged.
  have top (f : ℝ → ℝ) (a : ℝ) (h : Tendsto (fun y => f y / y) atTop (nhds a)) :
      Tendsto (fun y => (f (x + y) - f x) / y) atTop (nhds a) := by
    have hs : Tendsto (fun y : ℝ => x + y) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_id
    exact centered_slope_of_shift atTop f a x h hs
      (tendsto_const_nhds.div_atTop tendsto_id) (tendsto_const_nhds.div_atTop tendsto_id)
      (eventually_ne_atTop 0) (hs.eventually (eventually_ne_atTop 0))
  have bot (f : ℝ → ℝ) (a : ℝ) (h : Tendsto (fun y => f y / y) atBot (nhds a)) :
      Tendsto (fun y => (f (x + y) - f x) / y) atBot (nhds a) := by
    have hs : Tendsto (fun y : ℝ => x + y) atBot atBot :=
      tendsto_atBot_add_const_left atBot x tendsto_id
    exact centered_slope_of_shift atBot f a x h hs
      (tendsto_const_nhds.div_atBot tendsto_id) (tendsto_const_nhds.div_atBot tendsto_id)
      (eventually_ne_atBot 0) (hs.eventually (eventually_ne_atBot 0))
  -- Apply the slope calculation to both coordinates and both ends.
  rcases hp with ⟨hY, hmono⟩
  refine ⟨⟨?_, ?_⟩, spatialCenter_pinned_provider x p.1,
    spatialCenter_pinned_provider x p.2⟩
  · exact ⟨top p.1.1 _ hY.1, bot p.1.1 _ hY.2.1,
      top p.2.1 _ hY.2.2.1, bot p.2.1 _ hY.2.2.2⟩
  -- Translation preserves order, and the centering constants cancel.
  · intro a b hab
    have h := hmono (show x + a < x + b by linarith)
    change p.2.1 (x + a) - p.2.1 x - (p.1.1 (x + a) - p.1.1 x) <
      p.2.1 (x + b) - p.2.1 x - (p.1.1 (x + b) - p.1.1 x)
    linarith

end PathLaws.KS

end
