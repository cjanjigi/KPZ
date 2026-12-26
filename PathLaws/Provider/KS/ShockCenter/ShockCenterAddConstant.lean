module

public import PathLaws.Frozen.KS.ShockCenter.ShockCenter
public import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
public import PathLaws.Frozen.KS.ShockCenter.ShockZeroSpec

@[expose] public section

namespace PathLaws.KS

open GreensCDRP Filter
open scoped Topology

/-- A common height shift leaves shock centering unchanged (S, Lemma `lem:shift_Sh`). -/
theorem shockCenter_add_constant_provider (θ : Set.Ioi (0 : ℝ)) (p : ↥ckpz × ↥ckpz)
    (hp : p ∈ X θ) (c : ℝ) :
    let q := (addHeightConstant p.1 c, addHeightConstant p.2 c)
    ∃ hq : q ∈ X θ, shockCenter θ p hp = shockCenter θ q hq := by
  -- The constant divided by the spatial coordinate vanishes at both ends.
  have ht (f : ↥ckpz) (a : ℝ) (h : Tendsto (fun x : ℝ => f.1 x / x) atTop (nhds a)) :
      Tendsto (fun x : ℝ => (addHeightConstant f c).1 x / x) atTop (nhds a) := by
    simpa only [addHeightConstant, add_div, add_zero, id_eq] using h.add (tendsto_id.const_div_atTop c)
  have hb (f : ↥ckpz) (a : ℝ) (h : Tendsto (fun x : ℝ => f.1 x / x) atBot (nhds a)) :
      Tendsto (fun x : ℝ => (addHeightConstant f c).1 x / x) atBot (nhds a) := by
    simpa only [addHeightConstant, add_div, add_zero, id_eq] using h.add (tendsto_id.const_div_atBot c)
  -- The common shift cancels in the difference of profiles.
  have hq : (addHeightConstant p.1 c, addHeightConstant p.2 c) ∈ X θ := by
    refine ⟨⟨ht _ _ hp.1.1, hb _ _ hp.1.2.1, ht _ _ hp.1.2.2.1, hb _ _ hp.1.2.2.2⟩, ?_⟩
    simpa only [addHeightConstant, add_sub_add_right_eq_sub] using hp.2
  refine ⟨hq, ?_⟩
  -- Uniqueness identifies the two crossing coordinates.
  have hz : shockZero θ p hp = shockZero θ (addHeightConstant p.1 c, addHeightConstant p.2 c) hq := by
    apply (shockZero_spec θ _ hq).2
    have h := (shockZero_spec θ p hp).1
    simpa only [addHeightConstant, add_sub_add_right_eq_sub] using h
  -- Centering subtracts the same constant from each component.
  rw [shockCenter, shockCenter, hz]
  apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
    simp only [spatialCenterPair, spatialCenterHeight, spatialCenter, addHeightConstant]
  all_goals ring

end PathLaws.KS

end
