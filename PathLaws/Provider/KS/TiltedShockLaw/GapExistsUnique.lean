module

public import PathLaws.Frozen.KS.TiltedShockLaw.Gap
public import PathLaws.Frozen.KS.Spaces.X0
import PathLaws.Frozen.KS.GeometryEvolution.AddHeightConstant
import PathLaws.Frozen.KS.ShockCenter.ShockZeroExistsUnique

@[expose] public section

namespace PathLaws.KS.TiltedShockLawLocal

open Filter GreensCDRP KPZErgodicity MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

private theorem offset_mem_X (θ : Ioi (0 : ℝ)) (p : X0 θ) (ζ : ℝ) :
    (p.1.1, addHeightConstant p.1.2 (-ζ)) ∈ X θ := by
  -- The constant offset divided by x vanishes at both ends.
  obtain ⟨⟨hmTop, hmBot, hpTop, hpBot⟩, hmono⟩ := p.2.1
  refine ⟨⟨hmTop, hmBot, ?_, ?_⟩, ?_⟩
  · simpa only [addHeightConstant, add_div, add_zero, id_eq] using hpTop.add (tendsto_id.const_div_atTop (-ζ))
  · simpa only [addHeightConstant, add_div, add_zero, id_eq] using hpBot.add (tendsto_id.const_div_atBot (-ζ))
  · simpa only [addHeightConstant, add_sub_right_comm] using hmono.add_const (-ζ)

/-- Each gap level is the unique shock zero of the offset pair (S, `eq:bfdef`, lines 1142–1146 and 1188–1192). -/
theorem gap_existsUnique_provider (θ : Ioi (0 : ℝ)) (p : X0 θ) (ζ : ℝ) :
    ∃! x : ℝ, gap p.1.1 p.1.2 x = ζ := by
  refine (existsUnique_congr fun x => ?_).mp (shock_zero_existsUnique θ _ (offset_mem_X θ p ζ))
  change _ + -ζ - _ = 0 ↔ gap p.1.1 p.1.2 x = ζ
  rw [gap, add_sub_right_comm, ← sub_eq_add_neg, sub_eq_zero]

end PathLaws.KS.TiltedShockLawLocal

end
