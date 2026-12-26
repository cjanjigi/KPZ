module

public import PathLaws.Frozen.KS.ShockCenter.ShockZero
public import PathLaws.Provider.KS.Spaces.XBorelAux
import PathLaws.Frozen.KS.ShockCenter.ShockZeroSpec

@[expose] public section

namespace PathLaws.KS

open GreensCDRP Filter MeasureTheory ProbabilityTheory Topology

/-- The crossing coordinate 𝔟 is continuous on 𝒳(θ). The paper defines 𝔟 in `eq:bfdef`
(S, lines 1142–1146) and uses its continuity without proof; this continuity argument is the
formalization's own step. Bracket the crossing by two points and use continuity of
evaluation to preserve both signs. -/
theorem shockZero_continuous_provider (θ : Set.Ioi (0 : ℝ)) :
    Continuous (fun p : ↥(X θ) => shockZero θ p.1 p.2) := by
  -- The difference at either fixed endpoint varies continuously with the pair.
  have hd (x : ℝ) : Continuous (fun q : ↥ckpz × ↥ckpz => q.2.1 x - q.1.1 x) := by
    exact (continuous_height_eval x).comp continuous_snd |>.sub ((continuous_height_eval x).comp continuous_fst)
  -- For each tolerance, trap the unique zero between nearby points.
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let b := shockZero θ p.1 p.2
  have hs := (shockZero_spec θ p.1 p.2).1
  have hm := p.2.2
  have hlo : p.1.2.1 (b - ε / 2) - p.1.1.1 (b - ε / 2) < 0 := by
    have := hm (show b - ε / 2 < b by linarith)
    linarith
  have hhi : 0 < p.1.2.1 (b + ε / 2) - p.1.1.1 (b + ε / 2) := by
    have := hm (show b < b + ε / 2 by linarith)
    linarith
  have hnear : ∀ᶠ q : ↥(X θ) in 𝓝 p,
      q.1.2.1 (b - ε / 2) - q.1.1.1 (b - ε / 2) < 0 ∧
      0 < q.1.2.1 (b + ε / 2) - q.1.1.1 (b + ε / 2) := by
    have h1 := ((hd (b - ε / 2)).comp (continuous_subtype_val : Continuous (fun q : ↥(X θ) => q.1))).continuousAt (x := p)
    have h2 := ((hd (b + ε / 2)).comp (continuous_subtype_val : Continuous (fun q : ↥(X θ) => q.1))).continuousAt (x := p)
    filter_upwards [h1.eventually (isOpen_Iio.mem_nhds hlo), h2.eventually (isOpen_Ioi.mem_nhds hhi)]
    intro q hq1 hq2
    exact ⟨hq1, hq2⟩
  filter_upwards [hnear] with q hq
  have hroot := (shockZero_spec θ q.1 q.2).1
  have hleft : b - ε / 2 < shockZero θ q.1 q.2 := by
    by_contra h
    have hle : shockZero θ q.1 q.2 ≤ b - ε / 2 := le_of_not_gt h
    have hmono := q.2.2.monotone hle
    linarith [hroot, hq.1]
  have hright : shockZero θ q.1 q.2 < b + ε / 2 := by
    by_contra h
    have hle : b + ε / 2 ≤ shockZero θ q.1 q.2 := le_of_not_gt h
    have hmono := q.2.2.monotone hle
    linarith [hroot, hq.2]
  change dist (shockZero θ q.1 q.2) (shockZero θ p.1 p.2) < ε
  rw [Real.dist_eq]
  rw [abs_lt]
  constructor <;> linarith

end PathLaws.KS

end
