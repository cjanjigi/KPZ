module

public import PathLaws.Frozen.KS.Spaces.X

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory ProbabilityTheory

private lemma signs_of_div_slopes
    (f : ℝ → ℝ) (s : ℝ) (hs : 0 < s)
    (hbot : Filter.Tendsto (fun x : ℝ => f x / x) Filter.atBot (nhds s))
    (htop : Filter.Tendsto (fun x : ℝ => f x / x) Filter.atTop (nhds s)) :
    (∀ᶠ x : ℝ in Filter.atBot, f x < 0) ∧
      (∀ᶠ x : ℝ in Filter.atTop, 0 < f x) := by
  have hb0 : ∀ᶠ x : ℝ in Filter.atBot, 0 < f x / x := by
    have hn : Set.Ioi (0 : ℝ) ∈ nhds s := isOpen_Ioi.mem_nhds hs
    simpa only [Set.mem_Ioi] using hbot.eventually hn
  have ht0 : ∀ᶠ x : ℝ in Filter.atTop, 0 < f x / x := by
    have hn : Set.Ioi (0 : ℝ) ∈ nhds s := isOpen_Ioi.mem_nhds hs
    simpa only [Set.mem_Ioi] using htop.eventually hn
  constructor
  · filter_upwards [hb0, Filter.eventually_lt_atBot (0 : ℝ)] with x hx hx0
    rcases (div_pos_iff).mp hx with h | h
    · linarith [h.2]
    · exact h.1
  · filter_upwards [ht0, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
    rcases (div_pos_iff).mp hx with h | h
    · exact h.1
    · linarith [h.2]

private lemma unique_zero_of_eventual_signs
    (f : ℝ → ℝ) (hf : Continuous f) (hm : StrictMono f)
    (hneg : ∀ᶠ x : ℝ in Filter.atBot, f x < 0)
    (hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 < f x) :
    ∃! b : ℝ, f b = 0 := by
  obtain ⟨x, hx⟩ := hneg.exists
  obtain ⟨y, hy⟩ := hpos.exists
  have hxy : x < y := by
    by_contra h
    have hyx : y ≤ x := le_of_not_gt h
    rcases eq_or_lt_of_le hyx with hyx_eq | hyx_lt
    · subst y
      linarith
    · have hlt := hm hyx_lt
      linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f x) (f y) := ⟨hx.le, hy.le⟩
  have him : (0 : ℝ) ∈ f '' Set.Icc x y :=
    intermediate_value_Icc hxy.le hf.continuousOn hmem
  obtain ⟨b, _, hb⟩ := him
  refine ⟨b, hb, ?_⟩
  intro z hz
  exact hm.injective (hz.trans hb.symm)

/-- The profile difference has a unique zero (S, `eq:bfdef`, lines 1142–1146).
Its slopes give opposite signs, and continuity and strict monotonicity give the result. -/
theorem shock_zero_existsUnique_provider (θ : Set.Ioi (0 : ℝ))
    (p : ↥ckpz × ↥ckpz) (hp : p ∈ X θ) :
    ∃! b : ℝ, p.2.1 b - p.1.1 b = 0 := by
  -- The two profile slopes give the difference slope at each end.
  obtain ⟨⟨hMinusTop, hMinusBot, hPlusTop, hPlusBot⟩, hmono⟩ := hp
  have hbot : Filter.Tendsto
      (fun x : ℝ => (p.2.1 x - p.1.1 x) / x)
      Filter.atBot (nhds (θ.1 + θ.1)) := by
    simpa only [sub_div, sub_neg_eq_add] using hPlusBot.sub hMinusBot
  have htop : Filter.Tendsto
      (fun x : ℝ => (p.2.1 x - p.1.1 x) / x)
      Filter.atTop (nhds (θ.1 + θ.1)) := by
    simpa only [sub_div, sub_neg_eq_add] using hPlusTop.sub hMinusTop
  -- Positive quotient limits force opposite signs at the two ends.
  have hsigns := signs_of_div_slopes
    (fun b : ℝ => p.2.1 b - p.1.1 b) (θ.1 + θ.1)
    (add_pos θ.2 θ.2) hbot htop
  -- Apply the intermediate value theorem and use strict increase for uniqueness.
  have hcont : Continuous (fun b : ℝ => p.2.1 b - p.1.1 b) :=
    p.2.2.1.sub p.1.2.1
  exact unique_zero_of_eventual_signs
    (fun b : ℝ => p.2.1 b - p.1.1 b) hcont hmono hsigns.1 hsigns.2

end PathLaws.KS

end
