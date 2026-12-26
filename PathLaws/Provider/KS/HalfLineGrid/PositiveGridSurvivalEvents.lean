module

public import PathLaws.Frozen.KS.HalfLineGrid.PositiveGridSurvival
public import PathLaws.Frozen.KS.HalfLineGrid.PositivePrecutGridSurvival

@[expose] public section

namespace PathLaws.KS

open GreensCDRP MeasureTheory Set

/-- The mesh events in KS, `eq:phiepsdef`, are measurable, and the terminal
comparison in KS-E41 holds for paths with positive terminal value. -/
theorem positiveGridSurvival_events_provider (ε : Ioi (0 : ℝ)) (t : ℝ) (ht : 0 < t) :
    MeasurableSet (positiveGridSurvival ε ⟨t, ht⟩) ∧
    MeasurableSet (positivePrecutGridSurvival ε ⟨t, ht⟩) ∧
    ∀ Y : GreensCDRP.Path 0 t, 0 < Y ⟨t, ht.le, le_rfl⟩ →
      (Y ∈ positiveGridSurvival ε ⟨t, ht⟩ ↔ Y ∈ positivePrecutGridSurvival ε ⟨t, ht⟩) := by
  classical
  -- Each integer labels at most one mesh coordinate.
  have mesh_measurable (P : Icc (0 : ℝ) t → Prop) :
      MeasurableSet {Y : GreensCDRP.Path 0 t | ∀ s, P s →
        (∃ k : ℤ, (s : ℝ) = k * (ε : ℝ)) → 0 < Y s} := by
    let E : ℤ → Set (GreensCDRP.Path 0 t) := fun k =>
      if h : (k : ℝ) * ε ∈ Icc (0 : ℝ) t then
        if P ⟨(k : ℝ) * ε, h⟩ then
          {Y | 0 < Y ⟨(k : ℝ) * ε, h⟩}
        else univ
      else univ
    have hE (k : ℤ) : MeasurableSet (E k) := by
      dsimp [E]
      split
      next h =>
        split
        · exact isOpen_Ioi.measurableSet.preimage (continuous_eval_const (⟨(k : ℝ) * ε, h⟩ : Icc (0 : ℝ) t) : Continuous (fun Y : GreensCDRP.Path 0 t => Y ⟨(k : ℝ) * ε, h⟩)).measurable
        · exact MeasurableSet.univ
      · exact MeasurableSet.univ
    have heq : {Y : GreensCDRP.Path 0 t | ∀ s, P s →
        (∃ k : ℤ, (s : ℝ) = k * (ε : ℝ)) → 0 < Y s} = ⋂ k, E k := by
      ext Y
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h k
        dsimp [E]
        split
        next hk =>
          split
          next hp => exact h _ hp ⟨k, rfl⟩
          · trivial
        · trivial
      · intro h s hs ⟨k, hk⟩
        have hk' : (k : ℝ) * ε ∈ Icc (0 : ℝ) t := by simp [← hk, s.property]
        have hsk : (⟨(k : ℝ) * ε, hk'⟩ : Icc (0 : ℝ) t) = s := Subtype.ext hk.symm
        have hp : P ⟨(k : ℝ) * ε, hk'⟩ := hsk ▸ hs
        have hh := h k
        simp only [E, dite_eq_left hk', ite_eq_left hp, mem_ofPred_eq] at hh
        simpa only [hsk] using hh
    rw [heq]
    exact MeasurableSet.iInter hE
  refine ⟨?_, ?_, ?_⟩
  · simpa [positiveGridSurvival] using mesh_measurable (fun _ => True)
  · simpa [positivePrecutGridSurvival] using mesh_measurable (fun s => (s : ℝ) < t)
  · intro Y hY
    constructor
    · intro h s _ hs
      exact h s hs
    · intro h s hs
      by_cases hst : (s : ℝ) < t
      · exact h s hst hs
      · have heq : s = ⟨t, ht.le, le_rfl⟩ := Subtype.ext (le_antisymm s.property.2 (le_of_not_gt hst))
        simpa only [heq] using hY

end PathLaws.KS

end
