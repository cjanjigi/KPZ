module

public import KPZErgodicity.Frozen.Main.HeightTuple.IsErgodicHeightTupleInitial

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open MeasureTheory AppendixCExtension

/-- The ergodic initial-law condition in `thm:KPZinv-n.ii` transfers along
equality of the forward height tuple laws. -/
theorem ergodic_height_initial_of_path_law_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (M : SHEModel Ω) (M' : SHEModel Ω') {n : ℕ}
    (ν : Measure (HeightTuple n))
    (hpath : heightTuplePathLaw M ν = heightTuplePathLaw M' ν)
    (hν : is_ergodic_height_tuple_initial M ν) :
    is_ergodic_height_tuple_initial M' ν := by
  -- Keep the stationary witness and transfer invariance at each forward time.
  obtain ⟨hinv, R, hprob, hshift, hforward, herg⟩ := hν
  refine ⟨?_, R, hprob, hshift, ?_, herg⟩
  · intro t
    rw [← hpath]
    exact hinv t
  -- The witness has the same forward restriction in the second model.
  · exact hforward.trans hpath

end KPZErgodicity.RealizationTransfer.Proofs
end
