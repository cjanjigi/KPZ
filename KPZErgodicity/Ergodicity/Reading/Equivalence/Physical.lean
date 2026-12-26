module

public import KPZErgodicity.Ergodicity.Reading.Equivalence

/-! # Identification with the proved statements

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
Time and space range over ℝ, ℕ starts at zero and β = 1 for the physical solution.
The measurable path domain is a subtype in both formulations.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported
open scoped RealizationTransferSignedCocycle

namespace KPZErgodicity.Reading.Transfer


/-- The full physical path event is identical after transferring the model. -/
theorem regular_event {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    IsRegularSample M = AppendixCExtension.IsRegularSample (model M) := by
  -- The validity guards agree at every time. Thus both continuity fields
  -- refer to the same solution, including at the initial time.
  funext ω
  apply propext
  constructor
  · intro h s f
    exact ⟨(h s f).valid, (h s f).continuous⟩
  · intro h s f
    exact ⟨(h s f).valid, (h s f).continuous⟩

/-- Equal sample domains and pointwise readings give the same restricted product law. -/
theorem restricted_law {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) (Q : Measure X) {p q : Ω → Prop} (h : p = q)
    (F : Subtype p × X → Y) (G : Subtype q × X → Y)
    (he : ∀ ω hp hq x, F (⟨ω, hp⟩, x) = G (⟨ω, hq⟩, x)) :
    Measure.map F ((P.comap Subtype.val).prod Q) =
      Measure.map G ((P.comap Subtype.val).prod Q) := by
  -- Identify the subtypes before comparing the two pushforwards.
  subst q
  have hf : F = G := funext fun x => he x.1.1 x.1.2 x.1.2 x.2
  rw [hf]

/-- The normalized SHE time marginals agree on the physical event. -/
theorem invariant_iff {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ν : Measure State) :
    IsInvariantInitial M ν ↔ AppendixCExtension.is_invariant_initial (model M) ν := by
  unfold IsInvariantInitial AppendixCExtension.is_invariant_initial
  -- Identify the marginal at each admissible time.
  refine forall_congr' fun t => forall_congr' fun h => ?_
  exact iff_of_eq (congrArg (· = ν) (restricted_law M.probability ν (regular_event M)
    (fun z => physicalFlow M 0 ⟨t, h⟩ z.1 z.2)
    (fun z => AppendixCExtension.sols (model M) 0 ⟨t, h⟩ z.1 z.2)
    (fun _ _ _ _ => rfl)))

/-- The entire forward physical state law agrees. -/
theorem forward_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ν : Measure State) :
    forwardStateLaw M ν = AppendixCExtension.forwardStateLaw (model M) ν :=
  restricted_law M.probability ν (regular_event M)
    (fun z t => physicalFlow M 0 t z.1 z.2)
    (fun z t => AppendixCExtension.sols (model M) 0 t z.1 z.2) (fun _ _ _ _ => rfl)

/-- Two-sided stationary extensions have the same forward law and invariant events. -/
theorem ergodic_iff {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ν : Measure State) :
    IsErgodicInitial M ν ↔ AppendixCExtension.is_ergodic_initial (model M) ν := by
  -- Transfer the common one-time law and then the restriction to nonnegative time.
  unfold IsErgodicInitial AppendixCExtension.is_ergodic_initial
  rw [invariant_iff, forward_law]
  rfl

/-- The height path law uses the same log profile on each regular sample. -/
theorem height_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ν : Measure HeightState) :
    heightPathLaw M ν = KPZErgodicity.heightPathLaw (model M) ν :=
  restricted_law M.probability ν (regular_event M)
    (fun z t => heightStateEvolution M 0 t z.1 z.2)
    (fun z t => KPZErgodicity.heightStateEvolution (model M) 0 t z.1 z.2) (fun _ _ _ _ => rfl)

/-- The common sample is preserved before taking the height tuple law. -/
theorem height_tuple_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) {n : ℕ}
    (ν : Measure (HeightTuple n)) :
    heightTuplePathLaw M ν = KPZErgodicity.heightTuplePathLaw (model M) ν :=
  restricted_law M.probability ν (regular_event M)
    (fun z t => heightTupleEvolution M 0 t z.1 z.2)
    (fun z t => KPZErgodicity.heightTupleEvolution (model M) 0 t z.1 z.2) (fun _ _ _ _ => rfl)

/-- Joint stationarity and ergodicity test the same restricted law. -/
theorem joint_ergodic_iff {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) {n : ℕ}
    (ν : Measure (HeightTuple n)) :
    IsErgodicHeightTupleInitial M ν ↔
      KPZErgodicity.is_ergodic_height_tuple_initial (model M) ν := by
  -- The joint law determines both the marginals and the forward restriction.
  unfold IsErgodicHeightTupleInitial IsInvariantHeightTupleInitial
    KPZErgodicity.is_ergodic_height_tuple_initial KPZErgodicity.is_invariant_height_tuple_initial
  rw [height_tuple_law]
  rfl

end KPZErgodicity.Reading.Transfer

end

end
