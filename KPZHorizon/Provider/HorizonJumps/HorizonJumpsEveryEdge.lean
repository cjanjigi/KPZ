module

public import KPZHorizon.Provider.HorizonJumps.MeasurableSetHorizonRationalJumps
public import KPZHorizon.Provider.HorizonJumps.HorizonRationalJumpsIff
public import KPZHorizon.Frozen.Horizon.IsKpzHorizonLaw
public import KPZHorizon.HorizonJumps.RationalJumpLawWired

@[expose] public section

open MeasureTheory PathLaws.Queues

namespace KPZHorizon

set_option linter.unusedVariables false in
/-- H `thm:jumps_every_edge`, using the joint-law transfer of
`cor:SHEBuse=KPZH` and assuming the rational-edge probability result from
task KH-PROVE-LAST-RATIONAL-LAW. -/
theorem horizon_jumps_every_edge_provider_of_deps
    (h_horizon_rational_jumps_probability_one :
      ∀ (β : PositiveTemperature) (μ : Measure HorizonPath)
        (hμ : is_kpz_horizon_law β μ),
        μ (horizon_full_event ∩ horizonRationalJumpEvent) = 1)
    (β : PathLaws.Queues.PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    ∃ E : Set HorizonPath, MeasurableSet E ∧ P E = 1 ∧
      ∀ F ∈ E, F ∈ horizonJumpEvent := by
  -- Use the full domain and rational jumps as the common full-measure event.
  refine ⟨horizon_full_event ∩ horizonRationalJumpEvent,
    measurableSet_horizon_rational_jumps_provider, ?_, ?_⟩
  · exact h_horizon_rational_jumps_probability_one β P hP
  · intro F hF
    exact (horizon_rational_jumps_iff_provider F hF.1).mp hF.2

/-- H `thm:jumps_every_edge`: the full rational-edge event supplies one
measurable full event on which every nondegenerate edge jumps. -/
theorem horizon_jumps_every_edge_provider (β : PathLaws.Queues.PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    ∃ E : Set HorizonPath, MeasurableSet E ∧ P E = 1 ∧
      ∀ F ∈ E, F ∈ horizonJumpEvent := by
  exact horizon_jumps_every_edge_provider_of_deps
    horizon_rational_jumps_probability_one β P hP

end KPZHorizon

end
