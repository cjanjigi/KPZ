module

public import KPZHorizon.HorizonJumps.RationalJumpLaw
public import KPZHorizon.SHE.BusemannCanonicalModel
public import KPZHorizon.SHE.BusemannHorizonPathLawWired
public import KPZHorizon.HorizonJumps.BusemannExceptionalEvent
public import KPZHorizon.HorizonJumps.BusemannEdgeDetection
public import KPZHorizon.HorizonJumps.BusemannNonempty

@[expose] public section

open MeasureTheory PathLaws.Queues KPZErgodicity

namespace KPZHorizon

/-- H `thm:jumps_every_edge`: the measurable rational-edge event has full
probability, by the canonical model, horizon readout, exceptional-slope
dichotomy, edge identification, and nonemptiness results. -/
theorem horizon_rational_jumps_probability_one
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ) :
    μ (horizon_full_event ∩ horizonRationalJumpEvent) = 1 := by
  exact horizon_rational_jumps_probability_one_of_deps
    exists_canonical_horizon_busemann
    identDistrib_busemann_horizon_readout
    busemann_exceptional_empty_or_countable_dense_ae
    busemann_horizon_edge_jump_sets
    busemann_exceptional_not_ae_empty_of_horizon_law
    β μ hμ

end KPZHorizon

end
