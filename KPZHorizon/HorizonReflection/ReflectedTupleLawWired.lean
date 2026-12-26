module

public import KPZHorizon.HorizonReflection.ReflectedTupleLaw
public import KPZHorizon.SHE.BusemannCanonicalModel
public import KPZHorizon.SHE.BusemannHorizonPathLawWired

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

/-- H `itm:reflinv` on ordered deterministic drifts, using the canonical
model and simultaneous Busemann readout from KH-PROVE-LAST-MODEL and
KH-PROVE-LAST-IDENTIFY. -/
theorem horizon_reflected_ordered_tuple_law
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ) :
    ∀ (n : ℕ) (lam : OrderedDrifts n),
      IdentDistrib
        (fun F : HorizonPath => fun i =>
          (F.1 (-lam.1 i)).comp ⟨fun x : ℝ => -x, continuous_neg⟩)
        (fun F : HorizonPath => fun i => F.1 (lam.1 i)) μ μ := by
  exact horizon_reflected_ordered_tuple_law_of_deps
    exists_canonical_horizon_busemann identDistrib_busemann_horizon_readout β μ hμ

end KPZHorizon

end
