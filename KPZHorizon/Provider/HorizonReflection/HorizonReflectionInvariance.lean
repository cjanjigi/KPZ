module

public import KPZHorizon.HorizonReflection.FiniteLawReduction
public import KPZHorizon.HorizonReflection.ReflectedTupleLawWired

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.Queues

namespace KPZHorizon

/-- H `thm:dist_invar(iv)` and `itm:reflinv`, using the ordered finite-law
result from task KH-PROVE-LAST-REFLECT-FDD. -/
theorem horizon_reflection_invariance_provider_of_deps
    (h_horizon_reflected_ordered_tuple_law :
      ∀ (β : PositiveTemperature) (μ : Measure HorizonPath)
        (_hμ : is_kpz_horizon_law β μ),
        ∀ (n : ℕ) (lam : OrderedDrifts n),
          IdentDistrib
            (fun F : HorizonPath => fun i =>
              (F.1 (-lam.1 i)).comp ⟨fun x : ℝ => -x, continuous_neg⟩)
            (fun F : HorizonPath => fun i => F.1 (lam.1 i)) μ μ)
    (β : PositiveTemperature) (μ : Measure HorizonPath)
    (_hμ : is_kpz_horizon_law β μ) :
    IdentDistrib horizonReflectedFamily (fun F : HorizonPath => F.1) μ μ := by
  -- Apply the finite-law equivalence from its ordered tuple characterization.
  exact (horizon_reflection_invariance_iff_ordered_finite_laws β μ _hμ).2
    (h_horizon_reflected_ordered_tuple_law β μ _hμ)

/-- H `itm:reflinv` and `thm:dist_invar(iv)` give the reflected horizon
family the original horizon law, using the ordered tuple law from
`horizon_reflected_ordered_tuple_law` (KH-PROVE-LAST-REFLECT-FDD). -/
theorem horizon_reflection_invariance_provider (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib horizonReflectedFamily (fun F : HorizonPath => F.1) μ μ := by
  exact horizon_reflection_invariance_provider_of_deps
    horizon_reflected_ordered_tuple_law β μ hμ

end KPZHorizon

end
