module

public import KPZErgodicity.Main.Synchronization.GlobalBasinStateConvergence

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

open AppendixCExtension Filter MeasureTheory
open scoped NNReal Topology

/-- In the pullback ratio for `1f1s-cv`, kernel covariance `eq:cov.shift` turns
`GreensCDRP.she_solution_value` for the normalized input into a positive
finite line integral for the original input. -/
theorem positive_finite_integral_of_shifted_she_value
    (z z' : GreensCDRP.NormalizedGreenFunction) (t x : ℝ) (ht : 0 < t)
    (F : AppendixC.InitialDatum) (r : AppendixC.NonpositiveTime) (hr : r.1 < 0)
    (p : Profile) (hF : ∀ y : ℝ, (F r y : ℝ) = p.1 y)
    (hgreen : ∀ y : ℝ, GreensCDRP.greenFunction z' 1 0 y t x ht =
      AppendixC.green z r.1 y 0 x hr)
    (v : ℝ) (hv : GreensCDRP.she_solution_value z' 1 0 t x ht (normalize p).1.1 v) :
    AppendixC.positive_finite_integral
        (fun y => AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) Set.univ ∧
    (∫ y in Set.univ, AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) = p.1 0 * v := by
  obtain ⟨_, _, _, hint, hvpos, _, hvalue⟩ := hv
  have hp : 0 < p.1 0 := p.2.2.1 0
  -- Translate the kernel and undo the normalization in the integrand.
  have hproduct : (fun y => AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) =
      (fun y => p.1 0 * (GreensCDRP.greenFunction z' 1 0 y t x ht * (normalize p).1.1 y)) := by
    funext y
    rw [hF y, hgreen y]
    change AppendixC.green z r.1 y 0 x hr * p.1 y =
      p.1 0 * (AppendixC.green z r.1 y 0 x hr * (p.1 y / p.1 0))
    field_simp
  -- Rescaling preserves integrability and gives a positive integral.
  have hscaled := hint.const_mul (p.1 0)
  have hintegral :
      (∫ y in Set.univ, AppendixC.green z r.1 y 0 x hr * (F r y : ℝ)) = p.1 0 * v := by
    rw [setIntegral_univ, hproduct, integral_const_mul, ← hvalue]
  refine ⟨⟨?_, hintegral ▸ mul_pos hp hvpos⟩, hintegral⟩
  rw [integrableOn_univ, hproduct]
  exact hscaled

end KPZErgodicity.RealizationTransfer.Proofs

end
