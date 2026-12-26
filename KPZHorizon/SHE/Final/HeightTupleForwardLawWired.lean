module

public import KPZHorizon.SHE.Final.HeightTupleForwardLaw
public import KPZHorizon.SHE.Final.HeightTupleTimeScaling

@[expose] public section

open Filter MeasureTheory ProbabilityTheory KPZErgodicity PathLaws.Queues
open scoped Topology NNReal

namespace KPZHorizon

/-- H `joint_invar`, `thm:Busedrift` and KH-E2. The canonical two-sided
extension has the joint forward law of the given evolution on the independent
initial-tuple and noise product, using the scaled Busemann height path factor.
Source: KH-PLAN-FINAL, `exists_kpz_height_forward_path_law`. -/
theorem exists_kpz_height_forward_path_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (WΩ : GreensCDRP.SpaceTimeNoise Ω) (hWΩ : GreensCDRP.IsWhiteNoise μ WΩ)
    (ZΩ : GreensCDRP.NormalizedGreenField Ω)
    (hZΩ : GreensCDRP.IsNormalizedGreenField μ WΩ ZΩ)
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (β : PositiveTemperature) (k : ℕ) (lam : OrderedDrifts k)
    (S : KpzHeightEvolution Ω lam.1)
    (hSm : ∀ t : ℝ≥0, Measurable (fun p : Ω × HeightSlopeState lam.1 => S p.1 t p.2))
    (hS : ∀ F : HeightSlopeState lam.1, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      is_kpz_height_evolution (ZΩ ω) β F.1 t (S ω t F).1)
    (ν : ProbabilityMeasure (HeightSlopeState lam.1))
    (hν : is_mu β lam (Measure.map (fun F : HeightSlopeState lam.1 => F.1) ν)) :
    ∃ Q : Measure (ℝ → HeightSlopeState lam.1), IsProbabilityMeasure Q ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) Q Q) ∧
      (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) Q) ∧
      Measure.map (fun p : ℝ → HeightSlopeState lam.1 => p 0) Q = ν ∧
      Measure.map (fun p : ℝ → HeightSlopeState lam.1 => fun t : ℝ≥0 => p t) Q =
        kpzHeightPathLaw μ lam.1 S ν (Measurable.of_eval hSm) := by
  exact exists_kpz_height_forward_path_law_of_deps
    exists_scaled_busemann_height_path_factor μ WΩ hWΩ ZΩ hZΩ ι P W hW hrecall Z hZ B hB
    β k lam S hSm hS ν hν

end KPZHorizon

end
