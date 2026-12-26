module

public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannEndpointContinuity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSpatialMonotonicity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannCocycleIdentity
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannSignedSideLimits
public import KPZErgodicity.Frozen.Main.BusemannDense.BusemannGreenRecovery

@[expose] public section

namespace KPZErgodicity.RealizationTransfer

open MeasureTheory ProbabilityTheory

/-- In `Bproc.BM`, the spatial increments of B at time t and signed slope λ
have the law of two-sided Brownian increments with drift λ. -/
noncomputable def HasBrownianMarginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : Ω → SignedCocycle)
    (t lam : ℝ) (sig : BusemannSign) : Prop :=
  ∀ BM : Measure C(ℝ, ℝ),
    PathLaws.is_two_sided_brownian_with_drift (fun f => f) BM 1 0 →
    IdentDistrib (fun ω => signedSpatialIncrements (B ω) lam sig t)
      (fun f => brownianSpatialIncrements f lam) P BM

end KPZErgodicity.RealizationTransfer

end
