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

/-- The five properties of one sample of Z and B on the common event Ω₀
in `main:Bus`, from `Bproc.cont` through `Bproc.d`. -/
noncomputable def BusemannPathProperties (Z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle) : Prop :=
  busemann_endpoint_continuity b ∧
  busemann_spatial_monotonicity b ∧
  busemann_cocycle_identity b ∧
  busemann_signed_side_limits b ∧
  busemann_green_recovery Z b

end KPZErgodicity.RealizationTransfer

end
