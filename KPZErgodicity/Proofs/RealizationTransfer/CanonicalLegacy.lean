module

public import KPZErgodicity.Main.Provider.Busemann.ExistsBusemannProcess
public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannTotallyErgodic
public import KPZErgodicity.Main.Provider.PolymerSpeed.SemiInfinitePolymers
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftCovariance
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannReflectionCovariance
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShearCovariance
public import KPZErgodicity.Main.Provider.GreenReconstruction.ExistsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity.RealizationTransfer.Proofs

/-- The canonical Busemann process is supplied by `main:Bus`. -/
theorem canonical_exists_busemann_process_provider :
    type_of% (@KPZErgodicity.exists_busemann_process_provider) :=
  KPZErgodicity.exists_busemann_process_provider

/-- The canonical zero-one law is supplied by `thm:tot-erg`. -/
theorem canonical_busemann_totally_ergodic_provider :
    type_of% (@KPZErgodicity.busemann_totally_ergodic_provider) :=
  KPZErgodicity.busemann_totally_ergodic_provider

/-- The canonical semi-infinite polymer laws are supplied by `lm:sem-pol`. -/
theorem canonical_semi_infinite_polymers_provider :
    type_of% (@KPZErgodicity.semi_infinite_polymers_provider) :=
  KPZErgodicity.semi_infinite_polymers_provider

/-- Canonical shift covariance is supplied by `thm:bcov.i`. -/
theorem canonical_busemann_shift_covariance_provider :
    type_of% (@KPZErgodicity.busemann_shift_covariance_provider) :=
  KPZErgodicity.busemann_shift_covariance_provider

/-- Canonical reflection covariance is supplied by `thm:bcov.ii`. -/
theorem canonical_busemann_reflection_covariance_provider :
    type_of% (@KPZErgodicity.busemann_reflection_covariance_provider) :=
  KPZErgodicity.busemann_reflection_covariance_provider

/-- Canonical shear covariance is supplied by `thm:bcov.iii`. -/
theorem canonical_busemann_shear_covariance_provider :
    type_of% (@KPZErgodicity.busemann_shear_covariance_provider) :=
  KPZErgodicity.busemann_shear_covariance_provider

/-- Canonical original-noise reconstruction is supplied by `cor:what->w`. -/
theorem canonical_exists_original_noise_busemann_provider :
    type_of% (@KPZErgodicity.exists_original_noise_busemann_provider) :=
  KPZErgodicity.exists_original_noise_busemann_provider

end KPZErgodicity.RealizationTransfer.Proofs
end
