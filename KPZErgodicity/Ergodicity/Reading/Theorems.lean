module

public import KPZErgodicity.Ergodicity.Reading.Theorems.Fields
public import KPZErgodicity.Ergodicity.Reading.Theorems.Limits
public import KPZErgodicity.Ergodicity.Reading.Theorems.StationaryDensities
public import KPZErgodicity.Ergodicity.Reading.Theorems.StationaryHeights
public import KPZErgodicity.Ergodicity.Reading.Theorems.Synchronization

/-! # Ergodicity and synchronization of the KPZ equation

C. Janjigian, F. Rassoul-Agha and T. Seppäläinen,
*Ergodicity and synchronization of the Kardar-Parisi-Zhang equation* (May 2026).
The static limits of the introduction precede the results of §§2–3. The labels in the table follow
the May resubmission. Appendix A supplies the canonical Gaussian space. ℕ includes zero,
β = 1 in the physical solution, and a minus or plus sign denotes a one-sided slope limit.
KE references use the KPZ ergodicity errata. Families with a common modulus are treated in
the strengthening of cor:StHom. The dichotomy and the coupling consequences are included.

| Source | Lean |
| --- | --- |
| infBus | static_busemann_limits |
| infBusIC | static_busemann_limit_fixed_slope |
| thm:She1, canonical mild solution (KE4) | exists_green_mild_solution |
| thm:She1, normalized field on any admissible space | exists_green_field |
| thm:She1, general mild solution (KE4) | exists_green_mild_solution_of_realization |
| main:Bus | exists_signed_busemann_process |
| thm:bcov | busemann_covariance |
| L-char | busemann_strict_edges |
| L-char2 | exceptional_slopes_detection |
| th:La | exceptional_slopes_properties |
| th:La:e, companion from the proof | exceptional_slopes_ae_dichotomy |
| thm:Z-cont | green_shape_limit |
| cor:StHom | homogenization_locally_uniform |
| cor:StHom | homogenization_uniform_over_equicontinuous_families |
| thm:b-shape | busemann_shape |
| bus:exp' | busemann_anchored_spatial_growth |
| rem:corrector | busemann_corrector_limit |
| b cont | busemann_locally_holder |
| thm:buslim | point_busemann_limits |
| cor:Busp2p | point_busemann_limit_fixed_slope |
| l2p-buslim | line_busemann_limits |
| cor:Busp2l | line_busemann_limit_fixed_slope |
| thm:unique.i | brownian_scalar_stationary_totally_ergodic |
| thm:unique.ii | ergodic_scalar_classification |
| cor:erg.i | ergodic_scalar_eq_brownian_of_equal_slopes |
| cor:erg.ii | ergodic_scalar_eq_brownian_of_spatial_invariance |
| thm:inv-n.i | busemann_tuple_initial_stationary_totally_ergodic |
| thm:inv-n.i | busemann_tuple_stationary_totally_ergodic |
| thm:inv-n.ii | ergodic_tuple_classification |
| thm:inv-n | ergodic_tuple_brownian_coupling_unique |
| thm:uniqueKPZ.i | brownian_height_stationary_totally_ergodic |
| thm:uniqueKPZ.ii | ergodic_height_classification |
| cor:KPZPerg.i | ergodic_height_eq_brownian_of_equal_slopes |
| cor:KPZerg.ii | ergodic_height_eq_brownian_of_spatial_invariance |
| thm:KPZinv-n.i | busemann_height_tuple_stationary_totally_ergodic |
| thm:KPZinv-n.i | height_representatives_stationary_totally_ergodic |
| thm:KPZinv-n.ii | ergodic_height_tuple_classification |
| thm:KPZinv-n | ergodic_height_tuple_brownian_coupling_unique |
| cor:1f1s | exists_synchronizing_cocycle |
| cor:1f1s | exists_fixed_slope_attractor_of_cocycle |
| cor:1f1s | exists_canonical_fixed_slope_attractor |
| thm:1f1s | exists_simultaneous_attractor |
| thm:1f1s | exists_simultaneous_attractor_of_cocycle |
| thm:1f1s | exists_canonical_simultaneous_attractor |
-/

@[expose] public section

end
