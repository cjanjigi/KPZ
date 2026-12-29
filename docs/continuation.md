# Continuing the formalization

Start with the [paper catalogue](../README.md#paper-catalogue) and the guide for the result you want. The [interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/) shows selected dependencies in the written proofs, and the [import map](https://cjanjigi.github.io/KPZ/docs/import-map.html) shows which modules to inspect and rebuild.

## Open work by paper

| Target | Where to pick up |
| --- | --- |
| The directed landscape | Start with the [current guide](directed-landscape.md#where-to-resume). For Theorem 11.1, assemble fixed-slab identification, subsequential convergence, and the compact error estimate for one coupling of the entire space-time field. |
| Green’s function and continuum directed polymers | Use the [source coverage](coverage/greens-cdrp.md) and [guide](guides/greens-cdrp.md#remaining-scope) to compare the remaining paper statements. For whole-field uniqueness, begin with fixed-data mild uniqueness and the joint continuity statement. The shock development proves Feller continuity for one uncentered height coordinate at unit inverse temperature. At arbitrary inverse temperature, joint height continuity gives the bounded-convergence argument. |
| KPZ ergodicity and synchronization | The [numbered coverage](coverage/kpz-ergodicity.md) and [guide](guides/kpz-ergodicity.md) give separate entry points for Busemann existence, the line-source limits, backward polymers, stationary-law classification, and synchronization. Check the exact restrictions and source correspondence before using a result elsewhere. |
| KPZ horizon | The [guide](guides/kpz-horizon.md) links to the SHE-invariant laws, Busemann–horizon law, and dense jumps. The KPZ fixed-point convergence and zero-temperature identification are separate targets. |
| Brownian invariance | The pinned Brownian law and restart are proved. The [guide](guides/brownian-invariance.md) identifies the remaining integration-by-parts and first-meeting estimates. |
| Dynkin decomposition | The stationary Markov decomposition and its extremality criterion are available in discrete time and for jointly measurable real-time semigroups. The [guide](guides/dynkin.md#remaining-scope) identifies the paper's additional generality if needed. |
| O’Connell’s quantum Toda lattice | Start from the [zero-drift Markov theorem, first-coordinate identity, and entrance density](guides/oconnell-toda.md). The general-drift extension is a separate target. |
| Corwin–Hammond Airy and KPZ line ensembles | The [Airy guide](guides/corwin-hammond-airy.md) gives the strict Brownian melon limit and its Gibbs law. The [KPZ guide](guides/corwin-hammond-kpz.md) gives finite-ensemble resampling and the remaining process limit. |
| Viscous shocks | Begin with the [coverage and input inventory](coverage/kpz-shocks.md) and the [guide](guides/kpz-shocks.md). The Green and horizon libraries provide the projected evolution and the stationary two-drift law. The guide identifies the estimates needed for the stationary, tilted and flat fluctuation limits. |

## Carry a proof into another checkout

1. Pin your checkout or dependency to the Git revision you use. Follow [the build instructions](../README.md#build-and-inspect) and import the specific file in the guide. Identify the exact paper version before comparing printed theorem numbers.
2. Inspect the Lean declaration and its mathematical assumptions. Run `#check @Namespace.theoremName` and `#print axioms Namespace.theoremName` in a small importer. If a proof depends on `sorryAx`, follow the dependency back to the unfinished statement. If it takes a missing result as a hypothesis, record that proof obligation explicitly.
3. For a frozen declaration, keep its existing type while working on the proof. Use a separate implementation module for the supporting results and make the proof of the frozen theorem call that implementation. A deliberate change to hypotheses or scope deserves a separate source comparison.
4. Rebuild the declaration and its importers. Save its source result number and version, exact Lean name, axiom output and any scope change in your own repository. The public coverage tables and proof notes provide entry points for this record.
