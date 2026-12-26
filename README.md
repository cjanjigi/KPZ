# KPZ formalization in Lean

This repository collects Lean 4 formalizations of results on the Kardar–Parisi–Zhang equation, directed polymers, and the directed landscape. The libraries include Brownian path and bridge laws in [PathLaws](PathLaws/) and Gaussian and white-noise foundations in [GaussianAnalysis](GaussianAnalysis/) and [HermiteSobolev](HermiteSobolev/).

The catalogue gives the scope of each formalization. Some Lean theorems have explicit mathematical premises that are separate results in the paper. The guides identify those premises and the paper results still outside the formalization.

## Paper catalogue

| Paper | Main results in the Lean snapshot |
| --- | --- |
| [The directed landscape](docs/directed-landscape.md)<br>Duncan Dauvergne, Janosch Ortmann, and Bálint Virág | Airy sheet existence and uniqueness, Airy sheet composition, and existence and uniqueness of the directed-landscape law. The guide records the scope of the Brownian convergence and geodesic results. |
| [The Green’s function of the parabolic Anderson model and the continuum directed polymer](docs/guides/greens-cdrp.md)<br>Tom Alberts, Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen | Regular normalized Green field, initial-measure evolution, continuous polymer laws, and strict total positivity. |
| [Ergodicity and synchronization of the Kardar–Parisi–Zhang equation](docs/guides/kpz-ergodicity.md)<br>Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen | Original-noise Busemann construction, backward polymer laws, classifications of stationary solutions, and simultaneous attraction in the stated classes. The guide follows the 12 May 2026 resubmission and gives the precise hypotheses and restrictions. |
| [Jointly invariant measures for the Kardar–Parisi–Zhang equation](docs/guides/kpz-horizon.md)<br>Sean Groathouse, Firas Rassoul-Agha, Timo Seppäläinen, and Evan Sorensen | Finite-projection SHE invariance and classification, two-drift difference laws, the high-temperature limit, the dense jump set, and the Busemann–horizon law. |
| [Integration by parts and invariant measure for KPZ](docs/guides/brownian-invariance.md)<br>Yu Gu and Jeremy Quastel | Brownian-with-drift invariance in pinned height form, including future-noise and restart companion results. |
| [Sufficient statistics and extreme points](docs/guides/dynkin.md)<br>E. B. Dynkin | H-sufficient decomposition, extremal Gibbs states, and stationary Markov decomposition in discrete and regular real-time settings. |
| [Directed polymers and the quantum Toda lattice](docs/guides/oconnell-toda.md)<br>Neil O’Connell | Zero-drift Toda Markov law and generator in every finite rank, the first-coordinate polymer identity, and the Whittaker entrance density. |
| [Brownian Gibbs property for Airy line ensembles](docs/guides/corwin-hammond-airy.md)<br>Ivan Corwin and Alan Hammond | Nonintersecting Brownian bridge laws and coalescence, the strict Brownian melon limit in directed-landscape coordinates, and limiting Gibbs resampling for consecutive blocks. |
| [KPZ line ensemble](docs/guides/corwin-hammond-kpz.md)<br>Ivan Corwin and Alan Hammond | Finite-rank exponential Gibbs resampling for arbitrary finite sets of rows. The infinite KPZ ensemble remains open. |
| [Viscous shock fluctuations in KPZ](docs/guides/kpz-shocks.md)<br>Alexander Dunlap and Evan Sorensen | Tightness of recentered V-shaped time marginals, V-shaped pullback limits along subsequences, and stationarity in the tilted shock frame under the stated law and independence assumptions. |

[Coverage and verification](docs/status.md) · [Notation](docs/notation.md) · [Interactive paper maps](docs/graphs/README.md) · [Lean imports](https://cjanjigi.github.io/KPZ/docs/import-map.html) · [Paper dependencies](docs/dependencies.md) · [Continuation guide](docs/continuation.md)

## Build and inspect

Install [Elan](https://github.com/leanprover/elan). From the repository root, use the pinned Lean version and dependency revisions in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
```

Import the module containing the declaration you need. For example, the directed-landscape reading module can be built and inspected with `lake build +PathLaws.DirectedLandscape.Reading.Theorems` and the following Lean commands.

```lean
import PathLaws.DirectedLandscape.Reading.Theorems

#print axioms PathLaws.DirectedLandscape.Reading.exists_unique_directed_landscape
```

## Snapshot provenance

The current Lean sources are from development snapshot `8436b871f`. The first public snapshot is available at [`83ea996`](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f).

The [third-party notices](docs/third-party.md) identify upstream code adaptations and their licenses.
