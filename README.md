# KPZ formalization in Lean

[![Lean kernel](https://github.com/cjanjigi/KPZ/actions/workflows/lean.yml/badge.svg?branch=main&event=push)](https://github.com/cjanjigi/KPZ/actions/workflows/lean.yml)
[![con-leche](https://github.com/cjanjigi/KPZ/actions/workflows/con-leche.yml/badge.svg?branch=main&event=push)](https://github.com/cjanjigi/KPZ/actions/workflows/con-leche.yml)

This repository collects Lean 4 formalizations of results on the Kardar–Parisi–Zhang equation, directed polymers, and the directed landscape. The libraries include Brownian path and bridge laws in [PathLaws](PathLaws/) and Gaussian and white-noise foundations in [GaussianAnalysis](GaussianAnalysis/) and [HermiteSobolev](HermiteSobolev/).

Choose a paper below to read its main results in Lean, compare them with the paper in the formalization guide, or follow their dependencies in the interactive graph. The guides explain the scope of the formalized results and identify open work.

[Interactive dependency viewer](https://cjanjigi.github.io/KPZ/docs/) · [Static maps and coverage tables](docs/graphs/README.md) · [Lean module import map](https://cjanjigi.github.io/KPZ/docs/import-map.html) · [Common notation](docs/notation.md)

## Paper catalogue

| Paper | Main results in Lean | Limits and remaining work |
| --- | --- | --- |
| **The directed landscape**<br>Duncan Dauvergne, Janosch Ortmann, and Bálint Virág.<br>[Formalization guide](docs/directed-landscape.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape) | [Airy sheet existence and uniqueness](PathLaws/DirectedLandscape/Reading/Theorems.lean#L33), [Airy sheet composition](PathLaws/DirectedLandscape/Reading/Theorems.lean#L51), and [directed landscape existence and uniqueness](PathLaws/DirectedLandscape/Reading/Theorems.lean#L67). | Full Brownian space-time convergence (11.1) and geodesic results (§§12–13) remain outside the covered scope. |
| **The Green’s function of the parabolic Anderson model and the continuum directed polymer**<br>Tom Alberts, Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen.<br>[Formalization guide](docs/guides/greens-cdrp.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp) | [Regular normalized Green field](GreensCDRP/GreensFunction/Reading/Theorems.lean#L86), [initial-measure evolution](GreensCDRP/GreensFunction/Reading/Theorems.lean#L219), [continuous polymer laws](GreensCDRP/GreensFunction/Reading/Theorems.lean#L287), and [strict total positivity](GreensCDRP/GreensFunction/Reading/Theorems.lean#L444). [CDRP Chapman–Kolmogorov identity](GreensCDRP/Readable/ChapmanKolmogorov.lean#L22). | Whole-field uniqueness and the Feller property (Remarks 2.10–2.11) still need a correspondence check. |
| **Ergodicity and synchronization of the Kardar–Parisi–Zhang equation**<br>Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen.<br>[Formalization guide](docs/guides/kpz-ergodicity.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity) | [Busemann construction](KPZErgodicity/Ergodicity/Reading/Theorems/Fields.lean#L144), [backward polymer laws](KPZErgodicity/Frozen/Main/BackwardPolymer/BackwardPolymerExistsUnique.lean#L37), [stationary solutions](KPZErgodicity/Ergodicity/Reading/Theorems/StationaryHeights.lean#L53), and [simultaneous attraction](KPZErgodicity/Ergodicity/Reading/Theorems/Synchronization.lean#L114). [Lean theorem index](KPZErgodicity/Ergodicity/Reading/Theorems.lean). | Pullback events are for prescribed countable unbounded time sets. The stationary-law criterion leaves nonzero opposite slopes unidentified. |
| **Jointly invariant measures for the Kardar–Parisi–Zhang equation**<br>Sean Groathouse, Firas Rassoul-Agha, Timo Seppäläinen, and Evan Sorensen.<br>[Formalization guide](docs/guides/kpz-horizon.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon) | [Joint classification](KPZHorizon/Horizon/Reading/Theorems/Asymptotics.lean#L39), [two-drift difference law](KPZHorizon/Horizon/Reading/Theorems/Asymptotics.lean#L69), [dense jump set](KPZHorizon/Horizon/Reading/Theorems/Asymptotics.lean#L99), and [high-temperature limit](KPZHorizon/Horizon/Reading/Theorems/Asymptotics.lean#L128). [SHE invariance](KPZHorizon/Horizon/Reading/Theorems/Preservation.lean#L56) and the [Busemann–horizon law](KPZHorizon/Horizon/Reading/Theorems/Preservation.lean#L75). | The high-temperature limit is covered. The zero-temperature limit and KPZ fixed-point results are deferred. |
| **Integration by parts and invariant measure for KPZ**<br>Yu Gu and Jeremy Quastel.<br>[Formalization guide](docs/guides/brownian-invariance.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance) | [Pinned Brownian height law](KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L74), [invariance with drift](KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L119), [independence from future noise](KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L152), and [restart](KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L261). | The pinned-height theorem is covered. Several standalone integration-by-parts identities still need a source comparison. |
| **Sufficient statistics and extreme points**<br>E. B. Dynkin.<br>[Formalization guide](docs/guides/dynkin.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin) | [H-sufficient decomposition](ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L230), [extremal Gibbs states](ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L105), and stationary decompositions in [discrete time](ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L218) and [real time](ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L382). | The forward averaging-kernel theorem uses the corrected common-full-set hypothesis. Entrance and exit laws are outside the covered scope. |
| **Directed polymers and the quantum Toda lattice**<br>Neil O’Connell.<br>[Formalization guide](docs/guides/oconnell-toda.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda) | [Zero-drift Toda Markov law and generator](PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean#L19), [first-coordinate polymer identity](PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L18), and [Whittaker entrance density](PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean#L148). | The main Markov and density theorems cover zero drift. The entrance conditional laws and Corollary 4.2 contour formula remain open. |
| **Brownian Gibbs property for Airy line ensembles**<br>Ivan Corwin and Alan Hammond.<br>[Formalization guide](docs/guides/corwin-hammond-airy.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy) | [Coalescing bridge endpoints](PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean#L83), [strict Brownian melon limit](PathLaws/LastPassage/CHActualAiryPathLimit.lean#L343), and [limiting Gibbs resampling for consecutive blocks](PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean#L426). | The proved limit uses Brownian melon laws. The literal edge-scaled Dyson-bridge construction remains unassembled. |
| **KPZ line ensemble**<br>Ivan Corwin and Alan Hammond.<br>[Formalization guide](docs/guides/corwin-hammond-kpz.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz) | [Finite-rank exponential Gibbs resampling for arbitrary finite sets of rows](PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean#L397). | Spatial process convergence (3.7) and the infinite ensemble (2.15) remain open. |
| **Viscous shock fluctuations in KPZ**<br>Alexander Dunlap and Evan Sorensen.<br>[Formalization guide](docs/guides/kpz-shocks.md) · [Interactive graph](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks) | [V-shaped tightness](PathLaws/Frozen/KS/VShapeLimits/VshapeTight.lean#L42), [pullback subsequential limits](PathLaws/Frozen/KS/VShapeLimits/VshapePullbackSubsequence.lean#L42), and [stationarity in the tilted shock frame](PathLaws/Frozen/KS/TiltedShockLaw/TiltedShockStationary.lean#L27). | The occupation-mixture identification, invariant-law classification, and main fluctuation limits remain open. |

[Detailed coverage and verification](docs/status.md) · [Dependencies between papers](docs/dependencies.md) · [Continuing the formalization](docs/continuation.md) · [Local graph preview](docs/graphs/README.md)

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

The **Lean kernel** workflow runs `lake check` on Linux with `bubblewrap`. It builds and replays the Lake package's default targets and checks their axiom dependencies. The **con-leche** workflow uses the checker bundled with the pinned Lean toolchain to verify the exported proofs and transitive dependencies of the listed theorems. Its script checks that every requested theorem was exported and permits only `propext`, `Classical.choice` and `Quot.sound` in those exports. [Theorems checked by con-leche](scripts/con-leche-targets.json)

To run a con-leche group in your checkout, use `node scripts/check-con-leche.mjs green-function`. The other groups are `kpz-evolution` and `landscape-and-path-laws`. See the workflow logs for the verdict on a particular commit.

## Snapshot provenance

The current Lean sources are from development snapshot `8436b871f`.

The [third-party notices](docs/third-party.md) identify upstream code adaptations and their licenses.
