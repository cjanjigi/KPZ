# Dependence map for Directed polymers and the quantum Toda lattice

[Formalization guide](../../guides/oconnell-toda.md) · [Coverage table](../../coverage/oconnell-toda.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Whittaker functions"]
    S1["Diffusion and path transform"]
    S2["Partition function"]
    S3["Matsumoto–Yor theorem"]
    S4["Zero-temperature limit"]
    S5["Intertwining"]
    S6["Entrance law"]
    S0 --> S1
    S6 --> S1
    S5 --> S6
    S1 --> S2
```

## Whittaker functions

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2"></a>§2 · Whittaker integral, Toda ground state, and Plancherel | **Supporting Lean**<br>Smooth positive zero-drift Whittaker function and ground-state equation. The Whittaker transform is an isometry onto the permutation-invariant spectral subspace.<br>[Whittaker integral](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaWhittaker.lean)<br>[Ground state](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaGroundState.lean)<br>[Whittaker Plancherel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Whittaker/ForwardRange.lean) | — |

## Diffusion and path transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3-path-transform"></a>§3, path transform · O’Connell path transform on continuous paths | **Supporting Lean**<br>Existence, uniqueness and measurability of the stated transform.<br>[Existence and uniqueness](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/ExistsUniqueOcyTransform.lean)<br>[Measurability](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/MeasurableOcyTransform.lean) | — |
| <a name="result-theorem-3.1-1"></a>Theorem 3.1(1) · Markov property and Toda generator | **Restricted**<br>The all-finite-rank, zero-drift theorem gives the conservative semigroup, transition law given the whole past, and generator on smooth compactly supported tests. The arbitrary-drift form remains open.<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) | [§2](#result-2), [§3, path transform](#result-3-path-transform), [§8](#result-8) |
| <a name="result-theorem-3.1-2"></a>Theorem 3.1(2) · Hidden triangle conditioned on the transformed history | **Supporting Lean**<br>The finite-start triangle law is available. The conditional triangle law for the entrance process remains open.<br>[Finite-start hidden history](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaFiniteStartObservedHistory.lean)<br>[Finite-start triangle law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntrance.lean) | — |
| <a name="result-theorem-3.1-3"></a>Theorem 3.1(3) · Conditional law of the Brownian endpoint and Whittaker transform ratio | **Supporting Lean**<br>The normalized zero-drift triangle law gives the Whittaker ratio on purely imaginary arguments. The conditional Brownian endpoint law given the entrance history remains open.<br>[entranceLaw_whittaker_characteristic](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntrance.lean) | — |
| <a name="result-theorem-3.1-4"></a>Theorem 3.1(4) · Spectral formula for the one-time entrance density | **Restricted**<br>For every finite rank and positive time, the zero-drift marginal has density $\psi_0\vartheta_t$. The theorem uses sign-reversed Brownian input with the same law by Brownian symmetry.<br>[ocy_zero_drift_spectral_law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean) | — |

## Partition function

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4-first-coordinate-identity"></a>§4, first-coordinate identity · Unit-temperature polymer partition function | **Supporting Lean**<br>With reversed rows, the first transformed coordinate equals the log of the positive partition function at each positive time.<br>[First-coordinate identity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean) | — |
| <a name="result-corollary-4.1"></a>Corollary 4.1 · Partition function as a coordinate of the Toda diffusion | **Supporting Lean**<br>Separate declarations give the first-coordinate identity, the zero-drift Markov law and Toda generator, and the explicit entrance density.<br>[First-coordinate identity](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean)<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean)<br>[Spectral density](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean) | [Theorem 3.1(1)](#result-theorem-3.1-1), [Theorem 3.1(4)](#result-theorem-3.1-4), [§4, first-coordinate identity](#result-4-first-coordinate-identity) |
| <a name="result-corollary-4.2"></a>Corollary 4.2 · Laplace transform as a multiple integral along shifted vertical contours | **Not in this snapshot** | [Corollary 4.1](#result-corollary-4.1) |

## Matsumoto–Yor theorem

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-5.1"></a>Theorem 5.1 · Two-dimensional Matsumoto–Yor specialization | **Not assessed**<br>Not assessed as a standalone source correspondence. | — |

## Zero-temperature limit

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-6.1"></a>Theorem 6.1 · Brownian path transform and Dyson Brownian motion | **Not assessed**<br>Not assessed here. See the  for Brownian melon and chamber laws. | — |

## Intertwining

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7"></a>§7 · Generator intertwining | **Supporting Lean**<br>Operator identities for the Toda link and the shared-noise zero-drift row lift.<br>[Toda link](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaIntertwining.lean)<br>[Joint row lift](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaJointIntertwining.lean) | — |

## Entrance law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8"></a>§8 · Finite-start Markov law and entrance limit | **Supporting Lean**<br>The entrance Markov law on positive compact windows feeds the zero-drift theorem.<br>[Entrance law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaEntranceCompactMarkov.lean) | [§7](#result-7) |
