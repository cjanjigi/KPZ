# Dependence map for Directed polymers and the quantum Toda lattice

[Paper summary](../../guides/oconnell-toda.md) · [Coverage table](../../coverage/oconnell-toda.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda)**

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
| <a name="result-2"></a>§2 · Whittaker functions, the Toda ground state, and Plancherel theory | **Supporting Lean**<br>The zero-drift Whittaker integral defines a smooth positive ground state with eigenvalue zero. On the imaginary spectrum the Whittaker transform is an isometry onto the permutation-invariant subspace of Sklyanin $L^2$.<br>[Whittaker integral](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaWhittaker.lean#L66)<br>[Ground state](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaGroundState.lean#L497)<br>[Whittaker Plancherel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Whittaker/ForwardRange.lean#L278) | — |

## Diffusion and path transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3-path-transform"></a>§3, path transform · The O’Connell path transform | **Formalized**<br>For continuous input paths on $[0,\infty)$, Lean proves existence, uniqueness and measurability of the transform and independence of the reduced word.<br>[Existence and uniqueness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/ExistsUniqueOcyTransform.lean#L16)<br>[Measurability](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/MeasurableOcyTransform.lean#L14)<br>[Reduced words](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/EnsembleWords.lean#L492) | — |
| <a name="result-theorem-3.1-1"></a>Theorem 3.1(1) · Markov diffusion and Toda generator | **Restricted**<br>Given a transform satisfying the path specification and independent standard Brownian rows, Lean proves the conservative semigroup in each positive dimension. For every fixed positive observation time and nonnegative increment, the transition kernel gives the conditional law almost surely given the whole transformed past. The generator is the right derivative at zero on smooth compactly supported tests. The general-drift statement remains outside the current coverage.<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean#L19)<br>[Conditional law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/HasTransitionKernels.lean#L20)<br>[Generator statement](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/HasTodaGenerator.lean#L16) | [§2](#result-2), [§3, path transform](#result-3-path-transform), [§8](#result-8) |
| <a name="result-theorem-3.1-2"></a>Theorem 3.1(2) · Conditional law of the hidden triangular array | **Supporting Lean**<br>For a finite starting state, the initial triangle is sampled from its normalized zero-drift Whittaker law independently of the Brownian drivers. Lean identifies the law of the terminal hidden triangle given the full finite-start observed path. The conditional law for the entrance process remains outside the current coverage, including at zero drift.<br>[Finite-start hidden history](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaFiniteStartObservedHistory.lean#L249)<br>[Finite-start conditional triangle law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntrance.lean#L192) | — |
| <a name="result-theorem-3.1-3"></a>Theorem 3.1(3) · Conditional Brownian endpoint law and Whittaker ratio | **Supporting Lean**<br>For a fixed final row, the normalized zero-drift triangle law gives the Whittaker ratio at imaginary spectral parameters as the characteristic function of its row-sum differences. Lean also computes the Whittaker transform of the finite-start endpoint density after dividing out the ground-state factor. The Brownian endpoint law given the whole entrance history and the formula for general complex parameters remain outside the current coverage.<br>[Triangle characteristic function](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntrance.lean#L317)<br>[Finite-start endpoint transform](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/FiniteStartSpectralDomain.lean#L473) | — |
| <a name="result-theorem-3.1-4"></a>Theorem 3.1(4) · Spectral formula for the entrance density | **Restricted**<br>At every positive time and in every positive dimension, the transformed standard Brownian rows have the zero-drift density $\psi_0\vartheta_t$ with respect to Lebesgue measure. The proof uses negated input rows, with equality of the one-time laws by sign symmetry. The general-drift formula remains open.<br>[Spectral entrance law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean#L148)<br>[Brownian sign symmetry](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntranceAux.lean#L542) | — |

## Partition function

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4-first-coordinate-identity"></a>§4, first-coordinate identity · Polymer partition function as the first transformed coordinate | **Formalized**<br>For deterministic continuous polymer rows that vanish at time zero, the partition function is positive and its logarithm equals the first coordinate of the transform on the reversed rows at each positive time.<br>[First-coordinate identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L18) | — |
| <a name="result-corollary-4.1"></a>Corollary 4.1 · Log partition function and the Toda diffusion | **Formalized**<br>At unit temperature and zero drift, the log partition function is the first coordinate of the Toda diffusion. The pathwise identity, the Markov law and generator, and the entrance density are proved in three declarations.<br>[First-coordinate identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L18)<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean#L19)<br>[Spectral density and reflected-coordinate identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean#L148) | [Theorem 3.1(1)](#result-theorem-3.1-1), [Theorem 3.1(4)](#result-theorem-3.1-4), [§4, first-coordinate identity](#result-4-first-coordinate-identity) |
| <a name="result-corollary-4.2"></a>Corollary 4.2 · Multiple-contour formula for the Laplace transform | **Not in this snapshot**<br>The  describe the available Borodin–Corwin–Ferrari result for the same zero-drift Laplace transform. | [Corollary 4.1](#result-corollary-4.1) |

## Matsumoto–Yor theorem

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-5.1"></a>Theorem 5.1 · Two-dimensional Matsumoto–Yor identity | **Not assessed**<br>Not assessed as a standalone source correspondence. The all-rank zero-drift Toda theorem includes dimension two. The stated one-dimensional formulas with drift and modified Bessel functions are outside this comparison. | — |

## Zero-temperature limit

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-6.1"></a>Theorem 6.1 · Brownian path transform and Dyson Brownian motion | **Restricted**<br>Part (1) gives the zero-pinned Brownian melon chamber entrance law on the whole path and on compact windows with positive left endpoint. The conditional array and Brownian endpoint laws in parts (2) and (3) remain open.<br>[Brownian melon chamber entrance law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonEntranceLaw.lean#L466)<br>[Global entrance path law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonEntranceLaw.lean#L493) | — |

## Intertwining

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7"></a>§7 · Intertwining of the Toda semigroup and generator | **Supporting Lean**<br>On smooth compactly supported tests, the scalar-parameter Toda link intertwines adjacent-rank Toda operators for each real link parameter. The joint-row operator identity for the shared-noise lift is at zero drift.<br>[Toda link](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaIntertwining.lean#L357)<br>[Joint row lift](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaJointIntertwining.lean#L168) | — |

## Entrance law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8"></a>§8 · Finite-start Markov process and entrance law | **Supporting Lean**<br>At zero drift, the finite-start Whittaker diffusion has the stated observed path law and conditional law of the terminal triangle. Its laws converge weakly on compact windows with positive left endpoint to the entrance process with the same Whittaker–Doob transitions.<br>[Finite-start Markov law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaDoobCompactMarkov.lean#L99)<br>[Weak entrance limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaEntranceCompactWeakLimit.lean#L225)<br>[Entrance Markov law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaEntranceCompactMarkov.lean#L17)<br>[Observed path law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaFiniteStartObservedHistory.lean#L382)<br>[Terminal triangle law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntrance.lean#L192) | [§7](#result-7) |
