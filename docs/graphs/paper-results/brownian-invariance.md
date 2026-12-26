# Dependence map for Integration by parts and invariant measure for KPZ

[Formalization guide](../../guides/brownian-invariance.md) · [Coverage table](../../coverage/brownian-invariance.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Invariance and integration by parts"]
    S1["Forcing integration by parts"]
    S2["First-meeting estimates"]
    S3["Further results"]
    S1 --> S0
    S2 --> S1
```

## Invariance and integration by parts

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-2.1"></a>Theorem 2.1 · White-noise invariance and pinned Brownian heights | **Restricted**<br>For independent two-sided standard Brownian initial height and white-noise forcing on a complete probability space with the corresponding normalized Green field, the slope pairings of a measurable positive output agreeing almost surely with the SHE superposition at fixed $s<t$ are jointly centered Gaussian. Their covariance is the spatial $L^2$ inner product of the test functions. Lean also constructs a measurable positive output and proves its pinned-height law.  ·<br>[Gaussian test pairings](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K16aSlope/SlopePairingFinFamilyGaussian.lean#L13)<br>[Pinned-height law](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K16bPinnedHeight/ExistsBrownianPinnedHeightProfileLaw.lean#L13) | [Proposition 2.2](#result-proposition-2.2), [Proposition 2.3](#result-proposition-2.3) |
| <a name="result-proposition-2.2"></a>Proposition 2.2 · Integration by parts for KPZ | **Supporting Lean**<br>The proof uses the matched-mollifier approximate Stein identity and takes the limit on the pinned-height pairing. The full standalone white-noise identity for the paper's smooth initial-data class has not been separately matched.<br>[Approximate Stein identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K7BApproximateStein) | [Proposition 3.1](#result-proposition-3.1), [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-2.3"></a>Proposition 2.3 · Initial-noise integration by parts | **Supporting Lean**<br>Gaussian integration by parts in the initial noise is represented by the initial-slope identity and normalization cancellation for the mollified model.<br>[Initial-slope identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K6InitialSlope) | — |
| <a name="result-remark-2.4"></a>Remark 2.4 | **Not assessed**<br>The identity for an equilibrium solution perturbed by a smooth deterministic profile has not been assessed as a standalone target. | — |
| <a name="result-remark-2.5"></a>Remark 2.5 | **Not assessed**<br>The two-replica explanation motivates the covariance computation. The formal proof uses the exact Gaussian integration-by-parts operations recorded in the guide. | — |

## Forcing integration by parts

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 · Integration by parts for mollified forcing | **Supporting Lean**<br>Forcing integration by parts is available with the path sections and measurable weight hypotheses of the mollified model.<br>[Forcing identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K5Forcing) | — |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Normalized first-meeting error | **Supporting Lean**<br>The normalized two-path first-meeting error bound is available with the formal envelope and cutoff conditions. The exact correspondence of constants and mollifier conventions remains to be checked against the public proposition.<br>[Normalized error bound](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K13NormalizedError/NormalizedErrorBound.lean) | [Lemma 4.1](#result-lemma-4.1), [Lemma 4.2](#result-lemma-4.2), [Lemma 4.3](#result-lemma-4.3), [Lemma 4.4](#result-lemma-4.4) |

## First-meeting estimates

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 · Inverse moments | **Supporting Lean**<br>Inverse-moment and bridge-disintegration estimates supply control of the two random normalization factors used in the normalized error proof.<br>[Inverse moments](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K12CSuperpositionInverse) | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 · Four-path second moment | **Supporting Lean**<br>The four-path representation of the squared error numerator is available under the formal path-weight integrability hypotheses.<br>[Second moment](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K9BSecondMoment) | — |
| <a name="result-lemma-4.3"></a>Lemma 4.3 · Gibbs path identity | **Supporting Lean**<br>The stopped-product identity and occupation bounds implement the Gibbs path step of the repaired argument. The full scope of the source lemma remains to be compared with these interfaces.<br>[Gibbs path identity](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K10Gibbs) | — |
| <a name="result-lemma-4.4"></a>Lemma 4.4 · Heat-potential and drift estimates | **Supporting Lean**<br>The finite-horizon heat-potential gradient control and uniform drift bound are available. Their cutoff and growth assumptions are stated in the Lean declarations.<br>[Drift estimates](https://github.com/cjanjigi/KPZ/tree/83ea99685e3882836ca01efc9af37edb7784da4f/KPZInvariance/Frozen/BI/K11BDriftUniform) | — |

## Further results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-drifted-profile-and-future-noise"></a>Drifted profile and future noise | **Supporting Lean**<br>For fixed $s<t$ and drift $\lambda$ under the same noise and Green-field hypotheses, a measurable continuous version of the normalized SHE superposition has the law of $\exp(B(x)+\lambda x)$. The slice construction supplies measurable input and output versions and the product law of output and future noise.  ·<br>[Normalized profile law](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K18MainTheorem/BrownianNormalizedSuperpositionIdentDistrib.lean#L17)<br>[Joint-law construction](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K18MainTheorem/ExistsBrownianInvariantJointVersions.lean#L21) | — |
