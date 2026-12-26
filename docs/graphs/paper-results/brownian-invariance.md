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
| <a name="result-theorem-2.1"></a>Theorem 2.1 · Brownian spatial white-noise invariance for the KPZ flow | **Restricted**<br>For independent two-sided standard Brownian initial height and white-noise forcing on a complete probability space with the corresponding normalized Green field, the slope pairings of any measurable positive continuous output agreeing almost surely with the SHE superposition at fixed $s<t$ are jointly centered Gaussian. Their covariance is the spatial $L^2$ inner product of the test functions. The zero-drift companion theorem constructs a measurable positive output and gives both its pinned-log and normalized-profile laws.  ·<br>[Gaussian test pairings](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L51)<br>[Pinned height and profile](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L74) | [Proposition 2.2](#result-proposition-2.2), [Proposition 2.3](#result-proposition-2.3) |
| <a name="result-proposition-2.2"></a>Proposition 2.2 · Approximate Stein identity for the mollified KPZ flow | **Supporting Lean**<br>The proof uses the matched-mollifier approximate Stein identity and takes the limit on the pinned-height pairing. The full standalone white-noise identity for the paper’s smooth initial-data class remains to be matched.<br>[Approximate Stein identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K7BApproximateStein/ExistsApproximateSteinIdentity.lean#L13) | [Proposition 3.1](#result-proposition-3.1), [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-2.3"></a>Proposition 2.3 · Gaussian initial-slope integration-by-parts identity | **Supporting Lean**<br>Gaussian integration by parts in the initial noise is represented by the initial-slope identity and normalization cancellation for the mollified model. The drift extension constructs normalized outputs and relates their laws by shear and reanchoring.  ·<br>[Initial-slope identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K6InitialSlope/ExistsInitialSlopeIdentity.lean#L13)<br>[Drift shear law](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L102) | — |
| <a name="result-remark-2.4"></a>Remark 2.4 · Integration-by-parts identity for a perturbed equilibrium profile | **Not assessed**<br>The identity for an equilibrium solution perturbed by a smooth deterministic profile has not been assessed as a standalone target. | — |
| <a name="result-remark-2.5"></a>Remark 2.5 · Two-replica explanation of the covariance computation | **Not assessed**<br>The two-replica explanation motivates the covariance computation. The formal proof uses the exact Gaussian integration-by-parts operations recorded in the guide. | — |

## Forcing integration by parts

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 · Forcing integration-by-parts identity for the mollified KPZ flow | **Supporting Lean**<br>Forcing integration by parts is available with the path sections and measurable weight hypotheses of the mollified model.<br>[Forcing identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K5Forcing/ForcingIbp.lean#L13) | — |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Normalized two-path first-meeting error bound | **Restricted**<br>For Brownian initial data and the stated mollifier, Lean bounds the expected absolute quenched first-meeting error by $C e^{C(\lvert x_1\rvert+\lvert x_2\rvert)}\sqrt{\varepsilon}$ for $0\lt\varepsilon\le 1$. The paper’s deterministic initial-profile statement has a different scope.<br>[Normalized error bound](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K13NormalizedError/NormalizedErrorBound.lean#L15) | [Lemma 4.1](#result-lemma-4.1), [Lemma 4.2](#result-lemma-4.2), [Lemma 4.3](#result-lemma-4.3), [Lemma 4.4](#result-lemma-4.4) |

## First-meeting estimates

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 · Inverse-moment bounds for superposition normalizations | **Supporting Lean**<br>Inverse-moment and bridge-disintegration estimates supply control of the two random normalization factors used in the normalized error proof.  ·<br>[Inverse moments](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K12CSuperpositionInverse/MollifiedPartitionUniformInverseMoments.lean#L15)<br>[Bridge disintegration](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K12CSuperpositionInverse/MollifiedPartitionBridgeDisintegration.lean#L15) | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 · Four-path representation of the squared error numerator | **Supporting Lean**<br>The four-path representation of the squared error numerator is available under the formal path-weight integrability hypotheses.<br>[Second moment](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K9BSecondMoment/FourPathSecondMoment.lean#L13) | — |
| <a name="result-lemma-4.3"></a>Lemma 4.3 · Gibbs path identity and occupation bounds | **Supporting Lean**<br>The stopped-product identity and occupation bounds implement the Gibbs path step of the repaired argument. The correspondence with the full source lemma remains to be checked.  ·<br>[Stopped-product identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K10Gibbs/FourPathGibbsStoppedProduct.lean#L13)<br>[Occupation moments](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K13NormalizedError/FourPathGibbsOccupationMoments.lean#L15) | — |
| <a name="result-lemma-4.4"></a>Lemma 4.4 · Heat-potential gradient and drift bounds | **Supporting Lean**<br>The finite-horizon heat-potential gradient control and uniform drift bound are available under the cutoff and growth assumptions in the Lean declarations.  ·<br>[Heat-potential gradient](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K11BDriftUniform/FourPathHeatPotentialGradientTimeBound.lean#L13)<br>[Uniform drift bound](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K11BDriftUniform/FourPathUniformDriftBound.lean#L13) | — |

## Further results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-drifted-profile-and-future-noise"></a>Drifted profile and future noise · Drifted Brownian profile invariance and independence of future noise | **Supporting Lean**<br>For fixed $s<t$ and drift $\lambda$ under the same noise and Green-field hypotheses, any measurable continuous version of the normalized SHE superposition has the law of $\exp(B(x)+\lambda x)$. Lean constructs measurable slice versions with equal laws and proves the product law of the output and future noise both on the slice and on continuous paths.  ·<br>[Normalized profile law](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L119)<br>[Joint-law construction](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L221) | — |
