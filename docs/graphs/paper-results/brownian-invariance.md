# Dependence map for Integration by parts and invariant measure for KPZ

[Paper summary](../../guides/brownian-invariance.md) · [Coverage table](../../coverage/brownian-invariance.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance)**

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
| <a name="result-theorem-2.1"></a>Theorem 2.1 · Brownian spatial white-noise invariance for the KPZ flow | **Formalized**<br>On a complete probability space with independent two-sided standard Brownian initial height, white-noise forcing, and a compatible normalized Green field, the spatial slope pairings of any measurable positive continuous SHE output are jointly centered Gaussian at fixed $s<t$. Their covariance is the spatial $L^2$ inner product of the smooth compactly supported tests. A companion theorem constructs the output and gives its pinned-log and normalized-profile laws.<br>[Gaussian test pairings](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L51)<br>[Pinned height and profile](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L74) | [Proposition 2.2](#result-proposition-2.2), [Proposition 2.3](#result-proposition-2.3) |
| <a name="result-proposition-2.2"></a>Proposition 2.2 · Integration by parts for KPZ with white-noise forcing | **Supporting Lean**<br>The proof uses an approximate Stein identity with the same spatial mollifier for the initial noise and forcing, then proves the equilibrium Stein identity for bounded $C^1$ functions with bounded derivative. The paper states a separate white-noise identity for fixed smooth initial slopes whose primitives grow at most linearly.<br>[Approximate Stein identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K7BApproximateStein/ExistsApproximateSteinIdentity.lean#L13)<br>[Equilibrium Stein identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K16aSlope/SlopePairingSteinIdentity.lean#L13) | [Proposition 3.1](#result-proposition-3.1), [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-2.3"></a>Proposition 2.3 · Gaussian initial-slope integration-by-parts identity | **Restricted**<br>Lean proves the spatially integrated initial-slope identity averaged over both noises, with the same mollifier in the initial slope and forcing and with bounded $C^1$ functions with bounded derivative. The paper averages over initial noise at fixed forcing and allows a general smooth initial covariance of the stated form.<br>[Initial-slope identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K6InitialSlope/ExistsInitialSlopeIdentity.lean#L13) | — |
| <a name="result-remark-2.4"></a>Remark 2.4 · Integration-by-parts identity for a perturbed equilibrium profile | **Not assessed**<br>The paper treats an equilibrium initial slope plus a smooth deterministic perturbation. | — |
| <a name="result-remark-2.5"></a>Remark 2.5 · Two-replica explanation of the covariance computation | **Not assessed**<br>The two-replica calculation motivates the covariance identity. | — |

## Forcing integration by parts

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 · Forcing integration-by-parts identity for the mollified KPZ flow | **Restricted**<br>Lean proves the forcing identity integrated against the spatial test function, in the matched mollifier model with Brownian data and bounded $C^1$ functions with bounded derivative. The declaration constructs the required insertion versions and proves their integrability. The paper states the forcing identity pointwise in the spatial location. The proof first establishes the fixed-location identity within the same matched-mollifier model.<br>[Fixed-location calculation](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/IBP/Forcing.lean#L283)<br>[Forcing identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K5Forcing/ForcingIbp.lean#L13) | — |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Normalized two-path first-meeting error bound | **Restricted**<br>For Brownian initial data and the stated mollifier, Lean bounds the expected absolute quenched error by $C e^{C(\lvert x_1\rvert+\lvert x_2\rvert)}\sqrt{\varepsilon}$ for $0<\varepsilon\le 1$. The paper treats deterministic initial profiles with a linear growth bound and gives a rate with the additional factor $\lvert\log\varepsilon\rvert^{1/4}$.<br>[Normalized error bound](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K13NormalizedError/NormalizedErrorBound.lean#L15) | [Lemma 4.1](#result-lemma-4.1), [Lemma 4.2](#result-lemma-4.2), [Lemma 4.3](#result-lemma-4.3), [Lemma 4.4](#result-lemma-4.4) |

## First-meeting estimates

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 · Normalized error bound in terms of the second moment of its numerator | **Restricted**<br>For the matched mollifier model with Brownian data, Lean proves a Cauchy–Schwarz bound by the square root of the numerator's second moment times the square root of the inverse-product moment. Uniform inverse-moment bounds control the latter. The paper treats deterministic initial profiles.<br>[Cauchy–Schwarz estimate](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K8FirstMeeting/FirstMeetingCauchySchwarz.lean#L13)<br>[Uniform inverse moments](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K12CSuperpositionInverse/MollifiedPartitionUniformInverseMoments.lean#L15) | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 · Four-path representation of the squared error numerator | **Supporting Lean**<br>Lean proves the second-moment identity and integrability for the four-path weight obtained by averaging over the Brownian initial noise. The paper's weight uses the sum of the four deterministic initial heights.<br>[Second moment](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K9BSecondMoment/FourPathSecondMoment.lean#L13)<br>[Terminal weight](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K9aTerminalReward/FourPathTerminalLog.lean) | — |
| <a name="result-lemma-4.3"></a>Lemma 4.3 · Stopped-product identity under the four-path Gibbs law | **Supporting Lean**<br>Under the four-path Gibbs tilt for the averaged Brownian initial reward, Lean writes the normalized stopped product as the expectation of the product of drift-plus-martingale terms. The source Gibbs law uses a deterministic initial profile. A general Feynman–Kac result proves the stopped-product identity for smooth terminal weights with the stated derivative bounds.<br>[General stopped-product identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/BI/P19StoppedProduct/FeynmanKacStoppedProduct.lean#L13)<br>[Stopped-product identity](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K10Gibbs/FourPathGibbsStoppedProduct.lean#L13) | — |
| <a name="result-lemma-4.4"></a>Lemma 4.4 · Bounds on the four-path partition function and drift | **Supporting Lean**<br>For the averaged Brownian initial reward, the four-path partition function and its log-gradient are bounded by $C\exp(2\sum_i\lvert x_i\rvert)$ on a fixed time horizon, uniformly in the mollification scale $0<\varepsilon\le 1$. The paper states the bounds for deterministic profiles of at most linear growth, with a logarithmic support-size factor in the drift bound.<br>[Uniform bounds](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/Frozen/BI/K11BDriftUniform/FourPathUniformDriftBound.lean#L13) | — |

## Further results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-drifted-profile-and-future-noise"></a>Drifted profile and future noise · Drifted Brownian profile invariance and independence of future noise | **Formalized**<br>For fixed $s<t$ and drift $\lambda$ under the same noise and Green-field hypotheses, any measurable continuous version of the normalized SHE superposition has the law of $\exp(B(x)+\lambda x)$. Lean constructs measurable slice versions with equal laws and proves the product law of the output and the entire future noise vector both on the slice and on continuous paths.<br>[Normalized profile law](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L119)<br>[Joint-law construction](https://github.com/cjanjigi/KPZ/blob/main/KPZInvariance/BrownianInvariance/Reading/Theorems.lean#L221) | — |
