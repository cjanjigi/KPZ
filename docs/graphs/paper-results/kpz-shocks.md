# Dependence map for Viscous shock fluctuations in KPZ

[Formalization guide](../../guides/kpz-shocks.md) · [Coverage table](../../coverage/kpz-shocks.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Main results"]
    S1["Evolution and shock geometry"]
    S2["Flat height fluctuations"]
    S3["V-shaped solutions"]
    S4["Shock-location fluctuations"]
    S5["Appendix A"]
    S3 --> S0
    S2 --> S0
    S1 --> S0
    S4 --> S0
    S1 --> S3
    S0 --> S3
    S5 --> S4
```

## Main results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-1.1"></a>Theorem 1.1 · Exclusion of V-shaped invariant laws | Unfinished<br>[V-profile decomposition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/Mixing/DecompositionProperties.lean#L21)<br>[Joint stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/JointStationarity.lean#L49) | [Proposition 4.3](#result-proposition-4.3) |
| <a name="result-corollary-1.2"></a>Corollary 1.2 · Classification of extremal invariant laws | Unfinished | [Theorem 1.1](#result-theorem-1.1) |
| <a name="result-theorem-1.3"></a>Theorem 1.3 · Stationary height fluctuations | Unfinished<br>[Joint stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/JointStationarity.lean#L49) | — |
| <a name="result-theorem-1.4"></a>Theorem 1.4 · Flat height fluctuations | Unfinished<br>[Independent half-line solutions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineSHE/PhiHalfLineIndep.lean#L37) | [Lemma 3.2](#result-lemma-3.2), [Lemma 3.3](#result-lemma-3.3), [Corollary 3.5](#result-corollary-3.5) |
| <a name="result-theorem-1.6"></a>Theorem 1.6 · Tightness and occupation measures | Restricted<br>[V-shaped tightness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/VShapeLimits/VshapeTight.lean#L42)<br>[Independent uniform time](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/RandomTimeLawEqOccupationLaw.lean#L31)<br>[Occupation-limit invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/CoordinateCenterOccupationLimitInvariant.lean#L28) | [Corollary 1.2](#result-corollary-1.2), [Proposition 2.1](#result-proposition-2.1), [Proposition 2.11](#result-proposition-2.11), [Lemma 4.2](#result-lemma-4.2) |
| <a name="result-theorem-1.7"></a>Theorem 1.7 · Pullback subsequences | Restricted<br>[Pullback subsequences](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/VShapeLimits/VshapePullbackSubsequence.lean#L42) | [Proposition 2.11](#result-proposition-2.11), [Lemma 4.1](#result-lemma-4.1) |
| <a name="result-theorem-1.8"></a>Theorem 1.8 · Stationarity viewed from the shock | Restricted<br>[Normalized tilt](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/TiltedShockLaw/NuHatThetaProbability.lean#L15)<br>[Shock-frame stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/TiltedShockLaw/TiltedShockStationary.lean#L27) | [Lemma 2.13](#result-lemma-2.13), [Lemma 2.14](#result-lemma-2.14), [Lemma 2.15](#result-lemma-2.15), [Lemma 2.16](#result-lemma-2.16) |
| <a name="result-theorem-1.9"></a>Theorem 1.9 · Shock-location fluctuations | Unfinished<br>[Unique crossing](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ShockCenter/ShockZeroExistsUnique.lean#L16)<br>[Preservation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GeometryEvolution/XPreservedAe.lean#L30)<br>[Conditional zero limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/ZeroTendstoInDistribution.lean#L23) | [Theorem 1.3](#result-theorem-1.3), [Theorem 1.4](#result-theorem-1.4), [Lemma 5.1](#result-lemma-5.1), [Lemma 5.5](#result-lemma-5.5) |

## Evolution and shock geometry

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-2.1"></a>Proposition 2.1 | Supporting Lean<br>[Markov property](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/ProjectedEvolutionMarkov.lean#L34)<br>[Feller property](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/ProjectedKernelFeller.lean#L31) | — |
| <a name="result-proposition-2.2"></a>Proposition 2.2 | Supporting Lean<br>[Log-sum evolution](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GeometryEvolution/MixtureEvolvesAe.lean#L24) | — |
| <a name="result-proposition-2.3"></a>Proposition 2.3 | Supporting Lean<br>[Preservation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GeometryEvolution/XPreservedAe.lean#L30) | — |
| <a name="result-proposition-2.4"></a>Proposition 2.4 | Supporting Lean<br>[Shift](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenShiftIdentDistrib.lean#L22)<br>[Space reflection](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenSpaceReflectionIdentDistrib.lean#L22)<br>[Time reflection](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenTimeReflectionIdentDistrib.lean#L26)<br>[Weighted shear](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenShearIdentDistrib.lean#L25) | — |
| <a name="result-lemma-2.6"></a>Lemma 2.6 | Supporting Lean<br>[Forward restricted-integral shape](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ForwardShape/ForwardShape.lean#L32) | — |
| <a name="result-proposition-2.8"></a>Proposition 2.8 | Supporting Lean<br>[Scalar stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/QueueLaw/MuThetaInvariant.lean#L22) | — |
| <a name="result-proposition-2.10"></a>Proposition 2.10 | Supporting Lean<br>[Joint stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/JointStationarity.lean#L49) | — |
| <a name="result-proposition-2.11"></a>Proposition 2.11 | Supporting Lean<br>[Pair attraction](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/PairAttraction.lean#L48) | — |
| <a name="result-remark-2.12"></a>Remark 2.12 · Pullback attraction extends to a larger static class. | Supporting Lean<br>[Larger basin](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/LargerBasin/LargerBasinAttraction.lean#L20) | — |
| <a name="result-lemma-2.13"></a>Lemma 2.13 | Supporting Lean<br>[Queue covariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/QueueLaw/QueueDSpatialCenter.lean#L19) | — |
| <a name="result-lemma-2.14"></a>Lemma 2.14 | Supporting Lean<br>[Tilted-law averaging](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/TiltedShockLaw/NuHatThetaExpectedAverage.lean#L20) | — |
| <a name="result-lemma-2.15"></a>Lemma 2.15 | Supporting Lean<br>[Common-shift invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ShockCenter/ShockCenterAddConstant.lean#L18) | — |
| <a name="result-lemma-2.16"></a>Lemma 2.16 | Supporting Lean<br>[Shock-centered equality in law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ShockCenter/ShockCenterEvolutionIdentDistrib.lean#L28) | — |

## Flat height fluctuations

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 | Unfinished | — |
| <a name="result-lemma-3.2"></a>Lemma 3.2 | Unfinished<br>[Height shear](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/HeightShearIdentDistrib.lean#L33) | [Proposition 3.1](#result-proposition-3.1) |
| <a name="result-lemma-3.3"></a>Lemma 3.3 | Unfinished<br>[Forward restricted-integral shape](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ForwardShape/ForwardShape.lean#L32) | — |
| <a name="result-lemma-3.4"></a>Lemma 3.4 | Supporting Lean<br>[Polymer representation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineSHE/PhiHalfLineIsMildSolution.lean#L36) | — |
| <a name="result-corollary-3.5"></a>Corollary 3.5 | Supporting Lean<br>[Independent half-line solutions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineSHE/PhiHalfLineIndep.lean#L37) | [Lemma 3.4](#result-lemma-3.4) |
| <a name="result-lemma-3.6"></a>Lemma 3.6 | Supporting Lean<br>[Grid mild equation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineGrid/PhiPlusGridMild.lean#L49) | — |

## V-shaped solutions

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 | Supporting Lean<br>[V-profile decomposition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/Mixing/DecompositionProperties.lean#L21) | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 | Supporting Lean<br>[Half-line comparison](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/Mixing/MixingVClose.lean#L22) | — |
| <a name="result-proposition-4.3"></a>Proposition 4.3 | Unfinished<br>[Occupation-limit invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/CoordinateCenterOccupationLimitInvariant.lean#L28) | [Proposition 2.1](#result-proposition-2.1), [Proposition 2.11](#result-proposition-2.11), [Theorem 1.3](#result-theorem-1.3) |

## Shock-location fluctuations

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-5.1"></a>Lemma 5.1 | Supporting Lean<br>[Conditional zero limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/ZeroTendstoInDistribution.lean#L23) | — |
| <a name="result-lemma-5.2"></a>Lemma 5.2 | Unfinished | — |
| <a name="result-lemma-5.3"></a>Lemma 5.3 | Unfinished<br>[Unit-square chaining](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/UnitSquareChaining/UnitSquareChainingTail.lean#L27) | — |
| <a name="result-lemma-5.4"></a>Lemma 5.4 | Unfinished | [Lemma 5.2](#result-lemma-5.2), [Lemma 5.3](#result-lemma-5.3), [Lemma A.1](#result-lemma-a.1) |
| <a name="result-lemma-5.5"></a>Lemma 5.5 | Unfinished | [Lemma 5.4](#result-lemma-5.4) |

## Appendix A

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-a.1"></a>Lemma A.1 | Supporting Lean<br>[Rectangle chaining](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/RectangleChainingTail.lean#L26) | — |
| <a name="result-lemma-a.2"></a>Lemma A.2 | Supporting Lean<br>[Negative moment](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/BrownianIntervalIntegralNegMoment.lean#L20) | — |
