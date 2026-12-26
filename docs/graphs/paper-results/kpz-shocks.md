# Dependence map for Viscous shock fluctuations in KPZ

[Formalization guide](../../guides/kpz-shocks.md) · [Coverage table](../../coverage/kpz-shocks.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks)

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
| <a name="result-theorem-1.1"></a>Theorem 1.1 · Exclusion of V-shaped invariant laws | **Unfinished**<br>Open. Lean proves the measurable V-profile decomposition, joint SHE invariance and pullback attraction used in the argument.  ·<br>[V-profile decomposition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/Mixing/DecompositionProperties.lean#L21)<br>[Joint stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/JointStationarity.lean#L49) | [Proposition 4.3](#result-proposition-4.3) |
| <a name="result-corollary-1.2"></a>Corollary 1.2 · Classification of extremal invariant laws | **Unfinished**<br>Open. This classification uses the V-shaped exclusion of Theorem 1.1. | [Theorem 1.1](#result-theorem-1.1) |
| <a name="result-theorem-1.3"></a>Theorem 1.3 · Stationary height fluctuations | **Unfinished**<br>Open. Proposition 2.10 proves stationarity of the pinned pair.<br>[Joint stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/JointStationarity.lean#L49) | — |
| <a name="result-theorem-1.4"></a>Theorem 1.4 · Flat height fluctuations | **Unfinished**<br>Open. The half-line SHE construction and independence are available. The flat KPZ limit and the localization step remain open here.<br>[Independent half-line solutions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineSHE/PhiHalfLineIndep.lean#L37) | [Lemma 3.2](#result-lemma-3.2), [Lemma 3.3](#result-lemma-3.3), [Corollary 3.5](#result-corollary-3.5) |
| <a name="result-theorem-1.6"></a>Theorem 1.6 · Tightness and occupation measures | **Restricted**<br>Part (i) is proved for each fixed V-shaped KPZ profile and physical evolution for the normalized Green field. For part (ii), Lean identifies the independent uniform-time law with the occupation law and proves invariance of its weak subsequential limits. The two-drift mixture identification remains open.  ·  ·<br>[V-shaped tightness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/VShapeLimits/VshapeTight.lean#L42)<br>[Independent uniform time](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/RandomTimeLawEqOccupationLaw.lean#L31)<br>[Occupation-limit invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/CoordinateCenterOccupationLimitInvariant.lean#L28) | [Corollary 1.2](#result-corollary-1.2), [Proposition 2.1](#result-proposition-2.1), [Proposition 2.11](#result-proposition-2.11), [Lemma 4.2](#result-lemma-4.2) |
| <a name="result-theorem-1.7"></a>Theorem 1.7 · Pullback subsequences | **Restricted**<br>Proved for each fixed positive slope and for a physical evolution of the normalized Green field. The shared limiting pair has law $\nu_\theta$ and is measurable from the past noise through zero. One full event works for all V-shaped profiles at that slope and all nondecreasing time sequences tending to infinity.<br>[Pullback subsequences](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/VShapeLimits/VshapePullbackSubsequence.lean#L42) | [Proposition 2.11](#result-proposition-2.11), [Lemma 4.1](#result-lemma-4.1) |
| <a name="result-theorem-1.8"></a>Theorem 1.8 · Stationarity viewed from the shock | **Restricted**<br>The density defines a probability law absolutely continuous with respect to $\nu_\theta$. Given $\theta>0$, an initial pair of law $\hat\nu_\theta$ independent of future white noise, and the physical evolutions of both heights and their V-profile, Lean proves the crossing and the pair and triple laws at all nonnegative times.  ·<br>[Normalized tilt](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/TiltedShockLaw/NuHatThetaProbability.lean#L15)<br>[Shock-frame stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/TiltedShockLaw/TiltedShockStationary.lean#L27) | [Lemma 2.13](#result-lemma-2.13), [Lemma 2.14](#result-lemma-2.14), [Lemma 2.15](#result-lemma-2.15), [Lemma 2.16](#result-lemma-2.16) |
| <a name="result-theorem-1.9"></a>Theorem 1.9 · Shock-location fluctuations | **Unfinished**<br>The fluctuation limits remain open. Lean proves uniqueness of the crossing for pairs in $\mathcal X(\theta)$, preservation of this class, and a conditional root limit given the intercept and deviation-envelope limits.  ·  ·<br>[Unique crossing](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ShockCenter/ShockZeroExistsUnique.lean#L16)<br>[Preservation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GeometryEvolution/XPreservedAe.lean#L30)<br>[Conditional zero limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/ZeroTendstoInDistribution.lean#L23) | [Theorem 1.3](#result-theorem-1.3), [Theorem 1.4](#result-theorem-1.4), [Lemma 5.1](#result-lemma-5.1), [Lemma 5.5](#result-lemma-5.5) |

## Evolution and shock geometry

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-2.1"></a>Proposition 2.1 | **Supporting Lean**<br>Proved for a continuous centering map $g$ valued in a subspace $D$ of coordinate shifts and satisfying $g(f+c)=g(f)+c$ for $c\in D$. The product realization takes the initial tuple independent of the regular Green sample.  ·<br>[Markov property](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/ProjectedEvolutionMarkov.lean#L34)<br>[Feller property](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/ProjectedKernelFeller.lean#L31) | — |
| <a name="result-proposition-2.2"></a>Proposition 2.2 | **Supporting Lean**<br>Proved on one full event for all KPZ input pairs and all ordered start and end times, with white noise and its normalized Green field.<br>[Log-sum evolution](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GeometryEvolution/MixtureEvolvesAe.lean#L24) | — |
| <a name="result-proposition-2.3"></a>Proposition 2.3 | **Supporting Lean**<br>Proved for each $\theta>0$, on one full event for all pairs in $\mathcal X(\theta)$ and all start times and strictly later times.<br>[Preservation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GeometryEvolution/XPreservedAe.lean#L30) | — |
| <a name="result-proposition-2.4"></a>Proposition 2.4 | **Supporting Lean**<br>Proved for the whole field on $s<t$ at unit inverse temperature. The time-reflection theorem identifies the time-reflected law with the space-reflected law, which equals the original field law.  ·  ·  ·<br>[Shift](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenShiftIdentDistrib.lean#L22)<br>[Space reflection](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenSpaceReflectionIdentDistrib.lean#L22)<br>[Time reflection](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenTimeReflectionIdentDistrib.lean#L26)<br>[Weighted shear](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/ContinuousGreenShearIdentDistrib.lean#L25) | — |
| <a name="result-lemma-2.6"></a>Lemma 2.6 | **Supporting Lean**<br>Proved with the source interval scaled by $t$ and both terminal time shift and terminal position in $[-C,C]$ for each $C\ge0$, on one full event for all slopes and extended-endpoint intervals.<br>[Forward restricted-integral shape](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ForwardShape/ForwardShape.lean#L32) | — |
| <a name="result-proposition-2.8"></a>Proposition 2.8 | **Supporting Lean**<br>Proved for every real drift under independence of the initial profile from future noise and almost-sure identification of the physical solution.<br>[Scalar stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/QueueLaw/MuThetaInvariant.lean#L22) | — |
| <a name="result-proposition-2.10"></a>Proposition 2.10 | **Supporting Lean**<br>Proved for a pair of law $\nu_\theta$, independent as a pair of the future-noise sigma algebra at the initial time, under the physical-evolution hypothesis.<br>[Joint stationarity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/JointStationarity.lean#L49) | — |
| <a name="result-proposition-2.11"></a>Proposition 2.11 | **Supporting Lean**<br>Proved under the physical-evolution hypothesis. The same past-measurable pair attracts all inputs in the stated slope class on one full event, and the forward recentered laws converge weakly.<br>[Pair attraction](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/PairAttraction/PairAttraction.lean#L48) | — |
| <a name="result-remark-2.12"></a>Remark 2.12 · Pullback attraction extends to a larger static class. | **Supporting Lean**<br>Proved under the same evolution hypotheses when the exponentiated height in each coordinate belongs to the static initial-data class at its signed slope $-\theta$ or $\theta$.<br>[Larger basin](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/LargerBasin/LargerBasinAttraction.lean#L20) | — |
| <a name="result-lemma-2.13"></a>Lemma 2.13 | **Supporting Lean**<br>Proved for every spatial center and pinned two-slope input.<br>[Queue covariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/QueueLaw/QueueDSpatialCenter.lean#L19) | — |
| <a name="result-lemma-2.14"></a>Lemma 2.14 | **Supporting Lean**<br>Proved for each bounded continuous test on pinned pairs. The average over gap levels in $[0,L]$ of the expected centered test converges as $L$ tends to infinity to its expectation under the tilted law.<br>[Tilted-law averaging](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/TiltedShockLaw/NuHatThetaExpectedAverage.lean#L20) | — |
| <a name="result-lemma-2.15"></a>Lemma 2.15 | **Supporting Lean**<br>Proved for each initial pair in $\mathcal X(\theta)$ and every common shift.<br>[Common-shift invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ShockCenter/ShockCenterAddConstant.lean#L18) | — |
| <a name="result-lemma-2.16"></a>Lemma 2.16 | **Supporting Lean**<br>Proved for an almost surely admissible, almost-everywhere measurable pair independent of future noise, with the two evolutions identified as physical solutions. The shock-centered readouts have the same law for every fixed positive time.<br>[Shock-centered equality in law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ShockCenter/ShockCenterEvolutionIdentDistrib.lean#L28) | — |

## Flat height fluctuations

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.1"></a>Proposition 3.1 | **Unfinished**<br>Open. | — |
| <a name="result-lemma-3.2"></a>Lemma 3.2 | **Unfinished**<br>Open. The Green-field shear and its height-law consequence are available.<br>[Height shear](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/GreenSymmetries/HeightShearIdentDistrib.lean#L33) | [Proposition 3.1](#result-proposition-3.1) |
| <a name="result-lemma-3.3"></a>Lemma 3.3 | **Unfinished**<br>The stated polymer localization remains open here. The restricted-integral shape theorem is available.<br>[Forward restricted-integral shape](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ForwardShape/ForwardShape.lean#L32) | — |
| <a name="result-lemma-3.4"></a>Lemma 3.4 | **Supporting Lean**<br>For white noise and its normalized Green field, each sign and real slope parameter have a continuous mild solution that represents the restricted polymer partition function.<br>[Polymer representation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineSHE/PhiHalfLineIsMildSolution.lean#L36) | — |
| <a name="result-corollary-3.5"></a>Corollary 3.5 | **Supporting Lean**<br>Proved for the two half-line mild solutions with slopes $\pm\theta$. Each is measurable from its raw half-line noise, and there is a common full event of identification with the two restricted polymer fields.<br>[Independent half-line solutions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineSHE/PhiHalfLineIndep.lean#L37) | [Lemma 3.4](#result-lemma-3.4) |
| <a name="result-lemma-3.6"></a>Lemma 3.6 | **Supporting Lean**<br>Proved for each positive mesh scale and real slope parameter. Lean constructs a measurable adapted grid field and the Walsh integral identity for fixed positive time and positive spatial endpoint.<br>[Grid mild equation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/HalfLineGrid/PhiPlusGridMild.lean#L49) | — |

## V-shaped solutions

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-4.1"></a>Lemma 4.1 | **Supporting Lean**<br>Proved for every $\theta>0$.<br>[V-profile decomposition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/Mixing/DecompositionProperties.lean#L21) | — |
| <a name="result-lemma-4.2"></a>Lemma 4.2 | **Supporting Lean**<br>Proved under the strictly increasing gap condition in $\mathcal X(\theta)$.<br>[Half-line comparison](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/Mixing/MixingVClose.lean#L22) | — |
| <a name="result-proposition-4.3"></a>Proposition 4.3 | **Unfinished**<br>The invariant-law exclusion remains open. Lean proves invariance of weak occupation-law limits for the pinned scalar process.<br>[Occupation-limit invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ProjectedFeller/CoordinateCenterOccupationLimitInvariant.lean#L28) | [Proposition 2.1](#result-proposition-2.1), [Proposition 2.11](#result-proposition-2.11), [Theorem 1.3](#result-theorem-1.3) |

## Shock-location fluctuations

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-5.1"></a>Lemma 5.1 | **Supporting Lean**<br>Proved with fixed-time almost-sure continuity, strict increase and two-end slope $2\theta$, pointwise measurability, the scaled intercept limit and a negligible envelope for every $0<\varepsilon<2\theta$. The zero is almost-everywhere measurable at each time.<br>[Conditional zero limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/ZeroTendstoInDistribution.lean#L23) | — |
| <a name="result-lemma-5.2"></a>Lemma 5.2 | **Unfinished**<br>The stated Green height tail remains open here. | — |
| <a name="result-lemma-5.3"></a>Lemma 5.3 | **Unfinished**<br>The stated spatial increment tail remains open here. The unit-square chaining bound is available under coordinate-increment tail premises.<br>[Unit-square chaining](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/UnitSquareChaining/UnitSquareChainingTail.lean#L27) | — |
| <a name="result-lemma-5.4"></a>Lemma 5.4 | **Unfinished**<br>The stated compact flat-height tail remains open here. | [Lemma 5.2](#result-lemma-5.2), [Lemma 5.3](#result-lemma-5.3), [Lemma A.1](#result-lemma-a.1) |
| <a name="result-lemma-5.5"></a>Lemma 5.5 | **Unfinished**<br>The stated global flat-height envelope remains open here. | [Lemma 5.4](#result-lemma-5.4) |

## Appendix A

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-a.1"></a>Lemma A.1 | **Supporting Lean**<br>Proved for measurable continuous fields on positive-dimensional rectangles under the coordinate-increment premises. The bound uses the covering factor $\prod_i(1+b_i/r_i)$ for side lengths $b_i$ and increment scales $r_i$, with the minimum coordinate tail exponent.<br>[Rectangle chaining](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/RectangleChainingTail.lean#L26) | — |
| <a name="result-lemma-a.2"></a>Lemma A.2 | **Supporting Lean**<br>Proved for a two-sided zero-drift Brownian path with the stated diffusivity and for every $\alpha,\lambda>0$.<br>[Negative moment](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/BrownianIntervalIntegralNegMoment.lean#L20) | — |
