# Dependence map for Sufficient statistics and extreme points

[Paper summary](../../guides/dynkin.md) · [Coverage table](../../coverage/dynkin.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin)**

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Convex measurable spaces"]
    S1["H-sufficiency"]
    S2["Limits of kernels"]
    S3["Gibbs states"]
    S4["Shift laws"]
    S5["Symmetric laws"]
    S6["Further results"]
    S7["Markov laws"]
    S8["Excessive measures"]
    S9["Stationary laws"]
    S2 --> S3
    S1 --> S3
    S2 --> S4
    S1 --> S4
    S3 --> S7
    S7 --> S9
    S4 --> S9
```

## Convex measurable spaces

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2.1-2.4"></a>§§2.1–2.4 · Convex measurable spaces and extreme points | **Restricted**<br>Core definitions for barycentres, convex classes, extreme points, simplexes and measure-class field equivalence. For the all-probabilities examples, the point-mass and simplex direction uses countable generation, with more general zero–one probability statements available separately.<br>[Barycentre](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Definitions.lean#L44)<br>[Extreme point](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Definitions.lean#L52)<br>[Convex class](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Definitions.lean#L70)<br>[Simplex](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Definitions.lean#L75)<br>[Isomorphism](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Definitions.lean#L88)<br>[Simplex of all probabilities](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/Held/AllProbabilitiesIsSimplex.lean) | — |

## H-sufficiency

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-3.1"></a>Theorem 3.1 · Unique mixture of extreme laws under H-sufficiency | **Formalized**<br>For a separable class with an H-sufficient field, the extreme laws form a measurable set and each law has a unique representing probability supported there. Convexity gives a simplex. Extremality is equivalent to triviality on the H-sufficient field.<br>[Unique representation](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L230)<br>[Representation by the kernel](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L242)<br>[Extremality criterion](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L261) | — |
| <a name="result-theorem-3.2"></a>Theorem 3.2 · Characterization of the H-sufficient field by extreme laws | **Formalized**<br>For a separable class admitting an H-sufficient field, a subfield is H-sufficient exactly when it is equivalent, for that class, to the field of events that are zero–one under every extreme law.<br>[Characterization of the H-sufficient field](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/SufficientField/HsufficientIffEquivalentExtremeZeroOneField.lean#L18) | [Theorem 3.1](#result-theorem-3.1) |
| <a name="result-lemma-3.1"></a>Lemma 3.1 · Conditional-expectation identities for invariant fields | **Formalized**<br>The invariant-field pullout and conditional-expectation identities.<br>[Invariant-field conditional expectations](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/KernelInvariance/InvariantFieldPreservesConditionalExpectations.lean#L19) | — |
| <a name="result-theorem-3.3"></a>Theorem 3.3 · Averaging H-sufficient statistics | **Restricted**<br>The forward direction assumes a nonempty class and one measurable set of full measure for every law on which the H-sufficient kernel has rows in that class.<br>[Lean statement](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/Held/ExistsAveragingHsufficientStatistic.lean#L20) | — |
| <a name="result-theorem-3.4"></a>Theorem 3.4 · Sufficient statistics and Markov semigroups | **Formalized**<br>On a countably generated space, invariance and preservation of the conditional expectations give H-sufficiency for a countable kernel family, a jointly measurable real-parameter semigroup, or a jointly measurable real-parameter group.<br>[Countable families](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/SufficientField/HsufficientOfCountableInvariantFamily.lean#L19)<br>[Measurable semigroups](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/SufficientField/HsufficientOfMeasurableMarkovSemigroup.lean)<br>[Measurable groups](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Core/SufficientField/HsufficientOfMeasurableMarkovGroup.lean) | — |
| <a name="result-3.5"></a>§3.5 · Composition of sufficient statistics | **Not in this snapshot**<br>General composition of sufficient statistics deferred. | — |

## Limits of kernels

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4.1-4.4-and-lemma-4.1"></a>§§4.1–4.4 and Lemma 4.1 · Asymptotic sufficiency and limiting kernels | **Formalized**<br>On a B-space, almost-sure convergence of the conditional expectations of bounded measurable tests gives asymptotic sufficiency and a sufficient limit kernel. The row-limit result for extreme laws uses a countable family of tests.<br>[Conditional limits](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Limits/AsymptoticSufficiency/AsymptoticallySufficientOfConditionalLimits.lean#L20)<br>[Sufficient limit kernel](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Limits/AsymptoticSufficiency/ExistsSufficientKernelOfConditionalLimits.lean)<br>[Row limits under extreme laws](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Limits/AsymptoticSufficiency/ExistsRowLimitOfExtremePoint.lean#L20) | — |
| <a name="result-lemma-4.2-and-its-corollary"></a>Lemma 4.2 and its corollary · Alternating conditional expectations and field intersections | **Not in this snapshot**<br>The general alternating-conditional-expectation argument and countable intersection were deferred. | — |

## Gibbs states

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-5.1"></a>Theorem 5.1 · Tail sufficiency and decomposition of Gibbs measures | **Formalized**<br>On a B-space, the tail of a specification with a countable cofinal family is H-sufficient. The specification kernels are asymptotically H-sufficient along each increasing cofinal sequence, with non-strict directedness in the corrected formulation. Every Gibbs law has a unique mixture of extreme Gibbs laws, and the extreme laws are exactly the tail-trivial ones.<br>[Tail H-sufficiency](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L271)<br>[Gibbs mixture](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L113)<br>[Tail-triviality criterion](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L105) | [§§4.1–4.4 and Lemma 4.1](#result-4.1-4.4-and-lemma-4.1), [Theorem 3.4](#result-theorem-3.4) |

## Shift laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-lemma-6.1-and-its-corollary"></a>Lemma 6.1 and its corollary · Cesàro averages and invariant-law decomposition | **Formalized**<br>For one measurable shift on a B-space, the Cesàro kernels converge almost surely under each invariant law to a common H-sufficient kernel. In the corrected corollary, a class closed under barycentres and preserved by the shift inherits H-sufficiency for its invariant laws from the shift-invariant part of a shift-stable H-sufficient field.<br>[Cesàro limit](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L283)<br>[H-sufficiency under one shift](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Frozen/Shift/Shift/HsufficientInvariantsOfShiftStable.lean#L20)<br>[Ergodic decomposition](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L73) | [§§4.1–4.4 and Lemma 4.1](#result-4.1-4.4-and-lemma-4.1), [Theorem 3.4](#result-theorem-3.4), [Lemma 3.1](#result-lemma-3.1) |
| <a name="result-theorem-6.1-and-the-group-remark"></a>Theorem 6.1 and the group remark · Invariant measures under group actions | **Not in this snapshot**<br>Countable-group and locally compact group extensions are outside the formalized scope. | [Lemma 6.1 and its corollary](#result-lemma-6.1-and-its-corollary), [Lemma 4.2 and its corollary](#result-lemma-4.2-and-its-corollary) |
| <a name="result-theorems-6.2-6.3"></a>Theorems 6.2–6.3 · Weighted shifts and cone fixed points | **Not in this snapshot**<br>Weighted shifts and cone fixed points are outside the formalized scope. | — |

## Symmetric laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7-and-theorem-7.1"></a>§7 and Theorem 7.1 · Exchangeable laws and their decomposition | **Not in this snapshot**<br>Symmetric laws and their exchangeable decompositions were deferred. | — |

## Further results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8"></a>§8 · Stochastic fields and interaction potentials | **Not in this snapshot**<br>Stochastic fields and interaction potentials were deferred. | — |
| <a name="result-10"></a>§10 · Entrance and exit laws | **Not in this snapshot**<br>Entrance and exit law theory is outside the formalized scope. | — |

## Markov laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-9.1"></a>Theorem 9.1 · H-sufficiency of the first-time coordinate and the past tail | **Restricted**<br>For a countable time order with standard Borel state spaces, the least-time coordinate generates an H-sufficient field when there is a least time. For a nonempty order without a least time, the past tail is H-sufficient and the splicing kernels along decreasing coinitial sequences are asymptotically H-sufficient.<br>[Least time](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L159)<br>[Past tail](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L175) | [Theorem 5.1](#result-theorem-5.1) |

## Excessive measures

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-11-and-theorem-11.1"></a>§11 and Theorem 11.1 · Excessive measures and birth–death processes | **Not in this snapshot**<br>Excessive measures, random birth and death, and their decomposition are outside the formalized scope. | — |

## Stationary laws

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-12.1-and-12.2"></a>Theorem 12.1 and §12.2 · Stationary Markov laws and ergodic decomposition | **Restricted**<br>For standard Borel states in discrete time and for jointly measurable real-time semigroups, Lean proves H-sufficiency of the invariant past tail and unique decomposition into extreme stationary Markov laws. In real time the tail uses events invariant almost surely under each shift for each law. Restriction to rational times is a convex measurable isomorphism. A continuous-path theorem gives the ergodicity criterion for the continuous shift.<br>[Integer-time tail](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L187)<br>[Integer-time mixture](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L218)<br>[Real-time tail](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L298)<br>[Rational restriction](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L322)<br>[Real-time mixture](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L382)<br>[Continuous flow](https://github.com/cjanjigi/KPZ/blob/main/ExtremeDecomposition/Dynkin/Reading/Theorems.lean#L414) | [Theorem 9.1](#result-theorem-9.1), [Lemma 6.1 and its corollary](#result-lemma-6.1-and-its-corollary) |
| <a name="result-12.3-and-theorems-12.2-12.3"></a>§12.3 and Theorems 12.2–12.3 · Stationary excessive measures and functions | **Not in this snapshot**<br>Stationary excessive functions are outside the formalized scope. | — |
