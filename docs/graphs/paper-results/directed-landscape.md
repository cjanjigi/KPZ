# Dependence map for The directed landscape

[Formalization guide](../../directed-landscape.md) · [Coverage table](../../coverage/directed-landscape.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Main results"]
    S1["Brownian melon and Airy inputs"]
    S2["Finite last-passage paths"]
    S3["Melon transform"]
    S4["Reversal and multipaths"]
    S5["Airy last passage"]
    S6["Path localization"]
    S7["The Airy sheet"]
    S8["Sheet composition"]
    S9["Landscape law"]
    S10["Brownian convergence"]
    S11["Landscape geodesics"]
    S12["Geodesic convergence"]
    S7 --> S0
    S10 --> S0
    S11 --> S0
    S12 --> S0
    S2 --> S3
    S3 --> S4
    S1 --> S5
    S4 --> S5
    S5 --> S6
    S1 --> S6
    S3 --> S6
    S2 --> S6
    S1 --> S7
    S6 --> S7
    S7 --> S8
    S2 --> S8
    S1 --> S8
    S7 --> S9
    S8 --> S9
    S1 --> S9
    S7 --> S10
    S8 --> S10
    S9 --> S10
    S1 --> S10
    S2 --> S10
    S8 --> S11
    S10 --> S12
```

## Main results

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-1.1"></a>1.1 · Uniform convergence of rescaled Brownian LPP paths | **Not in this snapshot** | — |
| <a name="result-1.2"></a>1.2 · Definition of the diagonally stationary Airy sheet | **Supporting Lean**<br>Definition available as IsAirySheet.<br>[IsAirySheet](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L179) | — |
| <a name="result-1.3"></a>1.3 · Airy sheet existence, uniqueness, and Brownian LPP coupling | **Formalized**<br>Proved by one coupling of the sheet and all Brownian environments. The compact $3/2$-exponential error moments are eventually integrable and tend to one.<br>[exists_unique_airy_sheet_and_coupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L33) | [8.2](#result-8.2), [8.3](#result-8.3) |
| <a name="result-1.4"></a>1.4 · Definition of the directed landscape | **Supporting Lean**<br>Definition available as IsDirectedLandscapeLaw.<br>[IsDirectedLandscapeLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L283) | — |
| <a name="result-1.5"></a>1.5 · Brownian LPP convergence to the directed landscape | **Restricted**<br>The four-parameter Brownian approximations have subsequential limits with attained composition and independence on disjoint slabs. The whole-sequence coupling and error moment remain open in Lean.<br>[Subsequential limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean#L173)<br>[Slab independence and composition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean#L216) | [11.1](#result-11.1) |
| <a name="result-1.6"></a>1.6 · Compact spatial and temporal moduli of the landscape | **Restricted**<br>Compact dyadic edge bounds and a logarithmic modulus for nearby continuum points are available.<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean)<br>[HeadlineLandscapeNearbyModulusWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeNearbyModulusWired.lean) | — |
| <a name="result-1.7"></a>1.7 · Unique geodesics and their scaling and regularity | **Not in this snapshot** | [12.1](#result-12.1), [12.3](#result-12.3) |
| <a name="result-1.8"></a>1.8 · Convergence of LPP paths to landscape geodesics | **Not in this snapshot** | [11.1](#result-11.1), [13.5](#result-13.5) |

## Brownian melon and Airy inputs

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2.1"></a>2.1 · Brownian melon convergence to the parabolic Airy ensemble | **Supporting Lean**<br>Proved weak convergence of the rescaled Brownian melon to a strictly ordered law on the countable product of continuous path spaces.<br>[CHActualAiryPathLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean) | — |
| <a name="result-2.2"></a>2.2 · Absolute continuity of Airy line increments | **Supporting Lean**<br>Proved absolute continuity of the increments of any finite block of top Airy rows on a compact interval with respect to independent variance-two Wiener paths.<br>[Airy row increments](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBrownianSliceAbsoluteContinuity.lean#L347) | — |
| <a name="result-2.3"></a>2.3 · Tracy–Widom law and tail bounds for the top Airy line | **Restricted**<br>The actual top row has a two-sided exponential tail with exponent $3/2$. The Tracy–Widom identification and sharper lower tail are outside the selected scope.<br>[AiryActualOnePointTail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualOnePointTail.lean) | — |
| <a name="result-2.4"></a>2.4 · Gaussian increment tails for the top Airy line | **Supporting Lean**<br>Proved Gaussian increment tails for the parabolically corrected top row at the square-root scale.<br>[HeadlineAiryGaussianIncrement](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineAiryGaussianIncrement.lean) | — |
| <a name="result-2.5"></a>2.5 · One-point tails for the finite-melon top value | **Supporting Lean**<br>Proved the two-sided $3/2$-exponential tail for Brownian bulk readouts at every positive time, with fluctuation scale $\sqrt{t}n^{-1/6}$.<br>[Brownian bulk one-point tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianGeneralOnePointTail.lean#L82) | — |
| <a name="result-2.6"></a>2.6 · Increment tails for the finite-melon top line | **Supporting Lean**<br>Proved the strict $3/2$-exponential tail for Brownian bulk increments in later-minus-earlier order, with the deterministic drift subtracted.<br>[Brownian bulk increment tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianGeneralIncrementTail.lean#L119) | — |
| <a name="result-2.7"></a>2.7 · Logarithmic upper barrier for the top melon | **Supporting Lean**<br>Proved the global log-time upper barrier for Brownian bulk readouts with logarithmic power $2/3$ and tail exponent $3/2$.<br>[Log-time barrier](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianGlobalLogTimeBarrier.lean#L321) | — |
| <a name="result-2.8"></a>2.8 · Logarithmic modulus from coordinatewise increment tails | **Supporting Lean**<br>A real-valued rectangle chaining theorem gives a logarithmic modulus and a stretched-exponential tail from coordinatewise tails. A Brownian application gives local oscillation estimates for long slices.<br>[Rectangle chaining](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/RectangleChainingTail.lean#L26)<br>[Long-slice modulus](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicLongModulus.lean#L15) | — |

## Finite last-passage paths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3.1"></a>3.1 · Optimality between points along a maximizing path | **Supporting Lean**<br>The finite value splits at a point occupied by an optimizer.<br>[FiniteOccupiedPointComposition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteOccupiedPointComposition.lean) | — |
| <a name="result-3.2"></a>3.2 · Last-passage composition across a level interface | **Formalized**<br>Proved finite composition using either a common row or two adjacent rows.<br>[Common row](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompCommonRow.lean#L15)<br>[Adjacent rows](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompAdjacentRows.lean#L15) | [3.1](#result-3.1) |
| <a name="result-3.3"></a>3.3 · Monotonicity of interface-centered split costs | **Supporting Lean**<br>After subtracting the interface row from the prefix cost and adding it to the suffix cost, the prefix is nondecreasing and the suffix is nonincreasing in the split time. The supremum of their sum recovers the full last-passage value.<br>[Split monotonicity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteCompositionMonotonicity.lean#L14) | [3.2](#result-3.2) |
| <a name="result-3.4"></a>3.4 · Closedness of the optimizer set | **Supporting Lean**<br>Proved closedness of the graph of optimizing jump tuples for fixed endpoints. The finite jump simplex is compact, and the last-passage value is attained.<br>[Closed optimizer graph](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicMeasurable.lean#L26)<br>[Finite attainment](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtrema.lean#L46)<br>[Compact simplex](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteSimplex.lean#L14) | — |
| <a name="result-3.5"></a>3.5 · Existence of leftmost and rightmost maximizing paths | **Supporting Lean**<br>Proved existence of the least and greatest optimizers in jump-time coordinates.<br>[FiniteExtremalGeodesics](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesics.lean) | [3.4](#result-3.4) |
| <a name="result-3.6"></a>3.6 · Monotonicity and one-sided continuity of extremal paths | **Supporting Lean**<br>Proved monotonicity in the endpoints and continuity under one-sided approach in jump-time coordinates.<br>[FiniteExtremalGeodesicContinuity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicContinuity.lean) | [3.5](#result-3.5) |
| <a name="result-3.7"></a>3.7 · Coalescence of ordered extremal paths | **Supporting Lean**<br>The rightmost and leftmost path tree theorems give coincidence between common points for ordered endpoints.<br>[FiniteExtremalGeodesicTree](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicTree.lean) | [3.1](#result-3.1), [3.5](#result-3.5), [3.6](#result-3.6) |
| <a name="result-3.8"></a>3.8 · The last-passage quadrangle inequality | **Supporting Lean**<br>Proved the finite last-passage quadrangle inequality.<br>[Finite quadrangle inequality](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetQuadrangleLimit.lean#L46) | — |

## Melon transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4.1"></a>4.1 · Reduced-word melon invariance of joint last-passage values | **Supporting Lean**<br>The canonical melon action preserves the value over admissible disjoint bottom-to-top path families with nonnegative starts. The same invariance holds for each finite word of adjacent updates.<br>[Multipath invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanCanonicalMultipath.lean#L12)<br>[Reduced-word independence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanRootWordChoice.lean#L454) | [4.2](#result-4.2), [4.3](#result-4.3), [4.4](#result-4.4) |
| <a name="result-4.2"></a>4.2 · Two-line preservation of single-path last passage | **Supporting Lean**<br>Proved two-row single-path invariance under the adjacent Pitman transform for ordered endpoints with nonnegative start.<br>[Two-row last passage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AdjacentPitmanTwoRowLPP.lean#L173) | — |
| <a name="result-4.3"></a>4.3 · Two-line preservation of disjoint multipaths | **Supporting Lean**<br>Proved invariance of the two-row path-family value for ordered endpoints with nonnegative starts admitting a disjoint family.<br>[Two-row multipath invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AdjacentPitmanTwoRowMultipath.lean#L323) | [4.2](#result-4.2) |
| <a name="result-4.4"></a>4.4 · Multipath composition across a level interface | **Supporting Lean**<br>Proved that a disjoint-family last-passage value is the supremum of the sum of the two restricted family values over admissible ordered crossing times at an adjacent-row cut.<br>[Multipath splitting](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteDisjointFamilyVariationalSplit.lean#L179) | [3.2](#result-3.2) |
| <a name="result-4.5"></a>4.5 · Disjointness of opposite extremal paths after melonization | **Supporting Lean**<br>The finite canonical melon preserves disjointness of opposite extremal optimizers under the hypotheses in the linked declaration.<br>[PitmanExtremalDisjointness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanExtremalDisjointness.lean) | [3.5](#result-3.5), [4.1](#result-4.1) |

## Reversal and multipaths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-5.1"></a>5.1 · Ordered maximizing paths occupy the top lines | **Supporting Lean**<br>Supporting finite endpoint-sum identity for ordered profiles.<br>[OrderedMelonEndpointSum](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonEndpointSum.lean) | — |
| <a name="result-5.2"></a>5.2 · Time and level reversal under melonization | **Supporting Lean**<br>Supporting multipath reversal and reverse-melon identities.<br>[OrderedMelonReverseFirstPassage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonReverseFirstPassage.lean)<br>[RescaledBrownianReverseFirstPassageLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/RescaledBrownianReverseFirstPassageLaw.lean) | [4.1](#result-4.1) |
| <a name="result-5.3"></a>5.3 · The reverse-melon first-passage formula | **Supporting Lean**<br>Proved the finite reverse-melon first-passage formula and the rescaled Brownian law.<br>[OrderedMelonReverseFirstPassage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonReverseFirstPassage.lean)<br>[RescaledBrownianReverseFirstPassageLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/RescaledBrownianReverseFirstPassageLaw.lean) | [4.1](#result-4.1), [5.1](#result-5.1), [5.2](#result-5.2) |

## Airy last passage

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-6.1"></a>6.1 · Asymptotics of centered melon values | **Supporting Lean**<br>For any positive start parameter and sequence of endpoint coordinates, the centered Brownian prefix readout has summable limsup tail probabilities at each positive multiple of $\sqrt{k}$. Lean subtracts the terminal-coordinate term $2z_kx$ from the readout.<br>[Summable prefix tails](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonLongBoundWired.lean#L15)<br>[Centering identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonLongBoundPortmanteau.lean#L18) | [6.2](#result-6.2), [6.3](#result-6.3) |
| <a name="result-6.2"></a>6.2 · Airy last passage as a fixed-rank melon limit | **Restricted**<br>The fixed-rank readout convergence theorem uses convergence of the top melon rows and the stated symmetry laws of the limit.<br>[AiryBackwardReadoutLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBackwardReadoutLimit.lean) | [2.1](#result-2.1), [5.3](#result-5.3) |
| <a name="result-6.3"></a>6.3 · Summable error bounds for Airy last passage | **Supporting Lean**<br>Proved a two-sided log-corrected error estimate with summable probabilities for the actual Airy ensemble.<br>[AiryActualPassageErrorFinal](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualPassageErrorFinal.lean) | [2.5](#result-2.5), [6.4](#result-6.4), [6.5](#result-6.5), [6.6](#result-6.6), [6.7](#result-6.7), [6.8](#result-6.8), [6.9](#result-6.9) |
| <a name="result-6.4"></a>6.4 · The close-gap Airy bridge graph | **Supporting Lean**<br>The close-gap adjacency and incidence events are defined on the observed grid.<br>[AiryBridgeGraph](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBridgeGraph.lean) | — |
| <a name="result-6.5"></a>6.5 · Conditioned variance-two bridge concatenation | **Supporting Lean**<br>The splice kernel and its conditioned cell laws implement the grid bridge construction used in the proof.<br>[DVBridgeSpliceKernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVBridgeSpliceKernel.lean)<br>[DVBridgeSpliceSuffixLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVBridgeSpliceSuffixLaw.lean) | [6.4](#result-6.4) |
| <a name="result-6.6"></a>6.6 · Total variation approximation by Airy bridges | **Supporting Lean**<br>Proved a total-variation estimate for the actual top Airy slab and the grid bridge mixture under the stated mesh and parameter bounds.<br>[DVAiryBridgeComparison](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryBridgeComparison.lean) | [6.5](#result-6.5) |
| <a name="result-6.7"></a>6.7 · Incidence tails for close-gap edges | **Restricted**<br>An incidence tail bound for the grid used in the passage estimate is available.<br>[DVAiryGridIncidence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryGridIncidence.lean) | — |
| <a name="result-6.8"></a>6.8 · Summable Brownian-scale modulus for Airy lines | **Restricted**<br>The top-row cell oscillation events used for the passage estimate are summable.<br>[DVAiryTopCellModulus](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryTopCellModulus.lean) | — |
| <a name="result-6.9"></a>6.9 · Upper and lower bounds for last passage of a sum | **Supporting Lean**<br>Proved the deterministic upper and lower passage bounds.<br>[AiryLastPassageSubadditivity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryLastPassageSubadditivity.lean) | — |

## Path localization

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7.1"></a>7.1 · Localization and tightness of scaled melon jump times | **Supporting Lean**<br>The Brownian melon jump estimates give compact-uniform summable localization and fixed-rank tightness.<br>[BrownianMelonJumpCompactWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonJumpCompactWired.lean)<br>[BrownianMelonJumpTightnessWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonJumpTightnessWired.lean) | [6.1](#result-6.1), [2.5](#result-2.5), [4.1](#result-4.1), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-7.2"></a>7.2 · Intersection of nearby-start melon paths | **Supporting Lean**<br>Proved the iterated limit for the nearby-start path nonintersection probability.<br>[BrownianMelonClosePathLimitWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonClosePathLimitWired.lean) | [7.1](#result-7.1), [2.1](#result-2.1), [2.2](#result-2.2), [4.5](#result-4.5), [3.6](#result-3.6) |

## The Airy sheet

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8.1"></a>8.1 · Definition of the diagonally stationary Airy sheet | **Supporting Lean**<br>Definition available as IsAirySheet, including one coupling for the top row and all rational differences.<br>[IsAirySheet](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L179) | — |
| <a name="result-8.2"></a>8.2 · Uniqueness of the Airy sheet law by ergodic averaging | **Formalized**<br>Proved uniqueness for sheets coupled to the prescribed Airy line law, using ergodicity of the top row to determine the additive constant.<br>[Airy sheet law uniqueness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetLawUniqueness.lean#L91) | [8.1](#result-8.1) |
| <a name="result-8.3"></a>8.3 · Airy sheet existence and quantitative Brownian LPP coupling | **Formalized**<br>Proved existence with one common Brownian coupling. For every compact set a $3/2$-exponential error moment is eventually integrable and tends to one.<br>[Airy sheet and Brownian coupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L33)<br>[Error moment](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L228) | [8.2](#result-8.2), [8.4](#result-8.4), [8.5](#result-8.5) |
| <a name="result-8.4"></a>8.4 · Tightness and coupled limits of preliminary sheets | **Supporting Lean**<br>Proved tightness of the preliminary sheet laws and a compact exponential moment limit on a common trajectory for every convergent subsequence.<br>[PreliminaryAirySheetFullTightnessCoupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PreliminaryAirySheetFullTightnessCoupling.lean) | [2.5](#result-2.5), [2.6](#result-2.6), [2.8](#result-2.8) |
| <a name="result-8.5"></a>8.5 · Rational Airy LPP differences in coupled sheet limits | **Supporting Lean**<br>Proved that every preliminary Brownian sheet subsequential limit admits the Airy line coupling with the eventual rational difference identity.<br>[AirySheetActualCouplingWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualCouplingWired.lean) | [8.1](#result-8.1), [8.4](#result-8.4), [7.1](#result-7.1), [7.2](#result-7.2), [2.1](#result-2.1) |

## Sheet composition

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-9.1"></a>9.1 · Airy sheet symmetries and the quadrangle inequality | **Supporting Lean**<br>Proved reflection and corrected terminal-shift symmetry for the actual sheet law and transferred the quadrangle inequality from the preliminary laws.<br>[HeadlineSheetSymmetriesWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineSheetSymmetriesWired.lean)<br>[AirySheetQuadrangleLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetQuadrangleLimit.lean) | [8.3](#result-8.3), [3.8](#result-3.8) |
| <a name="result-9.2"></a>9.2 · Airy sheet composition and monotone extremal optimizers | **Formalized**<br>Proved the attained composition law at cube-sum scale and monotonicity of the extremal maximizers.<br>[Metric composition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L51)<br>[Monotone extreme maximizers](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualMetricLaw.lean#L140) | [8.3](#result-8.3), [9.3](#result-9.3), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-9.3"></a>9.3 · Localization of two-melon maximizing locations | **Supporting Lean**<br>Lean bounds the probability that any maximizer of the finite Brownian prefix–suffix sum lies outside the window at the $3/4$ tail exponent. It also gives bounds for the greatest cut in normalized Brownian readouts.<br>[Brownian slice localization](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianSliceLocalization.lean#L200)<br>[Greatest-cut localization](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicSeamTail.lean#L192) | [9.4](#result-9.4), [2.5](#result-2.5), [2.7](#result-2.7) |
| <a name="result-9.4"></a>9.4 · Square-root shape deficit away from the split | **Supporting Lean**<br>The normalized square-root shape deficit and logarithmic barriers give strict separation away from the split under the displayed parameter bounds.<br>[Shape deficit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianSliceDeficit.lean#L69)<br>[Strict separation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianSliceSeparation.lean#L95) | — |
| <a name="result-9.5"></a>9.5 · Unique maximizer of two parabolic Airy processes | **Restricted**<br>An excess-height tail for the sum of the scaled top Airy rows is available.<br>[HeadlineSheetSeamExcessWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineSheetSeamExcessWired.lean) | — |

## Landscape law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-10.1"></a>10.1 · Definition of the continuous directed landscape | **Supporting Lean**<br>Definition available as IsDirectedLandscapeLaw. The existence and uniqueness theorem is listed in 10.9.<br>[IsDirectedLandscapeLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L283) | — |
| <a name="result-10.2"></a>10.2 · Symmetries of the dyadic landscape law | **Restricted**<br>The centered dyadic law is invariant under time and space translations, flip, and shear. This result treats the dyadic restriction.<br>[ContinuumDyadicStationarySymmetries](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicStationarySymmetries.lean) | — |
| <a name="result-10.3"></a>10.3 · Existence and uniqueness of the dyadic landscape | **Supporting Lean**<br>Proved existence and uniqueness of the dyadic landscape law from the Airy sheet composition law.<br>[ContinuumDyadicLandscapeExistence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicLandscapeExistence.lean)<br>[AirySheetActualMetricLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualMetricLaw.lean) | [10.1](#result-10.1), [8.3](#result-8.3), [9.2](#result-9.2) |
| <a name="result-10.4"></a>10.4 · Spatial and temporal tails of centered dyadic increments | **Restricted**<br>The landscape proof uses spatial and temporal edge tails for the dyadic law on compact boxes.<br>[ContinuumDyadicCompactEdgeTails](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicCompactEdgeTails.lean)<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean) | [10.3](#result-10.3), [9.5](#result-9.5) |
| <a name="result-10.5"></a>10.5 · Compact moduli of the landscape | **Restricted**<br>The dyadic edge controls give a nearby log-corrected modulus for the continuous extension.<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean)<br>[HeadlineLandscapeNearbyModulusWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeNearbyModulusWired.lean) | [10.4](#result-10.4), [2.8](#result-2.8) |
| <a name="result-10.6"></a>10.6 · Short-duration decay of the centered landscape | **Supporting Lean**<br>Proved short-duration decay of the centered field on bounded sets for the constructed extension from the dyadic law and its edge bounds.<br>[HeadlineLandscapeZeroDecayWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeZeroDecayWired.lean) | [10.5](#result-10.5) |
| <a name="result-10.7"></a>10.7 · Global parabolic bound for the landscape | **Supporting Lean**<br>A global parabolic bound follows from the centered estimates on a box exhaustion. The distant-seam consequence is used in the landscape proof.<br>[ContinuumLandscapeGlobalParabolicBound](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumLandscapeGlobalParabolicBound.lean)<br>[HeadlineLandscapeDistantSeam](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeDistantSeam.lean) | [10.6](#result-10.6) |
| <a name="result-10.8"></a>10.8 · Real-time composition and compact bounds on maximizing locations | **Supporting Lean**<br>Proved real-time attained composition and compact-uniform bounds on all maximizing locations for the dyadic extension, using distant-seam decay.<br>[ContinuumLandscapeLawFromDyadicExtension](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumLandscapeLawFromDyadicExtension.lean)<br>[ContinuumDyadicOffGridMetric](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicOffGridMetric.lean) | [10.3](#result-10.3), [10.4](#result-10.4), [10.5](#result-10.5), [10.7](#result-10.7) |
| <a name="result-10.9"></a>10.9 · Existence and uniqueness of the directed landscape | **Formalized**<br>Proved as exists_unique_directed_landscape with scaled Airy sheet marginals, independence on disjoint slabs, and simultaneous attained composition.<br>[exists_unique_directed_landscape](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L67) | [10.1](#result-10.1), [10.3](#result-10.3), [10.8](#result-10.8) |

## Brownian convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-11.1"></a>11.1 · Coupled convergence of Brownian LPP fields | **Restricted**<br>Lean gives a global subsequential limit with attained composition and slab independence. The compact unit-slab comparison and the fixed-slab theorem identify the limiting slab laws given convergence of the preliminary sheet laws. Full space-time convergence, a whole-sequence coupling, and the compact $3/4$-exponential error moment remain open in Lean.<br>[Global subsequential limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean#L173)<br>[Continuum comparison](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridContinuumUniform.lean#L443)<br>[Slab independence and composition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean#L216)<br>[Compact unit-slab comparison](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianUnitSheetSlabNormalization.lean#L128)<br>[Fixed-slab marginal](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumFixedSlabMarginalAssembly.lean#L104) | [8.3](#result-8.3), [9.3](#result-9.3), [10.9](#result-10.9), [11.2](#result-11.2) |
| <a name="result-11.2"></a>11.2 · Compact time-grid increment tails for rescaled LPP | **Supporting Lean**<br>Proved the two-time grid bound for fixed spatial endpoints, with duration bounded away from zero and mesh fine enough for the compact. The tail event is strict, including when both time displacements vanish.<br>[Terminal-time increment tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicTimeTail.lean#L62)<br>[Two-time grid increment tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicTwoTimeTail.lean#L418) | [2.5](#result-2.5), [2.6](#result-2.6), [2.7](#result-2.7), [2.8](#result-2.8), [9.3](#result-9.3), [3.2](#result-3.2) |

## Landscape geodesics

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-12.1"></a>12.1 · Almost-sure uniqueness of directed geodesics | **Not in this snapshot** | [9.5](#result-9.5), [12.2](#result-12.2) |
| <a name="result-12.2"></a>12.2 · Cubic-exponential tails for midpoint deviations | **Not in this snapshot** | — |
| <a name="result-12.3"></a>12.3 · Logarithmic two-thirds modulus of the unit geodesic | **Not in this snapshot** | [12.2](#result-12.2) |

## Geodesic convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-13.1"></a>13.1 · Graph convergence of geodesics under landscape convergence | **Not in this snapshot** | [13.2](#result-13.2), [13.3](#result-13.3) |
| <a name="result-13.2"></a>13.2 · Extremal geodesics in a proper landscape | **Not in this snapshot** | — |
| <a name="result-13.3"></a>13.3 · Local upper bounds near the time diagonal | **Not in this snapshot** | — |
| <a name="result-13.4"></a>13.4 · Uniform convergence from inverse-smoothed graph convergence | **Not in this snapshot** | — |
| <a name="result-13.5"></a>13.5 · Convergence of Brownian LPP paths under a common coupling | **Not in this snapshot** | [11.1](#result-11.1), [13.1](#result-13.1), [13.4](#result-13.4) |
