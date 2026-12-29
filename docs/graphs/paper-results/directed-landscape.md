# Dependence map for The directed landscape

[Paper summary](../../directed-landscape.md) · [Coverage table](../../coverage/directed-landscape.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape)**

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
| <a name="result-1.1"></a>1.1 · Uniform convergence of rescaled Brownian LPP paths | **Not in this snapshot**<br>The coupled geodesic limit has no linked Lean declaration. | — |
| <a name="result-1.2"></a>1.2 · Definition of the diagonally stationary Airy sheet | **Formalized**<br>The law predicate includes diagonal stationarity and one coupling with the parabolic Airy line law for the top row and all eventual rational differences.<br>[IsAirySheet](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L179) | — |
| <a name="result-1.3"></a>1.3 · Airy sheet existence, uniqueness, and Brownian LPP coupling | **Formalized**<br>Proved by one coupling of the sheet and all Brownian environments. The compact $3/2$-exponential error moments are eventually integrable and tend to one.<br>[exists_unique_airy_sheet_and_coupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L33) | [8.2](#result-8.2), [8.3](#result-8.3) |
| <a name="result-1.4"></a>1.4 · Definition of the directed landscape | **Formalized**<br>The law predicate gives scaled Airy sheet marginals, independence of disjoint open slabs, and simultaneous attained metric composition.<br>[IsDirectedLandscapeLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L283) | — |
| <a name="result-1.5"></a>1.5 · Brownian LPP convergence to the directed landscape | **Restricted**<br>The four-parameter Brownian approximations have subsequential limits with attained composition and independence on disjoint slabs. The whole-sequence coupling and error moment remain open in Lean.<br>[Subsequential limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean#L173)<br>[Slab independence and composition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean#L216) | [11.1](#result-11.1) |
| <a name="result-1.6"></a>1.6 · Compact spatial and temporal moduli of the landscape | **Restricted**<br>Lean controls dyadic coordinate edges and proves a nearby modulus at joint displacement scale $\delta^{1/3}\log^{2/3}(1/\delta)$. The separate spatial and temporal moduli with the stated compact random constant remain unassembled.<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean)<br>[HeadlineLandscapeNearbyModulusWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeNearbyModulusWired.lean) | — |
| <a name="result-1.7"></a>1.7 · Unique geodesics and their scaling and regularity | **Not in this snapshot**<br>The directed geodesic theorem has no linked Lean declaration. | [12.1](#result-12.1), [12.3](#result-12.3) |
| <a name="result-1.8"></a>1.8 · Convergence of LPP paths to landscape geodesics | **Not in this snapshot**<br>The common-event geodesic convergence theorem has no linked Lean declaration. | [11.1](#result-11.1), [13.5](#result-13.5) |

## Brownian melon and Airy inputs

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2.1"></a>2.1 · Brownian melon convergence to the parabolic Airy ensemble | **Formalized**<br>Proved weak convergence of the rescaled Brownian melon to a strictly ordered law on the countable product of continuous path spaces.<br>[Brownian melon path limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean#L343) | — |
| <a name="result-2.2"></a>2.2 · Absolute continuity of Airy line increments | **Formalized**<br>The increment paths of the first $k$ Airy lines on any compact interval of positive length are absolutely continuous with respect to $k$ independent variance-two Wiener paths.<br>[Airy row increments](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBrownianSliceAbsoluteContinuity.lean#L347) | — |
| <a name="result-2.3"></a>2.3 · Tracy–Widom law and tail bounds for the top Airy line | **Restricted**<br>The detrended top row has an Airy-kernel Fredholm formula for its cumulative distribution, including at a single time. Its two-sided tail bound has exponent $3/2$. The cubic lower-tail bound remains open here.<br>[Fredholm CDF](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualTopRowLaw.lean#L227)<br>[Two-sided tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualOnePointTail.lean#L19) | — |
| <a name="result-2.4"></a>2.4 · Gaussian increment tails for the top Airy line | **Formalized**<br>Proved Gaussian increment tails for the parabolically corrected top row at the square-root scale.<br>[HeadlineAiryGaussianIncrement](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineAiryGaussianIncrement.lean) | — |
| <a name="result-2.5"></a>2.5 · One-point tails for the finite-melon top value | **Formalized**<br>For each positive time $t$, the Brownian bulk last-passage value has a two-sided $3/2$-exponential tail on fluctuation scale $\sqrt{t}n^{-1/6}$.<br>[Brownian bulk one-point tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianGeneralOnePointTail.lean#L82) | — |
| <a name="result-2.6"></a>2.6 · Increment tails for the finite-melon top line | **Formalized**<br>Lean subtracts the drift from the later-minus-earlier increment. This corrects the sign in the paper’s earlier-minus-later display.<br>[Brownian bulk increment tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianGeneralIncrementTail.lean#L119) | — |
| <a name="result-2.7"></a>2.7 · Logarithmic upper barrier for the top melon | **Formalized**<br>Brownian bulk last-passage values satisfy a global upper barrier in logarithmic time, with logarithmic power $2/3$ and tail exponent $3/2$.<br>[Log-time barrier](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianGlobalLogTimeBarrier.lean#L321) | — |
| <a name="result-2.8"></a>2.8 · Logarithmic modulus from coordinatewise increment tails | **Restricted**<br>The real-valued rectangle theorem gives the logarithmic modulus and controls its random constant with the covering factor $\prod_i(1+b_i/r_i)$. The paper states a vector-valued version.<br>[Rectangle chaining](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KS/ZeroLimitAndMoments/RectangleChainingTail.lean#L26)<br>[Long-slice modulus](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicLongModulus.lean#L15) | — |

## Finite last-passage paths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3.1"></a>3.1 · Optimality between points along a maximizing path | **Supporting Lean**<br>The finite value splits at one point occupied by an optimizer. The paper states optimality of the path restricted between two points.<br>[Occupied-point splitting](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteOccupiedPointComposition.lean#L24) | — |
| <a name="result-3.2"></a>3.2 · Last-passage composition across a level interface | **Formalized**<br>Proved finite composition using either a common row or two adjacent rows.<br>[Common row](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompCommonRow.lean#L15)<br>[Adjacent rows](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompAdjacentRows.lean#L15) | [3.1](#result-3.1) |
| <a name="result-3.3"></a>3.3 · Monotonicity of interface-centered split costs | **Formalized**<br>After subtracting the interface row from the prefix cost and adding it to the suffix cost, the prefix is nondecreasing and the suffix is nonincreasing in the split time. The supremum of their sum recovers the full last-passage value.<br>[Split monotonicity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteCompositionMonotonicity.lean#L14) | [3.2](#result-3.2) |
| <a name="result-3.4"></a>3.4 · Closedness of the optimizer set | **Formalized**<br>Proved closedness of the graph of optimizing jump tuples for fixed endpoints. The finite jump simplex is compact, and the last-passage value is attained.<br>[Closed optimizer graph](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicMeasurable.lean#L26)<br>[Finite attainment](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtrema.lean#L46)<br>[Compact simplex](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteSimplex.lean#L14) | — |
| <a name="result-3.5"></a>3.5 · Existence of leftmost and rightmost maximizing paths | **Formalized**<br>Proved existence of the least and greatest optimizers in jump-time coordinates.<br>[Extremal optimizers](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesics.lean#L77) | [3.4](#result-3.4) |
| <a name="result-3.6"></a>3.6 · Monotonicity and one-sided continuity of extremal paths | **Formalized**<br>Proved monotonicity in the endpoints and continuity under one-sided approach in jump-time coordinates.<br>[Monotonicity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicContinuity.lean#L35)<br>[Continuity from above](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicContinuity.lean#L201)<br>[Continuity from below](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicContinuity.lean#L233) | [3.5](#result-3.5) |
| <a name="result-3.7"></a>3.7 · Coalescence of ordered extremal paths | **Formalized**<br>For two same-sided extremal paths with ordered endpoints, the coincidence times form an interval with possibly excluded endpoints, and the paths are strictly ordered outside its closed hull.<br>[Rightmost paths](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicTree.lean#L407)<br>[Leftmost paths](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicTree.lean#L431) | [3.1](#result-3.1), [3.5](#result-3.5), [3.6](#result-3.6) |
| <a name="result-3.8"></a>3.8 · The last-passage quadrangle inequality | **Formalized**<br>Proved the finite last-passage quadrangle inequality.<br>[Finite quadrangle inequality](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetQuadrangleLimit.lean#L46) | — |

## Melon transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4.1"></a>4.1 · Reduced-word melon invariance of joint last-passage values | **Formalized**<br>The canonical melon action preserves the value over admissible disjoint bottom-to-top path families with nonnegative starts. The same invariance holds for each finite word of adjacent updates.<br>[Multipath invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanCanonicalMultipath.lean#L12)<br>[Reduced-word independence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanRootWordChoice.lean#L454) | [4.2](#result-4.2), [4.3](#result-4.3), [4.4](#result-4.4) |
| <a name="result-4.2"></a>4.2 · Two-line preservation of single-path last passage | **Formalized**<br>Proved two-row single-path invariance under the adjacent Pitman transform for ordered endpoints with nonnegative start.<br>[Two-row last passage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AdjacentPitmanTwoRowLPP.lean#L173) | — |
| <a name="result-4.3"></a>4.3 · Two-line preservation of disjoint multipaths | **Formalized**<br>Proved invariance of the two-row path-family value for ordered endpoints with nonnegative starts admitting a disjoint family.<br>[Two-row multipath invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AdjacentPitmanTwoRowMultipath.lean#L323) | [4.2](#result-4.2) |
| <a name="result-4.4"></a>4.4 · Multipath composition across a level interface | **Formalized**<br>Proved that a disjoint-family last-passage value is the supremum of the sum of the two restricted family values over admissible ordered crossing times at an adjacent-row cut.<br>[Multipath splitting](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteDisjointFamilyVariationalSplit.lean#L179) | [3.2](#result-3.2) |
| <a name="result-4.5"></a>4.5 · Disjointness of opposite extremal paths after melonization | **Formalized**<br>The leftmost path from the first pair and the rightmost path from the second pair are disjoint exactly when their counterparts after melonization are disjoint.<br>[Extremal disjointness equivalence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanExtremalDisjointness.lean#L166) | [3.5](#result-3.5), [4.1](#result-4.1) |

## Reversal and multipaths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-5.1"></a>5.1 · Ordered maximizing paths occupy the top lines | **Supporting Lean**<br>Lean proves an endpoint-sum identity for coincident endpoints and a value-splitting identity when the first paths start together and share a terminal time with the last path. The general maximizing-family assertion in Lemma 5.1 is separate.<br>[Ordered endpoint sum](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonEndpointSum.lean#L349)<br>[Mixed-start split](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonMixedStart.lean#L495) | — |
| <a name="result-5.2"></a>5.2 · Time and level reversal under melonization | **Supporting Lean**<br>Simultaneous time and row reversal preserves the mixed-family last-passage value for admissible original and reflected endpoint lists. Melon invariance supplies the other equality in the reverse-melon argument.<br>[Multipath reversal](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonReverseFirstPassage.lean#L163)<br>[Melon invariance](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanCanonicalMultipath.lean#L12) | [4.1](#result-4.1) |
| <a name="result-5.3"></a>5.3 · The reverse-melon first-passage formula | **Formalized**<br>Proved the finite reverse-melon first-passage formula and the rescaled Brownian law.<br>[Reverse-melon first passage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonReverseFirstPassage.lean#L253)<br>[Rescaled Brownian law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/RescaledBrownianReverseFirstPassageLaw.lean#L265) | [4.1](#result-4.1), [5.1](#result-5.1), [5.2](#result-5.2) |

## Airy last passage

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-6.1"></a>6.1 · Asymptotics of centered melon values | **Formalized**<br>For every positive start parameter and every sequence of endpoint coordinates, the centered Brownian prefix last-passage values have summable limsup tail probabilities at each positive multiple of $\sqrt{k}$. The centering subtracts the terminal-coordinate term $2z_kx$.<br>[Summable prefix tails](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonLongBoundWired.lean#L15)<br>[Centering identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonLongBoundPortmanteau.lean#L18) | [6.2](#result-6.2), [6.3](#result-6.3) |
| <a name="result-6.2"></a>6.2 · Airy last passage as a fixed-rank melon limit | **Formalized**<br>At every fixed rank $k$, the actual Brownian melon prefix after subtracting $2z_kx$ converges in law to passage from $(0,k)$ to $(x,1)$ in the parabolic Airy ensemble.<br>[Actual fixed-rank prefix limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonPrefixWeakLimit.lean#L324) | [2.1](#result-2.1), [5.3](#result-5.3) |
| <a name="result-6.3"></a>6.3 · Summable error bounds for Airy last passage | **Formalized**<br>The two-sided log-corrected error estimate has summable probabilities for the actual Airy ensemble and implies the displayed upper-tail statement.<br>[Summable Airy passage error](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualPassageErrorFinal.lean#L30) | [2.5](#result-2.5), [6.4](#result-6.4), [6.5](#result-6.5), [6.6](#result-6.6), [6.7](#result-6.7), [6.8](#result-6.8), [6.9](#result-6.9) |
| <a name="result-6.4"></a>6.4 · The close-gap Airy bridge graph | **Formalized**<br>The adjacency rule connects consecutive rows in the same cell when the absolute gap at either endpoint is at most the threshold.<br>[Close-gap adjacency](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBridgeGraph.lean#L49) | — |
| <a name="result-6.5"></a>6.5 · Conditioned variance-two bridge concatenation | **Formalized**<br>The grid kernel samples variance-two bridges from the observed endpoints with conditioning within each close-gap component. The mixture concatenates the cell paths.<br>[Conditional concatenation law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBridgeGridMixture.lean#L40)<br>[Concatenated bridge mixture](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBridgeGridMixture.lean#L108) | [6.4](#result-6.4) |
| <a name="result-6.6"></a>6.6 · Total variation approximation by Airy bridges | **Formalized**<br>The total variation bound applies to the top $k$ actual Airy rows and the bridge mixture constructed from $2k$ rows under the paper’s mesh and parameter bounds.<br>[Total variation estimate](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryBridgeComparison.lean#L301) | [6.5](#result-6.5) |
| <a name="result-6.7"></a>6.7 · Incidence tails for close-gap edges | **Restricted**<br>The incidence bound at the spacing used in the Airy passage proof has a separate rigidity error. The full parameter range in Proposition 6.7 is outside this result.<br>[Rank-window incidence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryRankWindowIncidence.lean#L399)<br>[Passage-grid incidence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryGridIncidence.lean#L198) | — |
| <a name="result-6.8"></a>6.8 · Summable Brownian-scale modulus for Airy lines | **Restricted**<br>Lean proves summable oscillation bounds over the first $k$ rows and the cells of the passage grid. The source theorem bounds the full small-scale modulus of each row.<br>[Top-row cell oscillation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryTopCellModulus.lean#L570) | — |
| <a name="result-6.9"></a>6.9 · Upper and lower bounds for last passage of a sum | **Formalized**<br>Proved the deterministic upper and lower passage bounds.<br>[Passage bounds for a sum](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryLastPassageSubadditivity.lean#L67) | — |

## Path localization

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7.1"></a>7.1 · Localization and tightness of scaled melon jump times | **Formalized**<br>The Brownian melon jump estimates give compact-uniform summable localization and fixed-rank tightness.<br>[BrownianMelonJumpCompactWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonJumpCompactWired.lean)<br>[Tightness at fixed rank](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonJumpTightnessWired.lean#L48) | [6.1](#result-6.1), [2.5](#result-2.5), [4.1](#result-4.1), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-7.2"></a>7.2 · Intersection of nearby-start melon paths | **Formalized**<br>Proved the iterated limit for the nearby-start path nonintersection probability.<br>[Iterated limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonClosePathLimitWired.lean#L71) | [7.1](#result-7.1), [2.1](#result-2.1), [2.2](#result-2.2), [4.5](#result-4.5), [3.6](#result-3.6) |

## The Airy sheet

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8.1"></a>8.1 · Definition of the diagonally stationary Airy sheet | **Formalized**<br>Definition available as IsAirySheet, including one coupling for the top row and all rational differences.<br>[IsAirySheet](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L179) | — |
| <a name="result-8.2"></a>8.2 · Uniqueness of the Airy sheet law by ergodic averaging | **Formalized**<br>The Airy sheet is unique in law. The proof uses ergodic averaging to recover the additive constant from the differences.<br>[Airy sheet uniqueness and coupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L33)<br>[Law uniqueness argument](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetLawUniqueness.lean#L91) | [8.1](#result-8.1) |
| <a name="result-8.3"></a>8.3 · Airy sheet existence and quantitative Brownian LPP coupling | **Formalized**<br>One coupling carries the sheet and all Brownian environments. For every compact set the $3/2$-exponential error moment is eventually integrable and tends to one, using the centering in Theorem 1.3.<br>[Airy sheet and Brownian coupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L33)<br>[Error moment](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L228) | [8.2](#result-8.2), [8.4](#result-8.4), [8.5](#result-8.5) |
| <a name="result-8.4"></a>8.4 · Tightness and coupled limits of preliminary sheets | **Formalized**<br>The preliminary sheets with the centering of Theorem 1.3 are tight. Each convergent subsequence admits a common trajectory with its limit on which the compact exponential error moment tends to one.<br>[Tightness and coupled limits](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PreliminaryAirySheetFullTightnessCoupling.lean#L17) | [2.5](#result-2.5), [2.6](#result-2.6), [2.8](#result-2.8) |
| <a name="result-8.5"></a>8.5 · Rational Airy LPP differences in coupled sheet limits | **Formalized**<br>Proved that every preliminary Brownian sheet subsequential limit admits the Airy line coupling with the eventual rational difference identity.<br>[AirySheetActualCouplingWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualCouplingWired.lean) | [8.1](#result-8.1), [8.4](#result-8.4), [7.1](#result-7.1), [7.2](#result-7.2), [2.1](#result-2.1) |

## Sheet composition

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-9.1"></a>9.1 · Airy sheet symmetries and the quadrangle inequality | **Formalized**<br>Proved reflection and corrected terminal-shift symmetry for the actual sheet law and transferred the quadrangle inequality from the preliminary laws.<br>[HeadlineSheetSymmetriesWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineSheetSymmetriesWired.lean)<br>[Quadrangle inequality in the limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetQuadrangleLimit.lean#L179) | [8.3](#result-8.3), [3.8](#result-3.8) |
| <a name="result-9.2"></a>9.2 · Airy sheet composition and monotone extremal optimizers | **Formalized**<br>Proved the attained composition law at cube-sum scale and monotonicity of the extremal maximizers.<br>[Metric composition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L51)<br>[Monotone extreme maximizers](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualMetricLaw.lean#L140) | [8.3](#result-8.3), [9.3](#result-9.3), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-9.3"></a>9.3 · Localization of two-melon maximizing locations | **Formalized**<br>The probability that any maximizer of the finite Brownian prefix–suffix sum lies outside the prescribed window has a bound with tail exponent $3/4$. There are also bounds for the greatest cut in the normalized Brownian last-passage fields.<br>[Brownian slice localization](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianSliceLocalization.lean#L200)<br>[Greatest-cut localization](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicSeamTail.lean#L192) | [9.4](#result-9.4), [2.5](#result-2.5), [2.7](#result-2.7) |
| <a name="result-9.4"></a>9.4 · Square-root shape deficit away from the split | **Formalized**<br>The normalized square-root shape deficit and logarithmic barriers give strict separation away from the split under the displayed parameter bounds.<br>[Shape deficit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianSliceDeficit.lean#L69)<br>[Strict separation](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianSliceSeparation.lean#L95) | — |
| <a name="result-9.5"></a>9.5 · Unique maximizer of two parabolic Airy processes | **Restricted**<br>Lean proves the excess-height tail for the scaled actual Airy sheets. A stationary-path theorem with suitable tail inputs gives attainment and both the cubic location tail and the $3/2$ excess-height tail. Almost-sure uniqueness remains open here.<br>[Actual sheet excess-height tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineSheetSeamExcessWired.lean#L22)<br>[Stationary-path location and excess tails](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySeamExcessTail.lean#L520) | — |

## Landscape law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-10.1"></a>10.1 · Definition of the continuous directed landscape | **Formalized**<br>Definition available as IsDirectedLandscapeLaw. The existence and uniqueness theorem is listed in 10.9.<br>[IsDirectedLandscapeLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean#L283) | — |
| <a name="result-10.2"></a>10.2 · Symmetries of the continuous landscape law | **Restricted**<br>The centered dyadic law is invariant under dyadic time translations, spatial translations, flip, and shear. The full continuous-law symmetries, including scaling, remain outside this result.<br>[Centered dyadic symmetries](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicStationarySymmetries.lean#L549) | — |
| <a name="result-10.3"></a>10.3 · Existence and uniqueness of the dyadic landscape | **Formalized**<br>Proved existence and uniqueness of the dyadic landscape law from the Airy sheet composition law.<br>[Existence and uniqueness of the dyadic law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicLandscapeExistence.lean#L562)<br>[Metric composition law of the Airy sheet](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualMetricLaw.lean#L140) | [10.1](#result-10.1), [8.3](#result-8.3), [9.2](#result-9.2) |
| <a name="result-10.4"></a>10.4 · Spatial and temporal tails of centered dyadic increments | **Restricted**<br>The landscape proof uses spatial and temporal dyadic edge estimates on compact boxes. The shear-aligned tail for all dyadic point pairs remains outside this result.<br>[Dyadic tails on compact boxes](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicCompactEdgeTails.lean#L57)<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean) | [10.3](#result-10.3), [9.5](#result-9.5) |
| <a name="result-10.5"></a>10.5 · Compact moduli of the landscape | **Restricted**<br>The continuous extension has a nearby bound using joint four-coordinate displacement. The source gives separate spatial and temporal terms.<br>[Dyadic edge estimates](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean#L23)<br>[Joint nearby modulus](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeNearbyModulusWired.lean#L17) | [10.4](#result-10.4), [2.8](#result-2.8) |
| <a name="result-10.6"></a>10.6 · Short-duration decay of the centered landscape | **Formalized**<br>The constructed dyadic extension satisfies the bounded-box estimate with the $d^{1/3}\log^{4/3}(4b/d)$ duration factor and a $3/2$-exponential tail for the box constant.<br>[Bounded-box estimate](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeZeroDecayWired.lean#L25)<br>[Instantiation for the constructed extension](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/DL/Headline/DirectedLandscapeExistsUnique.lean#L158) | [10.5](#result-10.5) |
| <a name="result-10.7"></a>10.7 · Global parabolic bound for the landscape | **Formalized**<br>Box exhaustion gives a global parabolic bound with a single $3/2$-exponential random constant, using the bounded-box estimates proved for the constructed landscape.<br>[Global parabolic bound](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumLandscapeGlobalParabolicBound.lean#L332)<br>[Bounded-box estimate](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeZeroDecayWired.lean#L25) | [10.6](#result-10.6) |
| <a name="result-10.8"></a>10.8 · Real-time composition and compact bounds on maximizing locations | **Formalized**<br>The extension theorem proves attained composition at every real split and compact-uniform bounds on all maximizing locations using distant-seam decay. The landscape construction supplies that decay.<br>[Composition and compact bounds](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumLandscapeLawFromDyadicExtension.lean#L116)<br>[Decay for the constructed extension](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/DL/Headline/DirectedLandscapeExistsUnique.lean#L162) | [10.3](#result-10.3), [10.4](#result-10.4), [10.5](#result-10.5), [10.7](#result-10.7) |
| <a name="result-10.9"></a>10.9 · Existence and uniqueness of the directed landscape | **Formalized**<br>Proved as exists_unique_directed_landscape with scaled Airy sheet marginals, independence on disjoint slabs, and simultaneous attained composition.<br>[exists_unique_directed_landscape](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean#L67) | [10.1](#result-10.1), [10.3](#result-10.3), [10.8](#result-10.8) |

## Brownian convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-11.1"></a>11.1 · Coupled convergence of Brownian LPP fields | **Restricted**<br>Subsequential Brownian limits have attained composition and independence on disjoint time slabs. The fixed-slab theorem identifies their marginals given convergence of the preliminary sheets, which is proved separately. Full space-time convergence, a coupling for the entire sequence, and the compact $3/4$-exponential error moment remain to be assembled.<br>[Global subsequential limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean#L173)<br>[Comparison with continuous interpolants](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridContinuumUniform.lean#L443)<br>[Slab independence and composition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean#L216)<br>[Fixed-slab marginal](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumFixedSlabMarginalAssembly.lean#L104)<br>[Preliminary sheet convergence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualExistenceQuantitativeWired.lean#L28) | [8.3](#result-8.3), [9.3](#result-9.3), [10.9](#result-10.9), [11.2](#result-11.2) |
| <a name="result-11.2"></a>11.2 · Compact time-grid increment tails for rescaled LPP | **Restricted**<br>The two-time grid bound holds for fixed spatial endpoints and all sufficiently fine meshes on each compact away from the time diagonal. The strict event makes the bound valid when both time displacements are zero.<br>[Terminal-time increment tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicTimeTail.lean#L62)<br>[Two-time grid increment tail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianPublicTwoTimeTail.lean#L418) | [2.5](#result-2.5), [2.6](#result-2.6), [2.7](#result-2.7), [2.8](#result-2.8), [9.3](#result-9.3), [3.2](#result-3.2) |

## Landscape geodesics

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-12.1"></a>12.1 · Almost-sure uniqueness of directed geodesics | **Not in this snapshot**<br>The fixed-endpoint uniqueness theorem is outside the current coverage. | [9.5](#result-9.5), [12.2](#result-12.2) |
| <a name="result-12.2"></a>12.2 · Cubic-exponential tails for midpoint deviations | **Not in this snapshot**<br>The landscape midpoint deviation estimate is outside the current coverage. | — |
| <a name="result-12.3"></a>12.3 · Logarithmic two-thirds modulus of the unit geodesic | **Not in this snapshot**<br>The unit-geodesic modulus theorem is outside the current coverage. | [12.2](#result-12.2) |

## Geodesic convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-13.1"></a>13.1 · Graph convergence of geodesics under landscape convergence | **Not in this snapshot**<br>The graph-convergence theorem is outside the current coverage. | [13.2](#result-13.2), [13.3](#result-13.3) |
| <a name="result-13.2"></a>13.2 · Extremal geodesics in a proper landscape | **Not in this snapshot**<br>The extremal-geodesic theorem for proper landscapes is outside the current coverage. | — |
| <a name="result-13.3"></a>13.3 · Local upper bounds near the time diagonal | **Not in this snapshot**<br>The uniform bound for the approximating landscapes near the time diagonal is outside the current coverage. | — |
| <a name="result-13.4"></a>13.4 · Uniform convergence from inverse-smoothed graph convergence | **Not in this snapshot**<br>The inverse-smoothing result is outside the current coverage. | — |
| <a name="result-13.5"></a>13.5 · Convergence of Brownian LPP paths under a common coupling | **Not in this snapshot**<br>The common-coupling path limit is outside the current coverage. | [11.1](#result-11.1), [13.1](#result-13.1), [13.4](#result-13.4) |
