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
| <a name="result-1.1"></a>1.1 | **Not in this snapshot** | — |
| <a name="result-1.2"></a>1.2 | **Supporting Lean**<br>Definition available as IsAirySheet.<br>[Definitions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean) | — |
| <a name="result-1.3"></a>1.3 | **Formalized**<br>Proved as exists_unique_airy_sheet_and_coupling. The compact error moments are eventually integrable.<br>[Theorems](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean) | [8.2](#result-8.2), [8.3](#result-8.3) |
| <a name="result-1.4"></a>1.4 | **Supporting Lean**<br>Definition available as IsDirectedLandscapeLaw.<br>[Definitions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean) | — |
| <a name="result-1.5"></a>1.5 | **Restricted**<br>The four-parameter Brownian approximations have subsequential limits. The full coupling and error moment of Theorem 11.1 remain incomplete.<br>[BrownianTemporalGridGlobalLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean)<br>[BrownianTemporalGridContinuumUniform](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridContinuumUniform.lean)<br>[BrownianUnitSheetSlabNormalization](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianUnitSheetSlabNormalization.lean)<br>[BrownianContinuumFixedSlabLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumFixedSlabLimit.lean) | [11.1](#result-11.1) |
| <a name="result-1.6"></a>1.6 | **Restricted**<br>Compact dyadic edge bounds and a logarithmic modulus for nearby continuum points are available.<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean)<br>[HeadlineLandscapeNearbyModulusWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeNearbyModulusWired.lean) | — |
| <a name="result-1.7"></a>1.7 | **Not in this snapshot** | [12.1](#result-12.1), [12.3](#result-12.3) |
| <a name="result-1.8"></a>1.8 | **Not in this snapshot** | [11.1](#result-11.1), [13.5](#result-13.5) |

## Brownian melon and Airy inputs

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-2.1"></a>2.1 · Airy line ensemble convergence | **Supporting Lean**<br>Proved weak convergence of the rescaled Brownian melon to a strictly ordered law on the countable product of continuous path spaces.<br>[CHActualAiryPathLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean) | — |
| <a name="result-2.2"></a>2.2 | **Supporting Lean**<br>Proved absolute continuity of the centered top-row segments of the strictly ordered Airy limit to independent variance-two Wiener segments.<br>[AiryBrownianSliceAbsoluteContinuity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBrownianSliceAbsoluteContinuity.lean) | — |
| <a name="result-2.3"></a>2.3 | **Restricted**<br>The actual top row has a two-sided exponential tail with exponent $3/2$. The Tracy–Widom identification and sharper lower tail are outside the selected scope.<br>[AiryActualOnePointTail](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualOnePointTail.lean) | — |
| <a name="result-2.4"></a>2.4 · The centered top Airy line has Gaussian increment tails at square-root scale. | **Supporting Lean**<br>Proved Gaussian increment tails for the parabolically corrected top row at the square-root scale.<br>[HeadlineAiryGaussianIncrement](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineAiryGaussianIncrement.lean) | — |
| <a name="result-2.5"></a>2.5 · Brownian edge tails | **Supporting Lean**<br>Two-sided Brownian bulk tails at the three-halves exponent. The Lean theorem is expressed in Brownian bulk readouts.<br>[BrownianGeneralOnePointTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianGeneralOnePointTail.lean) | — |
| <a name="result-2.6"></a>2.6 | **Restricted**<br>Drift-centered strict tail estimates on Brownian bulk increments.<br>[BrownianGeneralIncrementTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianGeneralIncrementTail.lean) | — |
| <a name="result-2.7"></a>2.7 | **Supporting Lean**<br>Brownian bulk logarithmic barrier proved. Full source comparison remains to be checked.<br>[BrownianGlobalLogTimeBarrier](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianGlobalLogTimeBarrier.lean) | — |
| <a name="result-2.8"></a>2.8 | **Supporting Lean**<br>Supporting chaining estimates. Full source comparison remains to be checked.<br>[BrownianPublicLongModulusEstimates](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicLongModulusEstimates.lean) | — |

## Finite last-passage paths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-3.1"></a>3.1 · A maximizing path also maximizes between points along it. | **Supporting Lean**<br>The finite value splits at a point occupied by an optimizer.<br>[FiniteOccupiedPointComposition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteOccupiedPointComposition.lean) | — |
| <a name="result-3.2"></a>3.2 · Finite metric composition | **Formalized**<br>Certified finite composition with both row-cut conventions.<br>[LastPassageCompCommonRow](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompCommonRow.lean)<br>[LastPassageCompAdjacentRows](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/DL/FiniteComposition/LastPassageCompAdjacentRows.lean) | [3.1](#result-3.1) |
| <a name="result-3.3"></a>3.3 | **Not assessed** | [3.2](#result-3.2) |
| <a name="result-3.4"></a>3.4 · The optimizer set is closed in jump-time coordinates. | **Supporting Lean**<br>Finite attainment and compact jump tuples available.<br>[FiniteExtrema](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteExtrema.lean)<br>[FiniteSimplex](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteSimplex.lean) | — |
| <a name="result-3.5"></a>3.5 · Leftmost and rightmost maximizing paths exist. | **Supporting Lean**<br>Proved existence of the least and greatest optimizers in jump-time coordinates.<br>[FiniteExtremalGeodesics](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesics.lean) | [3.4](#result-3.4) |
| <a name="result-3.6"></a>3.6 | **Supporting Lean**<br>Proved monotonicity in the endpoints and continuity under one-sided approach in jump-time coordinates.<br>[FiniteExtremalGeodesicContinuity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicContinuity.lean) | [3.5](#result-3.5) |
| <a name="result-3.7"></a>3.7 | **Supporting Lean**<br>The rightmost and leftmost path tree theorems give coincidence between common points for ordered endpoints.<br>[FiniteExtremalGeodesicTree](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/FiniteExtremalGeodesicTree.lean) | [3.1](#result-3.1), [3.5](#result-3.5), [3.6](#result-3.6) |
| <a name="result-3.8"></a>3.8 · Ordered endpoints satisfy the LPP quadrangle inequality. | **Supporting Lean**<br>Proved the finite last-passage quadrangle inequality.<br>[AirySheetQuadrangleLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetQuadrangleLimit.lean) | — |

## Melon transform

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-4.1"></a>4.1 · Melon invariance | **Supporting Lean**<br>Finite Greene and melon invariance components. Full source comparison remains to be checked.<br>[PitmanGreeneEndpoint](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/PitmanGreeneEndpoint.lean)<br>[AdjacentPitmanManyRowMultipath](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/AdjacentPitmanManyRowMultipath.lean) | [4.2](#result-4.2), [4.3](#result-4.3), [4.4](#result-4.4) |
| <a name="result-4.2"></a>4.2 · The two-line transform preserves single-path bottom-to-top LPP. | **Not assessed** | — |
| <a name="result-4.3"></a>4.3 · Two-line preservation extends to disjoint multipaths. | **Supporting Lean**<br>Two-row multipath transform available. Full source comparison remains to be checked.<br>[AdjacentPitmanTwoRowMultipath](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/AdjacentPitmanTwoRowMultipath.lean) | [4.2](#result-4.2) |
| <a name="result-4.4"></a>4.4 · Multipath LPP splits at a level interface along ordered crossing times. | **Supporting Lean**<br>Finite disjoint-family splitting available. Full source comparison remains to be checked.<br>[FiniteDisjointFamilyRowSplit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteDisjointFamilyRowSplit.lean)<br>[FiniteDisjointFamilyVariationalSplit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/FiniteDisjointFamilyVariationalSplit.lean) | [3.2](#result-3.2) |
| <a name="result-4.5"></a>4.5 · Melonization preserves disjointness of the selected opposite extremal paths. | **Supporting Lean**<br>The finite canonical melon preserves disjointness of opposite extremal optimizers under the hypotheses in the linked declaration.<br>[PitmanExtremalDisjointness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PitmanExtremalDisjointness.lean) | [3.5](#result-3.5), [4.1](#result-4.1) |

## Reversal and multipaths

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-5.1"></a>5.1 | **Supporting Lean**<br>Supporting finite endpoint-sum identity for ordered profiles.<br>[OrderedMelonEndpointSum](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonEndpointSum.lean) | — |
| <a name="result-5.2"></a>5.2 | **Supporting Lean**<br>Supporting multipath reversal and reverse-melon identities.<br>[OrderedMelonReverseFirstPassage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonReverseFirstPassage.lean)<br>[RescaledBrownianReverseFirstPassageLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/RescaledBrownianReverseFirstPassageLaw.lean) | [4.1](#result-4.1) |
| <a name="result-5.3"></a>5.3 | **Supporting Lean**<br>Proved the finite reverse-melon first-passage formula and the rescaled Brownian law.<br>[OrderedMelonReverseFirstPassage](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/OrderedMelonReverseFirstPassage.lean)<br>[RescaledBrownianReverseFirstPassageLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/RescaledBrownianReverseFirstPassageLaw.lean) | [4.1](#result-4.1), [5.1](#result-5.1), [5.2](#result-5.2) |

## Airy last passage

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-6.1"></a>6.1 | **Not assessed** | [6.2](#result-6.2), [6.3](#result-6.3) |
| <a name="result-6.2"></a>6.2 | **Restricted**<br>The fixed-rank readout convergence theorem uses convergence of the top melon rows and the stated symmetry laws of the limit.<br>[AiryBackwardReadoutLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBackwardReadoutLimit.lean) | [2.1](#result-2.1), [5.3](#result-5.3) |
| <a name="result-6.3"></a>6.3 · Airy last-passage asymptotics | **Supporting Lean**<br>Proved a two-sided log-corrected error estimate with summable probabilities for the actual Airy ensemble.<br>[AiryActualPassageErrorFinal](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryActualPassageErrorFinal.lean) | [2.5](#result-2.5), [6.4](#result-6.4), [6.5](#result-6.5), [6.6](#result-6.6), [6.7](#result-6.7), [6.8](#result-6.8), [6.9](#result-6.9) |
| <a name="result-6.4"></a>6.4 · Connects adjacent lines when a grid endpoint gap is below the threshold. | **Supporting Lean**<br>The close-gap adjacency and incidence events are defined on the observed grid.<br>[AiryBridgeGraph](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryBridgeGraph.lean) | — |
| <a name="result-6.5"></a>6.5 | **Supporting Lean**<br>The splice kernel and its conditioned cell laws implement the grid bridge construction used in the proof.<br>[DVBridgeSpliceKernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVBridgeSpliceKernel.lean)<br>[DVBridgeSpliceSuffixLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVBridgeSpliceSuffixLaw.lean) | [6.4](#result-6.4) |
| <a name="result-6.6"></a>6.6 | **Supporting Lean**<br>Proved a total-variation estimate for the actual top Airy slab and the grid bridge mixture under the stated mesh and parameter bounds.<br>[DVAiryBridgeComparison](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryBridgeComparison.lean) | [6.5](#result-6.5) |
| <a name="result-6.7"></a>6.7 | **Restricted**<br>An incidence tail bound for the grid used in the passage estimate is available.<br>[DVAiryGridIncidence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryGridIncidence.lean) | — |
| <a name="result-6.8"></a>6.8 | **Restricted**<br>The top-row cell oscillation events used for the passage estimate are summable.<br>[DVAiryTopCellModulus](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/DVAiryTopCellModulus.lean) | — |
| <a name="result-6.9"></a>6.9 | **Supporting Lean**<br>Proved the deterministic upper and lower passage bounds.<br>[AiryLastPassageSubadditivity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryLastPassageSubadditivity.lean) | — |

## Path localization

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-7.1"></a>7.1 · Jump localization | **Supporting Lean**<br>The Brownian melon jump estimates give compact-uniform summable localization and fixed-rank tightness.<br>[BrownianMelonJumpCompactWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonJumpCompactWired.lean)<br>[BrownianMelonJumpTightnessWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonJumpTightnessWired.lean) | [6.1](#result-6.1), [2.5](#result-2.5), [4.1](#result-4.1), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-7.2"></a>7.2 · Path intersection | **Supporting Lean**<br>Proved the iterated limit for the nearby-start path nonintersection probability.<br>[BrownianMelonClosePathLimitWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianMelonClosePathLimitWired.lean) | [7.1](#result-7.1), [2.1](#result-2.1), [2.2](#result-2.2), [4.5](#result-4.5), [3.6](#result-3.6) |

## The Airy sheet

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-8.1"></a>8.1 | **Supporting Lean**<br>Definition available as IsAirySheet, including one coupling for the top row and all rational differences.<br>[Definitions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean) | — |
| <a name="result-8.2"></a>8.2 · Uniqueness of the Airy sheet | **Formalized**<br>Proved uniqueness for sheets coupled to the prescribed Airy line law, using ergodicity of the top row to determine the additive constant.<br>[AirySheetLawUniqueness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetLawUniqueness.lean) | [8.1](#result-8.1) |
| <a name="result-8.3"></a>8.3 · Existence of the Airy sheet | **Formalized**<br>Proved existence and the compact exponential error moment under a common Brownian coupling, with eventual integrability.<br>[Theorems](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean)<br>[AirySheetActualExistenceQuantitativeWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualExistenceQuantitativeWired.lean) | [8.2](#result-8.2), [8.4](#result-8.4), [8.5](#result-8.5) |
| <a name="result-8.4"></a>8.4 · Tightness of sheet approximations | **Supporting Lean**<br>Proved tightness of the preliminary sheet laws and a compact exponential moment limit on a common trajectory for every convergent subsequence.<br>[PreliminaryAirySheetFullTightnessCoupling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/PreliminaryAirySheetFullTightnessCoupling.lean) | [2.5](#result-2.5), [2.6](#result-2.6), [2.8](#result-2.8) |
| <a name="result-8.5"></a>8.5 · Airy difference identity | **Supporting Lean**<br>Proved that every preliminary Brownian sheet subsequential limit admits the Airy line coupling with the eventual rational difference identity.<br>[AirySheetActualCouplingWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualCouplingWired.lean) | [8.1](#result-8.1), [8.4](#result-8.4), [7.1](#result-7.1), [7.2](#result-7.2), [2.1](#result-2.1) |

## Sheet composition

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-9.1"></a>9.1 | **Supporting Lean**<br>Proved reflection and corrected terminal-shift symmetry for the actual sheet law and transferred the quadrangle inequality from the preliminary laws.<br>[HeadlineSheetSymmetriesWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineSheetSymmetriesWired.lean)<br>[AirySheetQuadrangleLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetQuadrangleLimit.lean) | [8.3](#result-8.3), [3.8](#result-3.8) |
| <a name="result-9.2"></a>9.2 · Composition of Airy sheets | **Formalized**<br>Proved the attained composition law at cube-sum scale and monotonicity of the extremal maximizers.<br>[Theorems](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean)<br>[AirySheetActualMetricLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualMetricLaw.lean) | [8.3](#result-8.3), [9.3](#result-9.3), [3.2](#result-3.2), [3.6](#result-3.6) |
| <a name="result-9.3"></a>9.3 | **Supporting Lean**<br>Supporting finite Brownian seam localization.<br>[BrownianSliceLocalization](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianSliceLocalization.lean)<br>[BrownianPublicSeamTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicSeamTail.lean) | [9.4](#result-9.4), [2.5](#result-2.5), [2.7](#result-2.7) |
| <a name="result-9.4"></a>9.4 | **Supporting Lean**<br>Supporting deterministic square-root deficit estimate.<br>[BrownianSliceDeficit](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianSliceDeficit.lean)<br>[BrownianSliceSeparation](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianSliceSeparation.lean) | — |
| <a name="result-9.5"></a>9.5 | **Restricted**<br>An excess-height tail for the sum of the scaled top Airy rows is available.<br>[HeadlineSheetSeamExcessWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineSheetSeamExcessWired.lean) | — |

## Landscape law

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-10.1"></a>10.1 · Definition of the directed landscape | **Supporting Lean**<br>Definition available as IsDirectedLandscapeLaw. The existence and uniqueness theorem is listed in 10.9.<br>[Definitions](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Definitions.lean) | — |
| <a name="result-10.2"></a>10.2 · Uniqueness gives translation, flip, shear and scaling symmetries. | **Restricted**<br>The centered dyadic law is invariant under time and space translations, flip, and shear. This result treats the dyadic restriction.<br>[ContinuumDyadicStationarySymmetries](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicStationarySymmetries.lean) | — |
| <a name="result-10.3"></a>10.3 · Dyadic landscape | **Supporting Lean**<br>Proved existence and uniqueness of the dyadic landscape law from the Airy sheet composition law.<br>[ContinuumDyadicLandscapeExistence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicLandscapeExistence.lean)<br>[AirySheetActualMetricLaw](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AirySheetActualMetricLaw.lean) | [10.1](#result-10.1), [8.3](#result-8.3), [9.2](#result-9.2) |
| <a name="result-10.4"></a>10.4 | **Restricted**<br>The landscape proof uses spatial and temporal edge tails for the dyadic law on compact boxes.<br>[ContinuumDyadicCompactEdgeTails](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicCompactEdgeTails.lean)<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean) | [10.3](#result-10.3), [9.5](#result-9.5) |
| <a name="result-10.5"></a>10.5 · Compact moduli have logarithmic corrections and controlled random constants. | **Restricted**<br>The dyadic edge controls give a nearby log-corrected modulus for the continuous extension.<br>[HeadlineDyadicEdgeLawWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineDyadicEdgeLawWired.lean)<br>[HeadlineLandscapeNearbyModulusWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeNearbyModulusWired.lean) | [10.4](#result-10.4), [2.8](#result-2.8) |
| <a name="result-10.6"></a>10.6 · The centered landscape decays uniformly at short durations on bounded sets. | **Supporting Lean**<br>Proved short-duration decay of the centered field on bounded sets for the constructed extension from the dyadic law and its edge bounds.<br>[HeadlineLandscapeZeroDecayWired](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeZeroDecayWired.lean) | [10.5](#result-10.5) |
| <a name="result-10.7"></a>10.7 · A box exhaustion gives a global bound on the centered landscape. | **Supporting Lean**<br>A global parabolic bound follows from the centered estimates on a box exhaustion. The distant-seam consequence is used in the landscape proof.<br>[ContinuumLandscapeGlobalParabolicBound](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumLandscapeGlobalParabolicBound.lean)<br>[HeadlineLandscapeDistantSeam](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/HeadlineLandscapeDistantSeam.lean) | [10.6](#result-10.6) |
| <a name="result-10.8"></a>10.8 · All-time metric composition | **Supporting Lean**<br>Proved real-time attained composition and compact-uniform bounds on all maximizing locations for the dyadic extension, using distant-seam decay.<br>[ContinuumLandscapeLawFromDyadicExtension](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumLandscapeLawFromDyadicExtension.lean)<br>[ContinuumDyadicOffGridMetric](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/ContinuumDyadicOffGridMetric.lean) | [10.3](#result-10.3), [10.4](#result-10.4), [10.5](#result-10.5), [10.7](#result-10.7) |
| <a name="result-10.9"></a>10.9 · Existence and uniqueness of the landscape | **Formalized**<br>Proved as exists_unique_directed_landscape with scaled Airy sheet marginals, independence on disjoint slabs, and simultaneous attained composition.<br>[Theorems](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/DirectedLandscape/Reading/Theorems.lean) | [10.1](#result-10.1), [10.3](#result-10.3), [10.8](#result-10.8) |

## Brownian convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-11.1"></a>11.1 · Brownian LPP convergence | **Restricted**<br>Global subsequential convergence, the compact unit-slab comparison and a fixed-slab identification lemma are available. Full space-time convergence to the landscape and a common coupling with the compact $3/4$-exponential error moment remain incomplete.<br>[BrownianTemporalGridGlobalLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridGlobalLimit.lean)<br>[BrownianTemporalGridContinuumUniform](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianTemporalGridContinuumUniform.lean)<br>[BrownianUnitSheetSlabNormalization](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianUnitSheetSlabNormalization.lean)<br>[BrownianContinuumFixedSlabLimit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumFixedSlabLimit.lean)<br>[Fixed-slab marginal](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianContinuumFixedSlabMarginalAssembly.lean#L104) | [8.3](#result-8.3), [9.3](#result-9.3), [10.9](#result-10.9), [11.2](#result-11.2) |
| <a name="result-11.2"></a>11.2 · Grid time-increment bound | **Supporting Lean**<br>Finite-grid estimates available. The formal route uses the eventual domain and strict event described in the guide.<br>[BrownianPublicTimeTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicTimeTail.lean)<br>[BrownianPublicTwoTimeTail](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/LastPassage/BrownianPublicTwoTimeTail.lean) | [2.5](#result-2.5), [2.6](#result-2.6), [2.7](#result-2.7), [2.8](#result-2.8), [9.3](#result-9.3), [3.2](#result-3.2) |

## Landscape geodesics

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-12.1"></a>12.1 · Each fixed pair has an almost-sure unique directed geodesic. | **Not in this snapshot** | [9.5](#result-9.5), [12.2](#result-12.2) |
| <a name="result-12.2"></a>12.2 | **Not in this snapshot** | — |
| <a name="result-12.3"></a>12.3 | **Not in this snapshot** | [12.2](#result-12.2) |

## Geodesic convergence

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-13.1"></a>13.1 | **Not in this snapshot** | [13.2](#result-13.2), [13.3](#result-13.3) |
| <a name="result-13.2"></a>13.2 | **Not in this snapshot** | — |
| <a name="result-13.3"></a>13.3 | **Not in this snapshot** | — |
| <a name="result-13.4"></a>13.4 | **Not in this snapshot** | — |
| <a name="result-13.5"></a>13.5 | **Not in this snapshot** | [11.1](#result-11.1), [13.1](#result-13.1), [13.4](#result-13.4) |
