# The directed landscape

Duncan Dauvergne, Janosch Ortmann, and Bálint Virág, *The directed landscape*, Acta Mathematica 229 (2022), 201–285. The formalization proves existence and uniqueness in law of the Airy sheet and the directed landscape, as well as metric composition of independent Airy sheets. [Paper](https://arxiv.org/abs/1812.00309v7)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape) · [Static dependence map](graphs/paper-results/directed-landscape.md) · [Paper coverage](coverage/directed-landscape.md) · [Dependency map](coverage/directed-landscape-dependencies.md) · [Continuation in another checkout](continuation.md)

## Main results

| Paper result | Lean theorem | Statement |
| --- | --- | --- |
| Theorem 1.3, Proposition 8.2, and Theorem 8.3 | [`exists_unique_airy_sheet_and_coupling`](../PathLaws/DirectedLandscape/Reading/Theorems.lean#L33) | There is a unique Airy sheet law. One coupling carries the sheet and all the Brownian row environments, with independent rows at each size. On every compact set $K$, some $a>1$ gives an eventually integrable error weight $a^{\sup_K \lvert o_n\rvert^{3/2}}$ whose expectation tends to one, where $o_n$ is the rescaled last-passage field minus the sheet. |
| §1 and Proposition 9.2 | [`exists_metric_composition`](../PathLaws/DirectedLandscape/Reading/Theorems.lean#L51) | Two independent Airy sheets at positive scales $s,t$ compose by an attained spatial maximum. The resulting sheet has scale $(s^3+t^3)^{1/3}$. The composition identity holds simultaneously for all spatial endpoints almost surely. |
| Definition 10.1 and Theorem 10.9 | [`exists_unique_directed_landscape`](../PathLaws/DirectedLandscape/Reading/Theorems.lean#L67) | There is a unique law on continuous fields over strictly ordered time pairs with scaled Airy sheet marginals, independent disjoint time slabs, and simultaneous attained metric composition. |

For a time slab of duration $d\gt 0$, the scaled sheet is $d^{1/3}\mathcal S(x/d^{2/3},y/d^{2/3})$. The landscape composes almost surely for all spatial endpoints and strictly ordered times on one event.

```math
\mathcal L(x,r;y,t)
  = \max_{z\in\mathbb R}\{\mathcal L(x,r;z,s)+\mathcal L(z,s;y,t)\},
  \qquad r<s<t.
```

The [definitions](../PathLaws/DirectedLandscape/Reading/Definitions.lean) describe the field, sheet, and Brownian coupling in the paper's coordinates. The Airy sheet condition includes diagonal stationarity and one coupling to the Airy line ensemble with the top-row identity and the eventual last-passage difference identity for all rational triples with positive first coordinate.

## Where to start in Lean

| Paper area | Implementation |
| --- | --- |
| §§2–5, finite paths and melon calculus | [Finite simplex](../PathLaws/LastPassage/FiniteSimplex.lean), [extrema](../PathLaws/LastPassage/FiniteExtrema.lean), [finite row splitting](../PathLaws/LastPassage/FiniteDisjointFamilyRowSplit.lean), [Greene endpoint identity](../PathLaws/LastPassage/PitmanGreeneEndpoint.lean), and [Brownian melon law](../PathLaws/LastPassage/BrownianMelonLaw.lean). The finite path space allows equal jump times and degenerate intervals. Both common-row and adjacent-row composition are available. |
| §§2–7, line ensemble and last passage | The [rescaled Brownian melon converges on path space](../PathLaws/LastPassage/CHActualAiryPathLimit.lean) to a strictly ordered ensemble. The [Airy passage estimate](../PathLaws/LastPassage/AiryActualPassageErrorFinal.lean) controls the two-sided error with summable probabilities. [Jump localization](../PathLaws/LastPassage/BrownianMelonJumpLimitWired.lean) and [nearby-start intersection](../PathLaws/LastPassage/BrownianMelonClosePathLimitWired.lean) feed into the sheet identification. |
| §§8–9, Airy sheet | [Subsequential identification](../PathLaws/LastPassage/AirySheetActualCouplingWired.lean) proves that a limit of the preliminary Brownian sheets satisfies the Airy sheet condition. [Existence and convergence](../PathLaws/LastPassage/AirySheetActualExistenceQuantitativeWired.lean) then use uniqueness of the sheet law. [Composition of scaled sheets](../PathLaws/LastPassage/AirySheetActualMetricLaw.lean) also proves monotonicity of the leftmost and rightmost maximizers. |
| §10, landscape | The [landscape proof](../PathLaws/Provider/DL/Headline/DirectedLandscapeExistsUnique.lean) constructs the dyadic law from the Airy sheet, uses dyadic increment bounds to extend it to continuous fields, and uses distant-seam estimates to pass attained composition to real times. Uniqueness uses the law of the Airy sheet, independence on dyadic partitions, and the determination of continuous fields by dense evaluations. |

## Where to resume

Theorem 11.1 concerns the Brownian approximation of the entire space-time field. The global subsequence and interpolant comparison give subsequential convergence with attained metric composition and slab independence. The compact unit-slab comparison connects the slab readouts to the preliminary sheets. Given convergence in law of the preliminary sheets, a fixed-slab theorem identifies each limiting slab law with the corresponding scaled sheet law. [Subsequential composition and independence](../PathLaws/LastPassage/BrownianContinuumLimitMetricComposition.lean#L216) · [Unit-slab normalization](../PathLaws/LastPassage/BrownianUnitSheetSlabNormalization.lean#L128) · [Fixed-slab marginal](../PathLaws/LastPassage/BrownianContinuumFixedSlabMarginalAssembly.lean#L104)

The full convergence to the directed landscape, the common coupling for the whole Brownian sequence, and the compact error moment with exponent $3/4$ remain to be assembled. The geodesic and geodesic-convergence results of §§12–13 are outside the covered scope. [Numbered coverage](coverage/directed-landscape.md)

- [Finite-slice coordinates and estimates](finite-slice.md) records the normalization, shared-row seam argument, and localization bounds used in the approach to §11.2.
- [Source checks](source-checks.md) records details to verify when extending the formalization.
