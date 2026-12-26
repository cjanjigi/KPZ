# Dependence map for Brownian Gibbs property for Airy line ensembles

[Formalization guide](../../guides/corwin-hammond-airy.md) · [Coverage table](../../coverage/corwin-hammond-airy.md) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["Brownian Gibbs and Dyson bridge setup"]
    S1["Airy ensemble construction"]
    S0 --> S1
```

## Brownian Gibbs and Dyson bridge setup

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-definition-2.13"></a>Definition 2.13 · Finite Dyson bridge ensemble and edge scaling | Supporting Lean<br>[Ordered bridge law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianOrderedBridgeLaw.lean)<br>[Coalescence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean)<br>[Scaling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean) | — |

## Airy ensemble construction

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-3.1"></a>Theorem 3.1 · Airy edge limit and Brownian Gibbs property | Supporting Lean<br>[PathLaws.DL.rescaledMelon_actual_ordered_padded_path_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean)<br>[PathLaws.DL.melon_limit_block_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean)<br>[Bridge-to-motion scaling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean) | [Definition 2.13](#result-definition-2.13), [Theorem 3.8](#result-theorem-3.8) |
| <a name="result-proposition-3.6"></a>Proposition 3.6 · Weak convergence and nonintersection of the limiting ensemble | Supporting Lean<br>[PathLaws.DL.rescaledMelon_actual_padded_path_tightness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean)<br>[PathLaws.DL.rescaledMelon_actual_ordered_padded_path_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean) | — |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Brownian Gibbs property of the limiting ensemble | Supporting Lean<br>[PathLaws.DL.melon_limit_topBlock_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonLimitGibbs.lean)<br>[PathLaws.DL.melon_limit_block_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean) | [Proposition 3.6](#result-proposition-3.6) |
| <a name="result-theorem-3.8"></a>Theorem 3.8 · General limiting line ensemble construction | Supporting Lean<br>[PathLaws.DL.lineEnsemble_weak_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryLinePathLimitAssembly.lean) | [Proposition 3.6](#result-proposition-3.6), [Proposition 3.7](#result-proposition-3.7) |
| <a name="result-proposition-3.12"></a>Proposition 3.12 · Airy finite-dimensional convergence | Supporting Lean<br>[PathLaws.DL.ordered_grid_weak_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianAiryOrderedGridWeakLimit.lean) | — |
