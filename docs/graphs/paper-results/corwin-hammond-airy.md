# Dependence map for Brownian Gibbs property for Airy line ensembles

[Formalization guide](../../guides/corwin-hammond-airy.md) · [Coverage table](../../coverage/corwin-hammond-airy.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy)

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
| <a name="result-definition-2.13"></a>Definition 2.13 · Finite Dyson bridge ensemble and edge scaling | **Supporting Lean**<br>Normalized ordered bridge laws, fixed-rank weak convergence as equally spaced endpoints coalesce, and the bridge-to-motion scaling adapter.<br>[Ordered bridge law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianOrderedBridgeLaw.lean)<br>[Coalescence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean)<br>[Scaling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean) | — |

## Airy ensemble construction

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-3.1"></a>Theorem 3.1 · Airy line ensemble as an edge limit with the Brownian Gibbs property | **Restricted**<br>The Brownian melon laws in the Dauvergne–Ortmann–Virág normalization have a strictly ordered path limit with the Brownian Gibbs property. The bridge-to-motion adapter preserves a supplied weak limit of finite-block profile laws. The literal edge-scaled Dyson-bridge construction remains unassembled.<br>[PathLaws.DL.rescaledMelon_actual_ordered_padded_path_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean)<br>[PathLaws.DL.melon_limit_block_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean)<br>[Bridge-to-motion scaling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean#L167) | [Definition 2.13](#result-definition-2.13), [Theorem 3.8](#result-theorem-3.8) |
| <a name="result-proposition-3.6"></a>Proposition 3.6 · Weak convergence and nonintersection of the limiting ensemble | **Restricted**<br>For the zero-padded, rescaled Brownian melon laws, weak convergence and simultaneous strict ordering hold on the full countable path space. This establishes the limit in the Brownian melon normalization.<br>[PathLaws.DL.rescaledMelon_actual_padded_path_tightness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean)<br>[PathLaws.DL.rescaledMelon_actual_ordered_padded_path_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean) | — |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Brownian Gibbs property of the limiting ensemble | **Restricted**<br>The exterior Gibbs law is proved on each fixed interval for finite consecutive blocks of the Brownian melon limit. Weak convergence and strict order for those laws are supplied by the path-limit theorem.<br>[PathLaws.DL.melon_limit_topBlock_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonLimitGibbs.lean)<br>[PathLaws.DL.melon_limit_block_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean) | [Proposition 3.6](#result-proposition-3.6) |
| <a name="result-theorem-3.8"></a>Theorem 3.8 · Construction of a limiting line ensemble | **Supporting Lean**<br>The general weak-limit theorem uses tightness for each row on compact windows and convergence of all finite joint row-time observations. Strict order and Gibbs resampling are available above for the Brownian melon sequence.<br>[PathLaws.DL.lineEnsemble_weak_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryLinePathLimitAssembly.lean) | [Proposition 3.6](#result-proposition-3.6), [Proposition 3.7](#result-proposition-3.7) |
| <a name="result-proposition-3.12"></a>Proposition 3.12 · Airy finite-dimensional distributions | **Supporting Lean**<br>The rescaled Brownian melon grid laws converge jointly for every fixed finite rectangle of row-time observations. The proof uses rank tails and convergence of lower-rectangle probabilities.<br>[PathLaws.DL.ordered_grid_weak_limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianAiryOrderedGridWeakLimit.lean) | — |
