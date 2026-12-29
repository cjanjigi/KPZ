# Dependence map for Brownian Gibbs property for Airy line ensembles

[Paper summary](../../guides/corwin-hammond-airy.md) · [Coverage table](../../coverage/corwin-hammond-airy.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy)**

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
| <a name="result-definition-2.13"></a>Definition 2.13 · Finite Dyson bridge ensemble and edge scaling | **Restricted**<br>The finite coalesced bridge law is constructed on an interval of any positive length. The ordered bridge laws with equally spaced pins at both ends converge weakly to it. Lean proves the identity relating the Brownian bridge and Brownian motion time scales for finite blocks.<br>[Ordered bridge kernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianOrderedBridgeLaw.lean#L61)<br>[Coalesced law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianCoalescedBridgePath.lean#L344)<br>[Weak endpoint limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean#L83)<br>[Finite-block edge-clock identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean#L191) | — |

## Airy ensemble construction

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-3.1"></a>Theorem 3.1 · Airy line ensemble as an edge limit with the Brownian Gibbs property | **Restricted**<br>The rescaled Brownian melon laws in the Dauvergne–Ortmann–Virág normalization converge to a strictly ordered ensemble with the variance-two Brownian Gibbs property. The change of time preserves weak convergence of finite-block path laws. Convergence of the paper’s edge-scaled Dyson bridge laws remains unproved.<br>[Actual melon path limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean#L343)<br>[Full exterior Gibbs law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean#L426)<br>[Weak-limit transfer](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean#L167) | [Definition 2.13](#result-definition-2.13), [Proposition 3.6](#result-proposition-3.6), [Theorem 3.8](#result-theorem-3.8), [Proposition 3.12](#result-proposition-3.12) |
| <a name="result-proposition-3.6"></a>Proposition 3.6 · Weak convergence and nonintersection of the limiting ensemble | **Restricted**<br>The proposition treats general sequences under its finite-window hypotheses. Lean proves weak convergence and simultaneous strict ordering for the padded, rescaled Brownian melon sequence on the countable path space.<br>[Path tightness](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean#L204)<br>[Actual melon path limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean#L343) | — |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Brownian Gibbs property of the limiting ensemble | **Restricted**<br>The Brownian melon limit has the full exterior Gibbs law for each finite consecutive block on each fixed interval. The path-limit theorem supplies weak convergence and strict ordering for this application.<br>[Top-block Gibbs law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonLimitGibbs.lean#L272)<br>[All-block Gibbs law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean#L426) | [Proposition 3.6](#result-proposition-3.6) |
| <a name="result-theorem-3.8"></a>Theorem 3.8 · Construction of a limiting line ensemble | **Supporting Lean**<br>Compact-window row tightness and convergence of all finite joint evaluations give a unique weak limit with those evaluations. Strict ordering and resampling are proved separately for the Brownian melon sequence.<br>[General weak-limit theorem](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/AiryLinePathLimitAssembly.lean#L80) | [Proposition 3.6](#result-proposition-3.6), [Proposition 3.7](#result-proposition-3.7) |
| <a name="result-proposition-3.12"></a>Proposition 3.12 · Verification of the convergence hypotheses for Dyson bridge ensembles | **Supporting Lean**<br>The rescaled Brownian melon grid laws converge jointly at finite row-time rectangles. This proves the finite-dimensional convergence component in the melon setting.<br>[Ordered grid weak limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianAiryOrderedGridWeakLimit.lean#L135) | — |
