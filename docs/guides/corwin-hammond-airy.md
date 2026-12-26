# Brownian Gibbs property for Airy line ensembles

Ivan Corwin and Alan Hammond. [arXiv:1108.2291v2](https://arxiv.org/html/1108.2291v2)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy) · [Static dependence map](../graphs/paper-results/corwin-hammond-airy.md) · [Coverage](../coverage/corwin-hammond-airy.md)

Theorem 3.1 constructs the parabolic Airy line ensemble by edge scaling nonintersecting Brownian bridges. Lean proves the corresponding path limit and Gibbs property for the Brownian melon sequence in the Dauvergne–Ortmann–Virág normalization. See the [source paper](https://arxiv.org/html/1108.2291v2) and the [coverage table](../coverage/corwin-hammond-airy.md) for the bridge-to-motion correspondence.

For each rank, Lean rescales the Brownian melon rows on the real line and pads the remaining rows with zero. The laws converge weakly on the space of countably many continuous paths, with the product of the compact-open topologies. The limiting rows are strictly decreasing in their index at every time on one full event, and their finite row-time distributions are the limits of the rectangular observation laws. [Strictly ordered path limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHActualAiryPathLimit.lean) · [Finite-grid limit](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianAiryOrderedGridWeakLimit.lean)

For any fixed interval and any finite consecutive block, Lean identifies the conditional law given the full exterior. It is the product of variance-two bridges with the observed endpoints, conditioned on strict ordering and avoidance of the neighboring curves. There is a lower wall for every block and an upper wall for blocks below the first row. The Gibbs declaration takes weak convergence and strict order as hypotheses, both supplied by the path-limit declaration for these same laws. [Top-block Gibbs law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonLimitGibbs.lean) · [All-block Gibbs law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/CHMelonInteriorBlockGibbs.lean)

The fixed-rank nonintersecting bridge laws also converge as equally spaced endpoints coalesce. The finite-block scaling transfer takes convergence of the edge-scaled Dyson bridge laws as an input. [Fixed-rank coalescence](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianCoalescedBridgeWeakLimit.lean) · [Bridge-to-motion scaling](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/LastPassage/BrownianBridgeEdgeLawTransfer.lean)
