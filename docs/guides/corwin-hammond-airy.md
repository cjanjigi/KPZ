# Brownian Gibbs property for Airy line ensembles

Ivan Corwin and Alan Hammond. [arXiv:1108.2291v2](https://arxiv.org/abs/1108.2291v2)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy)**, where this introduction is shown as well.

## The paper

In Corwin and Hammond’s notation, $\mathcal A=(\mathcal A_i)_{i\ge1}$ is the spatially stationary Airy line ensemble. The paper constructs the parabolically shifted ensemble $\mathcal L_i(x)=2^{-1/2}(\mathcal A_i(x)-x^2)$ from edge-scaled Dyson bridges. The curves are continuous and strictly ordered. The Brownian Gibbs property of $\mathcal L$ says that, given the exterior, a finite consecutive block on an interval has the law of independent standard Brownian bridges conditioned to stay ordered and between the neighboring curves. In the Dauvergne–Ortmann–Virág convention the parabolic curves are $\sqrt{2}\mathcal L_i$ and the resampling bridges have variance rate two.

## Main results

- [Theorem 3.1](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy&result=theorem-3.1&view=reading). Weak convergence of the rescaled Brownian melon to a strictly ordered ensemble with the Brownian Gibbs property.
- [Proposition 3.7](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy&result=proposition-3.7&view=reading). Given the exterior, each finite block of consecutive curves is distributed as Brownian bridges conditioned to stay ordered and between their neighbours.
- [Definition 2.13](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-airy&result=definition-2.13&view=reading). Nonintersecting Brownian bridges whose endpoints coalesce, at a fixed rank.

## Scope

Lean proves these results for the Brownian melon in the normalization of Dauvergne, Ortmann and Virág, with the missing curves set to zero. The paper starts from Dyson bridges scaled at the edge, and the convergence of these remains open. Propositions 3.6 and 3.7 are stated in the paper for general sequences.
