# KPZ line ensemble

Ivan Corwin and Alan Hammond. [arXiv:1312.2600v3](https://arxiv.org/abs/1312.2600v3)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz)**, where this introduction is shown as well.

## The paper

For each $t>0$, the KPZ line ensemble $\mathcal H^t=(\mathcal H_n^t)_{n\ge1}$ is a sequence of continuous curves whose first curve $\mathcal H_1^t$ has the narrow-wedge KPZ height law at time $t$. The finite O’Connell–Yor polymer ensemble provides approximating curves. Its finite-rank resampling law is the exponential Brownian Gibbs property: conditional on the exterior, selected rows on an interval are Brownian bridges tilted by the Toda interaction across adjacent rows. The resulting infinite ensemble supports regularity and fluctuation estimates for the KPZ equation and polymer endpoints.

## Main results

- [Proposition 3.2](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz&result=proposition-3.2&view=reading). The O’Connell–Yor ensemble is a diffusion of Toda type, and its first curve is the logarithm of the polymer partition function.
- [Proposition 3.4](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz&result=proposition-3.4&view=reading). Given the exterior, any finite set of its curves on an interval is distributed as Brownian bridges, tilted by the Toda interaction with the adjacent curves.
- [Proposition 3.7](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz&result=proposition-3.7&view=reading). Convergence of the rescaled polymer to the stochastic heat kernel at fixed endpoints, in $L^2$ for a common noise.

## Scope

Lean treats the ensemble defined by the path transform. The paper defines all curves by ratios of partition functions of disjoint paths, and the identification of the two beyond the first curve remains open. Convergence as a process in space (Proposition 3.7) and the infinite ensemble (Theorem 2.15) are not formalized.
