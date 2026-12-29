# KPZ line ensemble

Ivan Corwin and Alan Hammond. [arXiv:1312.2600v3](https://arxiv.org/pdf/1312.2600v3)

**[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz)** · [Static dependence map](../graphs/paper-results/corwin-hammond-kpz.md) · [Coverage](../coverage/corwin-hammond-kpz.md)

## Paper in brief

For each $t>0$, the KPZ line ensemble $\mathcal H^t=(\mathcal H_n^t)_{n\ge1}$ is a sequence of continuous curves whose first curve $\mathcal H_1^t$ has the narrow-wedge KPZ height law at time $t$. The finite O’Connell–Yor polymer ensemble provides approximating curves. Its finite-rank resampling law is the exponential Brownian Gibbs property: conditional on the exterior, selected rows on an interval are Brownian bridges tilted by the Toda interaction across adjacent rows. The resulting infinite ensemble supports regularity and fluctuation estimates for the KPZ equation and polymer endpoints.

In the [common notation](../notation.md), the narrow-wedge height is $h(t,y\mid 0,0)=\log Z(t,y\mid 0,0)$ at unit noise coefficient. Lean proves the finite O’Connell–Yor **path transform** Gibbs law for arbitrary finite row sets at positive times and identifies the first transformed row with the log partition function. The paper defines all rows through ratios of disjoint-path partition functions. Their identification with the full transform, the compact spatial path limit in Proposition 3.7 and the infinite ensemble in Theorem 2.15 remain open in Lean. The fixed-endpoint $L^2$ kernel limit is proved. [Finite-ensemble Gibbs kernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean) · [Fixed-endpoint kernel limit](https://github.com/cjanjigi/KPZ/blob/main/KPZHorizon/OCY/ScalingLimit.lean)

For Proposition 3.4, the finite O’Connell–Yor path-transform ensemble in Lean has the exponential Brownian Gibbs property at every positive rank when driven by independent standard Brownian motions. Fix $0<a<b$ and any finite set of rows. Given the exterior data—the selected rows outside $(a,b)$ and all unselected rows—the selected paths on $[a,b]$ have the product Brownian bridge law with their observed endpoints, tilted by the exponential of minus the integrated Toda interaction along bonds incident to the selected rows. The partition function is strictly positive, so this conditional law defines a probability kernel. [Full exterior Gibbs kernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean)

For first-curve resampling, the conditional law is stochastically dominated by the corresponding free bridge. The [Toda guide](oconnell-toda.md) describes the Markov and generator results used for the diffusion. [Bridge domination](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYGibbs/OcyFirstCurveDominatesFreeBridge.lean)

For Proposition 3.7, there is related common-noise $L^2$ convergence of the rescaled O’Connell–Yor kernel at each fixed strictly ordered space-time pair to the stochastic heat kernel. The paper’s proposition asks for weak convergence of the first curve as a spatial process on compact intervals. The infinite KPZ line ensemble of Theorem 2.15 and that spatial path-space convergence remain open here. [Common-noise scaling](https://github.com/cjanjigi/KPZ/blob/main/KPZHorizon/OCY/ScalingLimit.lean)
