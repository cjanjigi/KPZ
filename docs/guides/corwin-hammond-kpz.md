# KPZ line ensemble

Ivan Corwin and Alan Hammond. [arXiv:1312.2600v3](https://arxiv.org/pdf/1312.2600v3)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz) · [Static dependence map](../graphs/paper-results/corwin-hammond-kpz.md) · [Coverage](../coverage/corwin-hammond-kpz.md)

For Proposition 3.4, Lean gives the exponential Brownian Gibbs law of the finite O’Connell–Yor ensemble in every positive rank with independent zero-drift Brownian inputs. On a fixed interval $[a,b]$ with $0\lt a\lt b$, any finite set of rows can be resampled together. The exterior consists of the selected rows outside $(a,b)$ and all complementary rows. Conditionally on it, the selected paths have the product law of Brownian bridges with the observed endpoints, reweighted by the exponential of minus the integrated Toda interaction of the bonds incident to the selected rows. Lean proves the normalizer is positive and identifies the conditional law as a measurable probability kernel. [Full exterior Gibbs kernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean)

For first-curve resampling, Lean also proves stochastic domination of the corresponding free bridge. The [Toda guide](oconnell-toda.md) describes the Markov and generator results used for the diffusion. [Bridge domination](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYGibbs/OcyFirstCurveDominatesFreeBridge.lean)

For Proposition 3.7, there is related common-noise $L^2$ convergence of the rescaled O’Connell–Yor kernel at each fixed strictly ordered space-time pair to the stochastic heat kernel. The paper’s proposition asks for weak convergence of the first curve as a spatial process on compact intervals. The infinite KPZ line ensemble of Theorem 2.15 and that spatial path-space convergence remain open here. [Common-noise scaling](https://github.com/cjanjigi/KPZ/blob/main/KPZHorizon/OCY/ScalingLimit.lean)
