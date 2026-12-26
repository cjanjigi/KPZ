# Directed polymers and the quantum Toda lattice

Neil O’Connell. *The Annals of Probability* **40** (2012), 437–458. [Published paper](https://doi.org/10.1214/10-AOP632)

[Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda) · [Static dependence map](../graphs/paper-results/oconnell-toda.md) · [Paper coverage](../coverage/oconnell-toda.md)

## The zero-drift Markov theorem

Theorem 3.1(1) identifies the image of Brownian motion under O’Connell’s path transform as a Markov diffusion. Lean proves the **zero-drift case in every finite rank**. It gives a smooth positive Whittaker function $\psi_0$ and a conservative transition semigroup. At each fixed positive time, the transition law is conditional on the entire past of the transformed process. The generator on smooth compactly supported test functions is $\tfrac12\Delta+\nabla\log\psi_0\cdot\nabla$. [`ocy_toda_markov`](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean#L20)

## The entrance density and polymer partition function

Theorem 3.1(4) gives the one-time entrance density of the transformed process. In the zero-drift case at time $t>0$, Lean identifies this density as $\psi_0(x)\vartheta_t(x)$, where $\vartheta_t$ is the Whittaker integral against the Gaussian weight and Sklyanin measure in spectral variables. The proof uses Whittaker Plancherel to match the finite-start spectral formula to the entrance limit through compactly supported tests. The Lean statement uses sign-reversed Brownian input, which has the same law by Brownian symmetry. [`ocy_zero_drift_spectral_law`](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean) · [Density definition](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntranceDefs.lean)

With the input rows reversed, the first transformed coordinate is the logarithm of the positive unit-temperature semi-discrete polymer partition function. The path identity, Markov theorem, and entrance density give the components of Corollary 4.1 in separate Lean declarations. [`ocy_first_curve_eq_log_zSd`](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L19)

## Whittaker Plancherel

In each finite rank, Lean constructs the unique complex-linear Whittaker isometry from spatial $L^2$ with Lebesgue measure into spectral $L^2$ with Sklyanin measure. Its range consists exactly of the classes that are invariant almost everywhere under permutations of the spectral coordinates. The transform agrees almost everywhere with the Gauss–Givental integral formula whenever that integral is absolutely convergent at every spectral parameter. [`existsUnique_whittaker_plancherel`](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Whittaker/ForwardRange.lean) · [Kozlowski’s Toda transform paper](https://arxiv.org/abs/1306.4967)

## Fredholm formulas for the polymer

Lean proves the zero-drift case of Borodin–Corwin–Ferrari’s Theorem 1.17 for positive time and positive real Laplace parameter, with a fixed choice of contours. The proof uses the finite-rank $q$-Whittaker Fredholm formula and its limit as $q$ tends to $1$. The unperturbed determinant limit in their Theorem 3.3(a) is also formalized for positive real parameters. It takes the rescaled semi-discrete determinant to the weighted Airy determinant on the positive half-line. [`ocy_laplace_fredholm`](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/OcyLaplaceFredholm.lean) · [`bcf_ocy_fredholm_limit`](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/OcyFredholmLimit.lean) · [Borodin–Corwin–Ferrari](https://arxiv.org/abs/1204.1024)

## Where to continue

The nonzero-drift cases of Theorem 3.1 remain open in Lean. The conditional triangle law given the full history has a finite-start version. The Whittaker ratio is available for the characteristic function of the row increments under the normalized triangular law. Identifying these as the conditional laws for the Brownian entrance process in Theorem 3.1(2)–(3) remains open, as does the shifted multiple contour integral in Corollary 4.2. [Finite-start triangle law](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/TodaSpectralEntrance.lean) · [Entrance Markov law](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaEntranceCompactMarkov.lean) · [Intertwining](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Polymer/OCY/TodaIntertwining.lean)

The related top-curve Gibbs result was developed for the first-curve case of [Corwin–Hammond’s KPZ line ensemble](corwin-hammond-kpz.md). It identifies a conditional path law on a compact interval by an exponential tilt of a Brownian bridge. [`ocy_top_curve_gibbs`](https://github.com/cjanjigi/KPZ/blob/83ea99685e3882836ca01efc9af37edb7784da4f/PathLaws/Frozen/KM/OCYGibbs/OcyTopCurveGibbs.lean)
