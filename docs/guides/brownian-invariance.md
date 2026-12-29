# Integration by parts and invariant measure for KPZ

Yu Gu and Jeremy Quastel. [arXiv:2409.08465v2](https://arxiv.org/abs/2409.08465v2)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance)**, where this introduction is shown as well.

## The paper

The Cole–Hopf height of a positive stochastic heat equation solution $Z$ is $h=\log Z$. In Gu and Quastel’s notation $u=\partial_x h$ is its spatial derivative, interpreted as a distribution, and evolves by the stochastic Burgers equation. The driving noise is white in space and time. The invariant law is spatial white noise for the slope at a fixed time. A two-sided Brownian profile $B(x)+\lambda x$, considered modulo additive constants in height, has spatial derivative equal in law to white noise with drift $\lambda$.

The paper gives a direct Gaussian integration-by-parts proof of invariance. Smoothing the noises produces two terms, one from the forcing and one from the initial slope. Their cancellation in the white-noise limit gives the Gaussian integration-by-parts identity for the evolved slope.

## Main results

- [Theorem 2.1](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance&result=theorem-2.1&view=reading). At a fixed time the spatial derivative of the height, started from Brownian motion, is again white noise.
- [With drift, and the future noise](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance&result=drifted-profile-and-future-noise&view=reading). Brownian motion with drift is invariant up to a constant, and the profile is independent of the noise after the time of observation.

## Scope

Lean also proves that the evolution can be restarted from the profile at a later time. The integration-by-parts identities (Propositions 2.2, 2.3 and 3.1) and the four-path estimates (Section 4) are proved for Brownian initial data and one common mollifier, where the paper allows more general data. The first-meeting bound of Proposition 3.2 has the rate $\sqrt\varepsilon$ for Brownian initial data. The paper has an additional factor $\lvert\log\varepsilon\rvert^{1/4}$ for deterministic profiles of linear growth.
