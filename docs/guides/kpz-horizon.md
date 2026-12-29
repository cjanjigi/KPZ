# Jointly invariant measures for the Kardar–Parisi–Zhang equation

Sean Groathouse, Firas Rassoul-Agha, Timo Seppäläinen, and Evan Sorensen. *Probability Theory and Related Fields* (2025). [Published paper](https://doi.org/10.1007/s00440-025-01362-z) · Numbering of [arXiv:2309.17276v3](https://arxiv.org/abs/2309.17276v3)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon)**, where this introduction is shown as well.

## The paper

At inverse temperature $\beta>0$, the KPZ horizon $\{F_\beta^\lambda\}_{\lambda\in\mathbb R}$ is a random family of spatial height profiles indexed by drift $\lambda$. The paper uses $h=\beta^{-1}\log Z_\beta$ for the height, so an initial height $F_\beta^\lambda$ corresponds to the starting density $e^{\beta F_\beta^\lambda}$. Each fixed-drift profile is a two-sided Brownian motion of variance rate one with that drift. Queue maps specify the joint law for every finite strictly ordered drift list, coupling profiles that then evolve under common KPZ noise; the stationary initial tuple is independent of the future driving noise. These finite laws determine a unique horizon law, càdlàg in drift and continuous in space.

## Main results

- [Theorem 1.1](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon&result=1.1&view=reading). For each finite list of strictly ordered drifts there is exactly one law of pinned profiles with these slopes that is jointly stationary and ergodic in time.
- [Theorem 1.2](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon&result=1.2&view=reading). The difference of two horizon profiles is $\beta^{-1}$ times the logarithm of a ratio of Brownian integrals. On the half-line its law is that of $\beta^{-1}\log(1+XY)$, with a Gamma variable $X$ independent of the Brownian integral path $Y$.
- [Theorem 1.3](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon&result=1.3&view=reading). On one event, the drifts at which the horizon jumps form the same countable dense set for every pair of points.
- [Theorem 1.4](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon&result=1.4&view=reading). The exceptional directions of the Busemann process of the stochastic heat equation are almost surely countable and dense.
- [Corollary 4.3](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon&result=4.3&view=reading). At time zero, the Busemann process has the law of $\beta$ times the KPZ horizon, as a function of direction and space.

## Scope

For Theorem 1.5, both high-temperature limits are formalized. The limit at zero temperature, the limits to the KPZ fixed point and the directed landscape in Corollary 1.6, and Appendix B are not.
