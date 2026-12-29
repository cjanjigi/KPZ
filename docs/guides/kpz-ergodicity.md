# Ergodicity and synchronization of the Kardar–Parisi–Zhang equation

Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen. The numbering is that of the 12 May 2026 resubmission. The [public preprint](https://arxiv.org/abs/2211.06779) has other numbers and statements.

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity)**, where this introduction is shown as well.

## The paper

Write $Z(t,y\mid s,x)$ for the stochastic heat equation’s fundamental solution from $(s,x)$ to $(t,y)$, and $h=\log Z$ for its Hopf–Cole height. The paper indexes stationary profiles by their spatial slope $\lambda$. Its Busemann cocycles $b^{\lambda-}$ and $b^{\lambda+}$ are limits of logarithmic Green-function ratios as the source recedes along slope $\lambda$; the superscripts denote limits from below and above in the slope parameter. At a fixed time their spatial increments have the law of $B(y)-B(x)+\lambda(y-x)$ for two-sided standard Brownian motion $B$. A slope is exceptional when the two limiting cocycles differ. In the paper’s notation, the backward semi-infinite polymer ending at $(t,y)$ has quenched law $Q^{Z,b}_{(t,y)}$.

The shape theorem gives the free-energy rate $-1/24$ and the effective Hamiltonian $\overline H(p)=p^2/2-1/24$. The Busemann cocycles are the correctors and couple the stationary solutions, and the dynamics synchronizes initial profiles at slopes that are not exceptional.

## Main results

- [Theorem 3.1](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity&result=theorem-3.1&view=reading). The Busemann process, constructed from the driving noise, with its Brownian marginals, independence of the future, and regularity on one event.
- [Theorem 3.8](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity&result=theorem-3.8&view=reading). The shape theorem for the logarithm of the Green’s function.
- [Theorem 3.23](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity&result=theorem-3.23&view=reading). Limits of ratios of solutions, on one event for all admissible initial data and all slopes that are not exceptional.
- [Theorem 3.29](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity&result=theorem-3.29&view=reading). Brownian motion with drift is invariant and totally ergodic for the height. Every ergodic invariant law has deterministic slopes $a_-$ and $a_+$, and it is a Brownian law unless these are nonzero and opposite.
- [Theorem 3.35](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity&result=theorem-3.35&view=reading). Synchronization at a fixed slope.
- [Theorem 3.38](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity&result=theorem-3.38&view=reading). Simultaneous attraction for all slopes, and two strictly separated profiles at each exceptional slope.

## Scope

All numbered theorems, propositions, lemmas and corollaries are formalized, with the scope stated at each result. Theorems 3.35 and 3.38 concern attraction along each prescribed countable unbounded set of times. A few remarks are covered in part.
