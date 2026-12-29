# The directed landscape

Duncan Dauvergne, Janosch Ortmann, and Bálint Virág. *Acta Mathematica* **229** (2022), 201–285. [arXiv:1812.00309v7](https://arxiv.org/abs/1812.00309v7)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape)**, where this introduction is shown as well.

## The paper

Brownian last-passage percolation assigns a maximal value to paths through independent Brownian lines. The paper seeks its full space-time scaling limit, the universal metric expected to govern the KPZ class. Its two-parameter precursor is the Airy sheet $\mathcal S(x,y)$; an interval of duration $d>0$ has the scaled sheet law $d^{1/3}\mathcal S(x/d^{2/3},y/d^{2/3})$. The directed landscape $\mathcal L(x,r;y,t)$ is indexed by a starting point $(x,r)$ and ending point $(y,t)$, $r<t$, and composes by maximizing over the intermediate position.

The composition holds almost surely for all spatial endpoints and all strictly ordered times on one event:

```math
\mathcal L(x,r;y,t)=\max_{z\in\mathbb R}\{\mathcal L(x,r;z,s)+\mathcal L(z,s;y,t)\},\qquad r<s<t.
```

## Main results

- [Theorem 1.3](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape&result=1.3&view=reading). The Airy sheet exists and is unique in law. One coupling carries the sheet and all Brownian environments, and the error of the last-passage approximation has a $3/2$-exponential moment on compact sets that tends to one.
- [Proposition 9.2](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape&result=9.2&view=reading). Two independent Airy sheets at scales $s$ and $t$ compose by an attained maximum to a sheet at scale $(s^3+t^3)^{1/3}$.
- [Theorem 10.9](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape&result=10.9&view=reading). There is exactly one law on continuous fields with Airy sheet marginals, independence on disjoint time slabs, and attained composition.

## Scope

For the Brownian approximation of Theorem 11.1, Lean proves subsequential limits with composition and independence on disjoint time slabs. Convergence of the whole sequence in space and time, one coupling for the sequence, and the $3/4$-exponential error moment remain open. The results on geodesics in Sections 12 and 13 are not formalized.
