# The Green’s function of the parabolic Anderson model and the continuum directed polymer

Tom Alberts, Christopher Janjigian, Firas Rassoul-Agha, and Timo Seppäläinen. [arXiv:2208.11255v3](https://arxiv.org/abs/2208.11255v3)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp)**, where this introduction is shown as well.

## The paper

The paper studies the multiplicative stochastic heat equation (the parabolic Anderson model) and the continuum directed polymer in one space dimension. The Green kernel $Z_\beta(t,x\mid s,y)$ evolves from $(s,y)$ to $(t,x)$ for $s<t$ and solves the SHE with heat operator $\tfrac12\partial_x^2$ and noise coefficient $\beta$. Dividing by the heat kernel $\rho(t-s,x-y)$ gives the normalized field $\mathcal Z_\beta$, which extends to $s=t$ with value one. At zero inverse temperature, $\beta=0$, the Green kernel is the heat kernel and the point-to-point polymer is a Brownian bridge. In the KPZ notation shared here, the logarithm of a positive SHE solution is its Hopf–Cole height, $h_\beta=\log Z_\beta$.

The main result is a single regular Green field, defined jointly for all pairs of endpoints and all real $\beta$. It evolves initial measures by superposition, and it determines the quenched point-to-point polymer laws and their mixtures over endpoint measures.

## Main results

- [Theorem 2.1](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-2.1&view=reading). One normalized field, continuous in all endpoints and inverse temperatures, and positive on one event of full probability. For nonzero $\beta$ it is the unique mild solution from each initial point.
- [Theorem 2.5](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-2.5&view=reading). Superposition of initial measures: finiteness, regularity, the semigroup property and the initial traces, on one event.
- [Theorem 2.8](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-2.8&view=reading). Joint continuity of superposition in inverse temperature, initial data and both times.
- [Theorem 2.13](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-2.13&view=reading). On one event, exactly one point-to-point polymer law for all endpoints and all inverse temperatures.
- [Theorem 2.14](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-2.14&view=reading). Exactly one polymer law for each admissible pair of endpoint measures.
- [Theorem 2.16](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-2.16&view=reading). Strict total positivity of the Green’s function, simultaneously for all ranks.

## Scope

The theorems of Section 2 are formalized, with the estimates of Sections 3–5 and Appendices B–D. The [errata](../errata.md) list the corrections to auxiliary statements that Lean uses. Remarks 2.10 and 2.11 and the results quoted from other papers in Appendix A are covered in part. Theorem A.1 is not formalized.
