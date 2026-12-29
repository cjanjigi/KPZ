# Sufficient statistics and extreme points

E. B. Dynkin. *The Annals of Probability* **6** (1978), 705–730. [Paper](https://www.stat.cmu.edu/~cshalizi/754/2006/dynkin-on-sufficiency-and-extremes.pdf)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin)**, where this introduction is shown as well.

## The paper

Let $\mathcal P$ be a family of probability measures on a common measurable space, and write $\operatorname{Ext}(\mathcal P)$ for its extreme points. Dynkin’s central question is when each $P\in\mathcal P$ has a unique mixture representation
$$
P=\int_{\operatorname{Ext}(\mathcal P)} Q\,\kappa_P(dQ).
$$
A B-space is a measurable space with a support system for probability laws. An H-sufficient field is a sub-sigma-field admitting a common conditional-probability kernel whose rows belong to $\mathcal P$ almost surely under each law in the family. Under separability, it yields a measurable set of extreme laws and the unique decomposition above; extremality is characterized by triviality of the field under the law.

The paper applies this principle to Gibbs measures, to invariant measures of shifts, and to stationary Markov processes.

## Main results

- [Theorem 3.1](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin&result=theorem-3.1&view=reading). Each law in a separable class with an H-sufficient field is a unique mixture of extreme laws, and extremality means triviality on that field.
- [Theorem 5.1](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin&result=theorem-5.1&view=reading). The tail field of a specification is H-sufficient, and each Gibbs law is a unique mixture of extreme Gibbs laws.
- [Lemma 6.1 and its corollary](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin&result=lemma-6.1-and-its-corollary&view=reading). The ergodic decomposition of the invariant laws of a measurable shift.
- [Theorem 12.1](https://cjanjigi.github.io/KPZ/docs/?paper=dynkin&result=theorem-12.1-and-12.2&view=reading). Stationary Markov laws, in discrete and in continuous time, are unique mixtures of extreme ones.

## Scope

General composition and intersection results for sufficient fields (§3.5 and Lemma 4.2), the general group theorem (§6), and the symmetric and stochastic-field applications (§§7–8) remain open in Lean. The Markov results cover the stated countable-time and stationary settings. Weighted shifts, entrance and exit laws, and excessive measures and functions (§§6.2–6.3, 10–11 and 12.3) are outside the formalization.
