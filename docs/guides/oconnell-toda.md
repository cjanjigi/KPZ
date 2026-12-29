# Directed polymers and the quantum Toda lattice

Neil O’Connell. *The Annals of Probability* **40** (2012), 437–458. [Published paper](https://doi.org/10.1214/10-AOP632)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda)**, where this introduction is shown as well.

## The paper

Let $B_0,\ldots,B_N$ be independent standard Brownian motions and let $X(t)$ be their O’Connell–Yor transform, the diffusion associated with the quantum Toda Hamiltonian. Its zero-drift generator is $\frac12\Delta+\nabla\log\psi_0\cdot\nabla$, where $\psi_0$ is the positive Whittaker eigenfunction. The transform is Markov; with the Brownian rows in reverse order, its first coordinate is the logarithm of the semi-discrete polymer partition function. At each $t>0$, the state $X(t)\in\mathbb R^{N+1}$ has density $\psi_0(x)\vartheta_t(x)$ with respect to Lebesgue measure, where $\vartheta_t$ is a Whittaker integral against the Gaussian spectral weight and Sklyanin measure. Product Wiener measure is the law of the Brownian input paths, not the measure with respect to which this state-space density is taken.

## Main results

- [Theorem 3.1(1)](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda&result=theorem-3.1-1&view=reading). Without drift, the transform is a Markov process with the Toda generator.
- [Theorem 3.1(4)](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda&result=theorem-3.1-4&view=reading). Its density at each positive time, as an integral over Whittaker functions.
- [Corollary 4.1](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda&result=corollary-4.1&view=reading). The logarithm of the polymer partition function is the first coordinate of the transform.
- [Section 2](https://cjanjigi.github.io/KPZ/docs/?paper=oconnell-toda&result=2&view=reading). The Whittaker transform is an isometry onto the permutation-invariant part of $L^2$ of the Sklyanin measure.

## Scope

All statements are proved for zero drift. General drift in Theorem 3.1, the conditional laws of the triangle and the endpoint given the whole entrance history (parts (2) and (3)), and the contour integral of Corollary 4.2 are not formalized.

Lean also proves two results of Borodin, Corwin and Ferrari for the same polymer at zero drift: the [Fredholm determinant formula](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/OcyLaplaceFredholm.lean#L15) for its Laplace transform, and the [limit of the determinant](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/OcyFredholmLimit.lean#L40) to the weighted Airy determinant.
