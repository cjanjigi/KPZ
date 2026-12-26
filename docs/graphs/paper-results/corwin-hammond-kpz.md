# Dependence map for KPZ line ensemble

[Formalization guide](../../guides/corwin-hammond-kpz.md) · [Coverage table](../../coverage/corwin-hammond-kpz.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · [Interactive map](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz)

An arrow means that a result in the first section is used in the second. The result lists give the selected source dependencies behind the diagram.

```mermaid
flowchart LR
    S0["KPZ line ensemble"]
    S1["Semi-discrete approximation"]
    S1 --> S0
```

## KPZ line ensemble

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-theorem-2.15"></a>Theorem 2.15 · Existence and Brownian Gibbs property of the KPZ line ensemble | **Not in this snapshot** | [Proposition 3.4](#result-proposition-3.4), [Proposition 3.7](#result-proposition-3.7) |

## Semi-discrete approximation

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Toda diffusion representation of the finite polymer ensemble | **Supporting Lean**<br>All-finite-rank zero-drift Markov theorem and Whittaker generator. See  for the precise scope.<br>[Markov theorem](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) | — |
| <a name="result-proposition-3.4"></a>Proposition 3.4 · Brownian Gibbs resampling for the finite polymer ensemble | **Supporting Lean**<br>For the zero-drift O’Connell–Yor ensemble, the kernel covers arbitrary finite sets of rows on a fixed interval at positive times, using the full exterior and the normalized tilt by the incident Toda bonds.<br>[PathLaws.Polymer.OCY.ocy_full_block_gibbs](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean) | [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Top-curve convergence to the narrow-wedge KPZ solution | **Supporting Lean**<br>Fixed-endpoint common-noise $L^2$ convergence and convergence of one-point narrow-wedge Laplace tests are proved. Weak convergence of the spatial top-curve law on compact intervals remains open.<br>[KPZHorizon.exists_ocy_scaling_coupling_impl](https://github.com/cjanjigi/KPZ/blob/main/KPZHorizon/OCY/ScalingLimit.lean)<br>[KPZErgodicity.GridTail.ocy_laplace_tendsto_she](https://github.com/cjanjigi/KPZ/blob/main/GreensCDRP/Integrable/OcyNarrowWedgeScaling.lean) | — |
