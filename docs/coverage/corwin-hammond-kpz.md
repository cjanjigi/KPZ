# KPZ line ensemble coverage

[Formalization guide](../guides/corwin-hammond-kpz.md) · [Paper](https://arxiv.org/pdf/1312.2600v3)

| Source result | Mathematical topic | Coverage | Lean source |
| --- | --- | --- | --- |
| Theorem 2.15 | Infinite KPZ line ensemble and Gibbs property | Not in this snapshot. | — |
| Proposition 3.2 | Finite Toda diffusion input | Supporting Lean. All-finite-rank zero-drift Markov theorem and Whittaker generator. See [O’Connell’s paper guide](../guides/oconnell-toda.md) for the precise scope. | [Markov theorem](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean) |
| Proposition 3.4 | Finite-ensemble exponential Brownian Gibbs resampling | For the zero-drift O’Connell–Yor ensemble, the kernel covers arbitrary finite sets of rows on a fixed interval at positive times, using the full exterior and the normalized tilt by the incident Toda bonds. | [`PathLaws.Polymer.OCY.ocy_full_block_gibbs`](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean) |
| Proposition 3.7 | Top-curve convergence to the narrow-wedge solution | Supporting Lean. There is fixed-endpoint common-noise $L^2$ convergence of scaled kernels and convergence of the one-point narrow-wedge Laplace tests. The proposition concerns weak convergence of the spatial path law on compact intervals. | [`KPZHorizon.exists_ocy_scaling_coupling_impl`](https://github.com/cjanjigi/KPZ/blob/main/KPZHorizon/OCY/ScalingLimit.lean)<br>[`KPZErgodicity.GridTail.ocy_laplace_tendsto_she`](https://github.com/cjanjigi/KPZ/blob/main/GreensCDRP/Integrable/OcyNarrowWedgeScaling.lean) |
