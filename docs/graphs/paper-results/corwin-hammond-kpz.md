# Dependence map for KPZ line ensemble

[Paper summary](../../guides/corwin-hammond-kpz.md) · [Coverage table](../../coverage/corwin-hammond-kpz.md) · [Coverage labels](../../status.md#reading-the-coverage-labels) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=corwin-hammond-kpz)**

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
| <a name="result-theorem-2.15"></a>Theorem 2.15 · Existence and properties of the KPZ line ensemble | **Not in this snapshot**<br>The infinite ensemble construction and its uniform normalizer estimate are outside the current coverage. | [Proposition 3.4](#result-proposition-3.4), [Proposition 3.7](#result-proposition-3.7) |

## Semi-discrete approximation

| Result | Lean coverage | Uses |
| --- | --- | --- |
| <a name="result-proposition-3.2"></a>Proposition 3.2 · Toda diffusion representation of the finite polymer ensemble | **Restricted**<br>The zero-drift O’Connell–Yor path transform has the Toda transition law and generator at every finite rank. Lean also proves its one-time Whittaker entrance density. The source defines the full free-energy ensemble by ratios of disjoint-path partition integrals. Lean identifies the first curve with the log partition function after reversing the row indices. The all-row identification remains open.<br>[Markov law and generator](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyTodaMarkov.lean#L19)<br>[Entrance density](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Polymer/OCY/SpectralEntranceAssembly.lean#L148)<br>[First-curve partition identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L18) | — |
| <a name="result-proposition-3.4"></a>Proposition 3.4 · Brownian Gibbs resampling for the finite polymer ensemble | **Restricted**<br>For the zero-drift path transform at every finite rank, Lean proves the full exterior conditional law for any selected row set on each fixed interval with positive left endpoint. It is the independent endpoint bridge law tilted by the incident Toda bonds. The first-curve log partition identity uses reversed row indices. The all-row identification remains open.<br>[Full exterior Gibbs kernel](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Provider/KM/OCYGibbs/OcyBlockGibbs.lean#L397)<br>[First-curve partition identity](https://github.com/cjanjigi/KPZ/blob/main/PathLaws/Frozen/KM/OCYEnsemble/OcyFirstCurveEqLogZSd.lean#L18) | [Proposition 3.2](#result-proposition-3.2) |
| <a name="result-proposition-3.7"></a>Proposition 3.7 · Top-curve convergence to the narrow-wedge KPZ solution | **Supporting Lean**<br>Lean proves common-noise $L^2$ convergence for the Horizon-scaled kernel at each strictly ordered endpoint pair. It also proves convergence of the narrow-wedge Laplace tests at the spatial origin along the sampled ranks. The compact spatial path-law limit remains open.<br>[Common-noise kernel scaling](https://github.com/cjanjigi/KPZ/blob/main/KPZHorizon/OCY/ScalingLimit.lean#L21)<br>[One-point Laplace tests](https://github.com/cjanjigi/KPZ/blob/main/GreensCDRP/Integrable/OcyNarrowWedgeScaling.lean#L336) | — |
