# Viscous shock fluctuations in KPZ

Alexander Dunlap and Evan Sorensen. [arXiv:2406.06502v3](https://arxiv.org/abs/2406.06502v3)

**[Read the Lean statements in the interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks)**, where this introduction is shown as well.

## The paper

Fix a slope $\theta>0$. The heights $h_+$ and $h_-$ evolve under the same KPZ noise from profiles with asymptotic slopes $+\theta$ and $-\theta$. When the initial gap $h_+(0,\cdot)-h_-(0,\cdot)$ is strictly increasing, it remains so, and its unique zero is the shock location $b_t$. The associated V-profile is $V=\log((e^{h_+}+e^{h_-})/2)$. The pinned stationary pair law is $\nu_\theta$; a density tilt of this law gives $\hat\nu_\theta$, the law seen from the shock.

The paper proves tightness and pullback limits from V-shaped data, stationarity of the solution seen from the shock, and Gaussian or GOE limits for height differences and shock locations.

## Main results

- [Theorem 1.7](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks&result=theorem-1.7&view=reading). On one event, V-shaped data converge along subsequences in the pullback sense to a weighted log-sum-exp of one stationary pair.
- [Theorem 1.8](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks&result=theorem-1.8&view=reading). Seen from the shock, the tilted law $\hat\nu_\theta$ is stationary, and the crossing is unique at every time.
- [Theorem 1.6](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks&result=theorem-1.6&view=reading). Tightness of the recentred heights from V-shaped data, and invariance of the limits of the occupation law.
- [Proposition 2.11](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks&result=proposition-2.11&view=reading). One stationary pair attracts all data in its slope class.

## Scope

Open in Lean: that no invariant law lives on V-shaped profiles (Theorem 1.1) and the classification that follows (Corollary 1.2), the identification of the occupation limits as mixtures of two Brownian laws (Theorem 1.6(ii)), and the fluctuation limits (Theorems 1.3, 1.4 and 1.9). For the last, a [limit theorem for the zero of the height difference](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-shocks&result=theorem-1.9&statement=PathLaws.KS.zero_tendstoInDistribution&view=reading) is proved under stated hypotheses.
