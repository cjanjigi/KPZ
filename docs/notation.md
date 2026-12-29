# Common notation

[Paper catalogue](../README.md#paper-catalogue) · [Result dependencies between papers](dependencies.md)

For objects shared across papers, this guide follows *Ergodicity and synchronization of the Kardar–Parisi–Zhang equation*, using the 12 May 2026 resubmission. A page about one paper uses the notation of that paper.

## White noise and the Green function

Write $W$ for space-time white noise. For square-integrable deterministic tests $f$ and $g$, $W(f)$ and $W(g)$ are centered jointly Gaussian with covariance $\int_{\mathbb R^2}fg$. The heat kernel for $\tfrac12\partial_x^2$ is

```math
\rho(t,z) = \frac{1}{\sqrt{2\pi t}}\exp\!\left(-\frac{z^2}{2t}\right),\qquad t>0.
```

For an initial point $(s,x)$ and terminal point $(t,y)$ with $s<t$, use $Z(t,y\mid s,x)$ for the Green function of the stochastic heat equation (SHE) with unit noise coefficient. The Green function paper writes $Z_\beta(t,x\mid s,y)$, interchanging the letters for initial and terminal position and retaining the noise coefficient $\beta$. In the shared order, its normalized field is $\mathcal Z_\beta(t,y\mid s,x)=Z_\beta(t,y\mid s,x)/\rho(t-s,y-x)$. The normalized field extends with value one at $s=t$, including when $x\ne y$. At $\beta=0$ the Green function is the heat kernel. The zero-temperature limit refers to $\beta\to+\infty$ with the scaling specified in the relevant paper. [Green function and polymer laws](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp)

## Initial data, heights and slopes

For a nonnegative initial measure $\mu$, the SHE solution is obtained by superposition,

```math
Z_\beta(t,y\mid s;\mu)=\int_{\mathbb R}Z_\beta(t,y\mid s,x)\,\mu(dx).
```

An initial measure is in the Gaussian-integrability class $\mathcal M_{\mathrm{HE}}$ when it is nonzero and locally finite and has finite integral against $e^{-a x^2}$ for every $a>0$. Its positive continuous density class is denoted by $\mathcal C_{\mathrm{HE}}$. The names `ICM` and `CICM` in Lean stand for these two classes. For an initial height $f$, the Cole–Hopf solution is $h_\beta(t,y\mid s;f)=\log Z_\beta(t,y\mid s;e^f\,dx)$ where finite and positive. We omit the subscript at unit noise coefficient. For a height at a fixed time, pinning gives $h(t,y)-h(t,0)$, a representative of its class modulo additive constants. For the corresponding SHE profile, pinning divides by the profile's value at zero.

Use $\lambda$ for a slope or drift. A two-sided standard Brownian motion pinned at zero is $B$, and the law of $B(x)+\lambda x$ is the Brownian height law with drift $\lambda$. For a pinned height $f$ the left and right asymptotic slopes are the limits of $f(x)/x$ as $x\to-\infty$ and $x\to+\infty$, respectively, when the limits exist. A joint stationary law couples profiles whose evolutions use the same white noise. [Brownian invariance](https://cjanjigi.github.io/KPZ/docs/?paper=brownian-invariance) · [KPZ ergodicity](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity) · [Jointly invariant laws](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon)

## Busemann cocycles and polymer laws

The slope-indexed Busemann process is $b^{\lambda\pm}(s,x,t,y)$. The superscripts give the left and right limits in slope, respectively. The cocycle adds across a common point. At equal times $b^{\lambda\pm}(t,x,t,y)$ has the law of $B(y)-B(x)+\lambda(y-x)$ as a process in $x,y$. The associated pinned height at time $t$ is $x\mapsto b^{\lambda\pm}(t,0,t,x)$. An exceptional slope is one at which the two sign choices differ.

A quenched law is conditional on the noise. The finite point-to-point polymer law runs between $(s,x)$ and $(t,y)$ and gives the intermediate position at time $r$ density

```math
z\longmapsto \frac{Z(t,y\mid r,z)Z(r,z\mid s,x)}{Z(t,y\mid s,x)},\qquad s<r<t.
```

The ergodicity paper writes $Q^{Z,b}_{(t,y)}$ for a backward semi-infinite polymer law with terminal point $(t,y)$ and Busemann cocycle $b$. The horizon paper writes $h=\beta^{-1}\log Z_\beta$ and uses $e^{\beta F_\beta^\lambda}$ as SHE initial data. Its slope convention for the Busemann process has the factor $\beta\lambda$. [Busemann process and polymers](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-ergodicity) · [Busemann–horizon correspondence](https://cjanjigi.github.io/KPZ/docs/?paper=kpz-horizon)

## The directed landscape

The Airy sheet is $\mathcal S(x,y)$. The directed landscape is $\mathcal L(x,r;y,t)$, with the space coordinate first and the time coordinate second in each pair. For $r<s<t$, it composes by maximizing the sum of the two values through $(z,s)$ over $z\in\mathbb R$. This is the last-passage analogue of the integral in the Green-function composition law. [Airy sheet and directed landscape](https://cjanjigi.github.io/KPZ/docs/?paper=directed-landscape)
