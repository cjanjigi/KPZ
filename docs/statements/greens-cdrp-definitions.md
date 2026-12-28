# Definitions: the Green's function and the continuum directed polymer

Meanings of the definitions in the paper-facing module for arXiv:2208.11255v3. A path starts at $(s,y)$ and ends at $(t,x)$. $\mathcal Z_\beta(t,x\mid s,y)$ is the normalized Green field, $Z_\beta(t,x\mid s,y)$ the Green's function and $\rho$ the heat kernel. The definitions in `Models.lean` are used only in `WhiteNoiseTheorems.lean` and are not listed here.

## Arguments

Arguments with the same name and type have the same role in all the definitions below, except where a definition says otherwise.

- `Ω : Type u_1`: the sample space $\Omega$
- `P : Measure Ω`: the probability measure $\mathbb P$
- `W : ↥planeL2 → Ω → ℝ`: the noise $W(f)(\omega)$, with the test function $f$ first and the outcome $\omega$ second
- `W : SpaceTimeNoise Ω`: the noise $W(f)(\omega)$, with the test function $f$ first and the outcome $\omega$ second
- `Z : Ω → GreenRatio`: the random normalized Green field, $\omega\mapsto\mathcal Z(\omega)$
- `Z : GreenField Ω`: the random normalized Green field, $\omega\mapsto\mathcal Z(\omega)$
- `z : GreenRatio`: a realization of the normalized Green field $\mathcal Z$
- `z : PositiveField`: a strictly positive realization of the normalized Green field $\mathcal Z$
- `β : ℝ`: the inverse temperature $\beta$
- `s : ℝ`: the initial time $s$
- `y : ℝ`: the starting position $y$, at time $s$
- `t : ℝ`: the terminal time $t$
- `x : ℝ`: the terminal position $x$, at time $t$
- `μ : Measure ℝ`: the initial measure $\mu$, at time $s$
- `ζ : Measure ℝ`: the terminal measure $\zeta$, at time $t$
- `T : ℝ`: the bound on the times, $s,t\in[-T,T]$
- `T : ↑(Ioi 0)`: the bound on the times, $s,t\in[-T,T]$
- `K : ℝ`: the bound on the positions, which lie in $[-K,K]$
- `K : ↑(Ioi 0)`: the bound on the positions, which lie in $[-K,K]$
- `B : ℝ`: the bound on the inverse temperature, $\beta\in[-B,B]$
- `B : ↑(Ioi 0)`: the bound on the inverse temperature, $\beta\in[-B,B]$
- `δ : ℝ`: the lower bound on the elapsed time, $t-s\ge\delta$
- `δ : ↑(Ioi 0)`: the lower bound on the elapsed time, $t-s\ge\delta$
- `α : ↑(Ioc 0 1)`: the Hölder exponent $\alpha$ in the times
- `γ : ↑(Ioc 0 1)`: the Hölder exponent $\gamma$ in the positions
- `η : ↑(Ioc 0 1)`: the Hölder exponent $\eta$ in the inverse temperature
- `G : (t : ℝ) → s ≤ t → MeasurableSpace Ω`: the filtration $(\mathcal G_t)_{t\ge s}$: a time $t$, then the condition $s\le t$, give $\mathcal G_t$
- `f : ℝ × ℝ → ℝ`: the function $f(t,x)$ that is transformed
- `p : ℝ × ℝ`: the point $(t,x)$ at which the transformed function is evaluated
- `ι : Inclusion`: the inclusion $\iota:\mathcal H\to L^2(\mathbb R^2)$
- `U : L2Actions`: the action of the symmetries on $L^2(\mathbb R^2)$, $q\mapsto U_q$
- `q : Symmetry`: the symmetry $q$

## `GreensCDRP.GreensFunction.Reading.planeL2`
**Name.** The space $L^2(\mathbb R^2)$ of time-space test functions
**Notation.** $L^2(\mathbb R^2)$
**Meaning.** The real Hilbert space of square-integrable functions on $\mathbb R\times\mathbb R$ with Lebesgue measure, modulo equality almost everywhere. The first coordinate is time and the second is space.

## `GreensCDRP.GreensFunction.Reading.SpaceTimeNoise`
**Name.** Real process indexed by $L^2(\mathbb R^2)$
**Meaning.** A family $W(f)(\omega)$ of real numbers indexed by $f\in L^2(\mathbb R^2)$ and $\omega\in\Omega$. This names only the type of the object. No measurability or law is included. The test function comes first and the outcome second.

## `GreensCDRP.GreensFunction.Reading.IsWhiteNoise`
**Name.** Space-time white noise
**Reads.** {W} is a space-time white noise under {P}
**Meaning.** $W$ is a white noise under $\mathbb P$ if each $W(f)$ is measurable, $W$ is a Gaussian process with $\mathbb E[W(f)]=0$ and $\mathbb E[W(f)W(g)]=\int_{\mathbb R^2}fg$, and $W(af+bg)=aW(f)+bW(g)$ almost surely. The exceptional event in the last identity may depend on $a,b,f,g$.
**Arguments.**
- `W`: the family $W(f)(\omega)$ that is claimed to be a white noise, with the test function $f$ first and the outcome $\omega$ second

## `GreensCDRP.GreensFunction.Reading.HasChaosSeriesSum`
**Name.** Sum of the chaos series of positive order
**Reads.** {V} is the sum over $k\ge 1$ of ${β}^k$ times the integrals {I} of the kernels {f}, in $L^2({P})$
**Meaning.** Given maps $I_k:L^2((\mathbb R^2)^k)\to L^2(\mathbb P)$ and kernels $f_k$, this says that $f_k$ is square integrable for every $k\ge 1$ and that $\sum_{k=1}^n\beta^kI_k(f_k)\to V$ in $L^2(\mathbb P)$ as $n\to\infty$. The term $k=0$ is not included.
**Arguments.**
- `I`: the maps $k\mapsto I_k$, used with the multiple Wiener integrals
- `f`: the kernels $k\mapsto f_k$
- `V`: the sum of the series, a random variable in $L^2(\mathbb P)$

## `GreensCDRP.GreensFunction.Reading.heatKernel`
**Name.** Heat kernel $\rho$
**Notation.** $\rho({t},{x})$
**Meaning.** $\rho(t,x)=(2\pi t)^{-1/2}e^{-x^2/(2t)}$ for $t > 0$ and $\rho(t,x)=0$ for $t\le 0$. It is the heat kernel of $\frac12\partial_x^2$. The arguments are the duration, then the displacement.
**Arguments.**
- `t`: the elapsed time
- `x`: the displacement

## `GreensCDRP.GreensFunction.Reading.IsMultipleWienerIntegral`
**Name.** Multiple Wiener integral of order $k$
**Reads.** {I} is the multiple Wiener integral of order {k} of {W} under {P}
**Meaning.** A continuous linear map $I_k:L^2((\mathbb R^2)^k)\to L^2(\mathbb P)$ with $I_k(\mathbf 1_{A_1\times\cdots\times A_k})=\prod_{i=1}^kW(\mathbf 1_{A_i})$ almost surely for all pairwise disjoint Borel sets $A_1,\dots,A_k\subset\mathbb R^2$ of finite measure. This is the integral $\int f W(dp_1)\cdots W(dp_k)$ over all of $(\mathbb R^2)^k$, without a factor $1/k!$. For $k=0$ it sends the constant $1$ to $1$.
**Arguments.**
- `k`: the order $k$
- `I`: the map $I_k$ that is claimed to be the multiple Wiener integral

## `GreensCDRP.GreensFunction.Reading.timeOrderedQuadruples`
**Name.** Ordered pairs of space-time points
**Meaning.** The set of $(s,y,t,x)\in\mathbb R^4$ with $s\le t$. The starting point $(s,y)$ comes first and the terminal point $(t,x)$ second. Equal times are included, also when $x\ne y$.

## `GreensCDRP.GreensFunction.Reading.GreenRatio`
**Name.** Continuous functions of the endpoints and the inverse temperature
**Meaning.** The space of continuous functions $z(s,y,t,x;\beta)$ on $\lbrace s\le t\rbrace\times\mathbb R$, with locally uniform convergence and its Borel $\sigma$-algebra. A realization of the normalized Green field is an element of this space.

## `GreensCDRP.GreensFunction.Reading.normalizedGreen`
**Name.** Normalized Green field $\mathcal Z_\beta(t,x\mid s,y)$
**Notation.** ${z:90}_{ {β} }({t},{x}\mid {s},{y})$
**Meaning.** For $z$ in the space of continuous functions of endpoints and inverse temperature and $s\le t$, this is the value $\mathcal Z_\beta(t,x\mid s,y)=z(s,y,t,x;\beta)$. The Lean argument order is $\beta,s,y,t,x$, with the starting point before the terminal point.

## `GreensCDRP.GreensFunction.Reading.greenFunction`
**Name.** Green's function $Z_\beta(t,x\mid s,y)$
**Notation.** $Z^{ {z} }_{ {β} }({t},{x}\mid {s},{y})$
**Meaning.** $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$, defined only for $s < t$. The Lean argument order is $\beta,s,y,t,x$, with the starting point before the terminal point.

## `GreensCDRP.GreensFunction.Reading.PositiveField`
**Name.** Strictly positive normalized fields
**Meaning.** The continuous functions $z(s,y,t,x;\beta)$ on $\lbrace s\le t\rbrace\times\mathbb R$ that are strictly positive everywhere. Almost every realization of the normalized Green field is of this kind, and the almost sure statements are formulated for such a realization.

## `GreensCDRP.GreensFunction.Reading.GreenField`
**Name.** Random normalized field
**Meaning.** A function that assigns to each outcome $\omega$ a continuous function of $(s,y,t,x;\beta)$, $s\le t$. This names only the type of the object. Measurability and the relation with the noise are separate conditions.

## `GreensCDRP.GreensFunction.Reading.chaosKernel`
**Name.** Kernel $\rho_k$ of the chaos expansion
**Notation.** $\rho_{ {k} }({p}\mid {s},{y};{t},{x})$
**Meaning.** $\rho_k(p_1,\dots,p_k\mid s,y;t,x)=\prod_{i=0}^k\rho(t_{i+1}-t_i,x_{i+1}-x_i)$ with $p_i=(t_i,x_i)$, $(t_0,x_0)=(s,y)$ and $(t_{k+1},x_{k+1})=(t,x)$. It vanishes unless $s < t_1 < \dots < t_k < t$.
**Arguments.**
- `k`: the order $k$, the number of intermediate points
- `p`: the intermediate points $p_1,\dots,p_k$, each a pair (time, position)

## `GreensCDRP.GreensFunction.Reading.IsNormalizedGreenField`
**Name.** Normalized Green field driven by $W$
**Reads.** {Z} is a normalized Green field driven by the white noise {W} under {P}
**Meaning.** A random variable $\mathcal Z$ with values in the continuous functions of $(s,y,t,x;\beta)$, $s\le t$, such that for one family of multiple Wiener integrals and each fixed $(s,y,t,x,\beta)$ with $s < t$, almost surely $\mathcal Z_\beta(t,x\mid s,y)=1+\sum_{k\ge 1}\beta^kI_k(\rho_k/\rho(t-s,x-y))$, with convergence in $L^2(\mathbb P)$. For each fixed parameter with $s=t$, and for each fixed parameter with $\beta=0$, $\mathcal Z_\beta(t,x\mid s,y)=1$ almost surely. The exceptional event may depend on the parameters. Positivity is not part of the definition.
**Arguments.**
- `Z`: the random continuous function $\omega\mapsto\mathcal Z(\omega)$ that is claimed to be the normalized Green field

## `GreensCDRP.GreensFunction.Reading.dyadicPoints`
**Name.** Dyadic rational points $\mathbb D^d$
**Notation.** $\mathbb D^{ {d} }$
**Meaning.** The set of $r\in\mathbb R^d$ whose coordinates are of the form $k/2^n$ with $k$ an integer and $n\ge 0$. The exponent $n$ may differ between coordinates.
**Arguments.**
- `d`: the dimension $d$

## `GreensCDRP.GreensFunction.Reading.Environment`
**Name.** Probability space with a white noise and its Green field
**Meaning.** A probability measure $\mathbb P$ on $\Omega$, a white noise $W$ under $\mathbb P$, and a normalized Green field $\mathcal Z$ driven by $W$. Neither completeness of $\mathbb P$ nor the existence of noise symmetries is assumed.

## `GreensCDRP.GreensFunction.Reading.Environment.P`
**Notation.** $\mathbb P$

## `GreensCDRP.GreensFunction.Reading.Environment.W`
**Notation.** $W$

## `GreensCDRP.GreensFunction.Reading.Environment.Z`
**Notation.** $\mathcal Z$

## `GreensCDRP.GreensFunction.Reading.nullSigmaAlgebra`
**Name.** $\sigma$-algebra generated by the null events
**Notation.** $\mathcal N_{ {P} }$
**Meaning.** The $\sigma$-algebra generated by the measurable events $A$ with $\mathbb P(A)=0$. Subsets of null events that are not themselves measurable are not added.

## `GreensCDRP.GreensFunction.Reading.timeBandL2`
**Name.** Test functions supported in a time band
**Meaning.** For $a,b\in[-\infty,\infty]$, the set of $f\in L^2(\mathbb R^2)$ with $f(t,x)=0$ for almost every $(t,x)$ with $t\notin[a,b]$.
**Arguments.**
- `a`: the lower end of the time interval, possibly $-\infty$
- `b`: the upper end of the time interval, possibly $\infty$

## `GreensCDRP.GreensFunction.Reading.noiseSigma`
**Name.** Noise in a time band, $\mathcal F^{W,0}_{a,b}$
**Notation.** $\mathcal F^{ {W},0,{P} }_{ {a},{b} }$
**Meaning.** For $-\infty\le a < b\le\infty$, the $\sigma$-algebra generated by the null events and by $W(f)$ for all $f\in L^2(\mathbb R^2)$ that vanish almost everywhere outside $[a,b]\times\mathbb R$.
**Arguments.**
- `a`: the lower end of the time interval, possibly $-\infty$
- `b`: the upper end of the time interval, possibly $\infty$

## `GreensCDRP.GreensFunction.Reading.noiseFiltration`
**Name.** Augmented filtration of the noise, $\mathcal F^W_{s,t}$
**Notation.** $\mathcal F^{ {W},{P} }_{ {s},{t} }$
**Meaning.** For real $s\le t$, $\mathcal F^W_{s,t}=\bigcap_{a < s,\ b > t}\mathcal F^{W,0}_{a,b}$, where $a,b$ may be infinite. For $s=t$ this is the intersection over all time bands around $s$.
**Arguments.**
- `s`: the lower end $s$ of the time interval
- `t`: the upper end $t$ of the time interval

## `GreensCDRP.GreensFunction.Reading.walshElementaryIntegrands`
**Name.** Simple adapted integrands
**Meaning.** The elements of $L^2(\mathbb P\otimes dr dz)$ of the form $Y(\omega)\mathbf 1_{(a,b]\times B}(r,z)$, with $s\le a < b$, $B\subset\mathbb R$ Borel of finite measure, and $Y$ measurable with respect to $\mathcal G_a$ and in $L^q(\mathbb P)$. Here $(\mathcal G_t)_{t\ge s}$ is a given family of $\sigma$-algebras.
**Arguments.**
- `q`: the exponent $q$ in the condition $Y\in L^q(\mathbb P)$

## `GreensCDRP.GreensFunction.Reading.walshDomain`
**Name.** Domain of the Walsh integral
**Meaning.** The closure in $L^2(\mathbb P\otimes dr dz)$ of the linear span of the simple adapted integrands with square-integrable coefficient $Y$.

## `GreensCDRP.GreensFunction.Reading.IsWalshIntegral`
**Name.** Walsh stochastic integral
**Meaning.** A linear isometry $J$ from the domain of the Walsh integral into $L^2(\mathbb P)$ with $J(Y\mathbf 1_{(a,b]\times B})=Y W(\mathbf 1_{(a,b]\times B})$ almost surely for every simple adapted integrand. These values determine $J$, and $J(X)$ is written $\int X(r,z)W(dr dz)$.
**Arguments.**
- `J`: the map $J$ that is claimed to be the Walsh integral

## `GreensCDRP.GreensFunction.Reading.IsMildSolution`
**Name.** Mild solution of the stochastic heat equation
**Reads.** {U} is a mild solution of the stochastic heat equation after time {s}, with noise {W} under {P}, filtration {G}, inverse temperature {β} and deterministic part {J₀}
**Meaning.** A field $U(t,x)$ that is jointly measurable in $(\omega,t,x)$ for $t > s$, with $U(t,x)$ measurable with respect to $\mathcal G_t$, such that for each $t > s$ and $x$ almost surely $U(t,x)=J_0(t,x)+\beta\int_s^t\int\rho(t-r,x-z)U(r,z)W(dr dz)$. The integrand is required to be in the domain of the Walsh integral for each $t$ and $x$. Continuity in $(t,x)$ is not required, and the values of $U$ for $t\le s$ play no role.
**Arguments.**
- `J₀`: the first term $J_0(t,x)$ of the mild equation, given by the initial data. Its arguments are $t$, $x$, then the outcome $\omega$
- `U`: the field $U(t,x)$ that is claimed to be a solution. Its arguments are $t$, $x$, then the outcome $\omega$

## `GreensCDRP.GreensFunction.Reading.shiftFun`
**Name.** Space-time shift of a test function
**Meaning.** $f\mapsto f(t+s,x+y)$ for given $s,y\in\mathbb R$.
**Arguments.**
- `s`: the shift $s$ in time
- `y`: the shift $y$ in space

## `GreensCDRP.GreensFunction.Reading.IsNoiseCompatible`
**Name.** Filtration compatible with the noise
**Reads.** the filtration {G} after time {s} is compatible with the noise {W} under {P}
**Meaning.** A family $(\mathcal G_t)_{t\ge s}$ of sub-$\sigma$-algebras, increasing in $t$, such that $\mathcal G_t$ contains $\mathcal F^{W,0}_{s,t}$ for $t > s$ and is independent of $\mathcal F^{W,0}_{t,\infty}$ for $t\ge s$.
**Arguments.**
- `G`: the family $(\mathcal G_t)_{t\ge s}$ that is claimed to be compatible: a time $t$, then the condition $s\le t$, give $\mathcal G_t$

## `GreensCDRP.GreensFunction.Reading.spaceReflectionFun`
**Name.** Space reflection of a test function
**Meaning.** $f\mapsto f(t,-x)$.

## `GreensCDRP.GreensFunction.Reading.timeReflectionFun`
**Name.** Time reflection of a test function
**Meaning.** $f\mapsto f(-t,x)$.

## `GreensCDRP.GreensFunction.Reading.shearFun`
**Name.** Shear of a test function
**Meaning.** $f\mapsto f(t,x+\nu(t-s))$, the shear with velocity $\nu$ about time $s$. The time $s$ is the first parameter and the velocity $\nu$ the second.
**Arguments.**
- `s`: the time $s$ that is left fixed by the shear
- `ν`: the velocity $\nu$

## `GreensCDRP.GreensFunction.Reading.dilationFun`
**Name.** Dilation of a test function
**Meaning.** $f\mapsto\sqrt{\alpha\lambda}f(\alpha t,\lambda x)$ for $\alpha,\lambda > 0$. The time factor $\alpha$ comes first. The prefactor makes the map an isometry of $L^2(\mathbb R^2)$.
**Arguments.**
- `α`: the factor $\alpha > 0$ in time
- `l`: the factor $\lambda > 0$ in space

## `GreensCDRP.GreensFunction.Reading.negationFun`
**Name.** Change of sign of a test function
**Meaning.** $f\mapsto-f$.

## `GreensCDRP.GreensFunction.Reading.IsStationaryPath`
**Name.** Stationary random path
**Reads.** the random path {X} is stationary under {P}
**Meaning.** A random element $X$ of $\mathcal C(\mathbb R,\mathbb R)$ such that, for every $z\in\mathbb R$, the shifted path $x\mapsto X(x+z)$ has the same law on $\mathcal C(\mathbb R,\mathbb R)$ as $X$. $X$ is required to be measurable up to a null event.
**Arguments.**
- `X`: the random path $X$

## `GreensCDRP.GreensFunction.Reading.Path`
**Name.** Path space $\mathcal C([s,t],\mathbb R)$
**Notation.** $\mathcal C([{s},{t}],\mathbb R)$
**Meaning.** Continuous real functions on $[s,t]$ with the topology of uniform convergence and its Borel $\sigma$-algebra.

## `GreensCDRP.GreensFunction.Reading.PathLaw`
**Name.** Probability laws on path space
**Notation.** $\mathcal M_1(\mathcal C([{s},{t}],\mathbb R))$
**Meaning.** Borel probability measures on $\mathcal C([s,t],\mathbb R)$ with the topology of weak convergence.

## `GreensCDRP.GreensFunction.Reading.restrictPath`
**Name.** Restriction of a path
**Meaning.** For $s\le u$ and $v\le t$, the restriction $X|_{[u,v]}$ of a path $X\in \mathcal C([s,t],\mathbb R)$.
**Arguments.**
- `X`: the path $X$ on $[s,t]$ that is restricted

## `GreensCDRP.GreensFunction.Reading.outsidePathSigma`
**Name.** $\sigma$-algebra of the path outside $(u,v)$
**Meaning.** For $s < u < v < t$, the $\sigma$-algebra on $\mathcal C([s,t],\mathbb R)$ generated by $X_r$ for $r\in[s,u]\cup[v,t]$. The values $X_u$ and $X_v$ are included.

## `GreensCDRP.GreensFunction.Reading.IsCanonicalWhiteNoise`
**Name.** White noise, as defined for the canonical construction
**Meaning.** The same conditions as in the definition of space-time white noise: measurability, a Gaussian process with mean zero and covariance $\int fg$, and almost sure linearity for each pair of test functions. It is stated separately because the canonical construction has its own definition.
**Arguments.**
- `W`: the family $W(f)(\omega)$ that is claimed to be a white noise, with the test function $f$ first and the outcome $\omega$ second

## `GreensCDRP.GreensFunction.Reading.nullSigma`
**Name.** Null $\sigma$-algebra, as defined for the canonical construction
**Meaning.** The $\sigma$-algebra generated by the measurable events of probability zero. It equals the null $\sigma$-algebra of the setting.

## `GreensCDRP.GreensFunction.Reading.fullNoiseSigma`
**Name.** $\sigma$-algebra of the whole noise
**Meaning.** The $\sigma$-algebra generated by all $W(f)$, $f\in L^2(\mathbb R^2)$, and the null events.

## `GreensCDRP.GreensFunction.Reading.testSpace`
**Name.** Hilbert space of test functions, $\mathcal H=\ell^2(\mathbb N^2)$
**Meaning.** Square-summable real arrays $(h_{i,j})_{i,j\ge 0}$. The array records rescaled Hermite coefficients. The corresponding function is given by the inclusion into $L^2(\mathbb R^2)$.

## `GreensCDRP.GreensFunction.Reading.Plane`
**Name.** The time-space plane $\mathbb R^2$
**Meaning.** Pairs $(t,x)$ of real numbers, with time first.

## `GreensCDRP.GreensFunction.Reading.groundHermite`
**Name.** Hermite function of order zero
**Meaning.** $\psi_0(x)=\pi^{-1/4}e^{-x^2/2}$.
**Arguments.**
- `x`: the point at which the function is evaluated

## `GreensCDRP.GreensFunction.Reading.hermite`
**Name.** Hermite function of order $n$
**Meaning.** $\psi_n=(2^nn!)^{-1/2}\left(x-\frac{d}{dx}\right)^n\psi_0$, the normalized Hermite function, for $n\ge 0$.
**Arguments.**
- `n`: the index $n$
- `x`: the point at which the function is evaluated

## `GreensCDRP.GreensFunction.Reading.planeHermite`
**Name.** Hermite function on the plane
**Meaning.** $\psi_{i,j}(t,x)=\psi_i(t)\psi_j(x)$ for $i,j\ge 0$, with the time index first.
**Arguments.**
- `i`: the pair of indices, time index first
- `z`: the point $(t,x)$ at which the function is evaluated

## `GreensCDRP.GreensFunction.Reading.hermiteWeight`
**Name.** Hermite weight
**Meaning.** $w_{i,j}=4(1+i+j)^2$ for $i,j\ge 0$.
**Arguments.**
- `i`: the pair of indices, time index first

## `GreensCDRP.GreensFunction.Reading.IsInclusion`
**Name.** Inclusion of the test space in $L^2(\mathbb R^2)$
**Meaning.** A continuous linear map $\iota:\mathcal H\to L^2(\mathbb R^2)$ whose Hermite coefficients are $\int\iota(h)\psi_{i,j}=h_{i,j}/w_{i,j}$ for all $h\in\mathcal H$ and $i,j\ge 0$. The integrand is also required to be integrable.
**Arguments.**
- `ι`: the map $\iota:\mathcal H\to L^2(\mathbb R^2)$ that is claimed to be the inclusion

## `GreensCDRP.GreensFunction.Reading.Inclusion`
**Name.** The inclusion $\iota$ with its defining property
**Meaning.** A continuous linear map $\iota:\mathcal H\to L^2(\mathbb R^2)$ together with the coefficient formula $\int\iota(h)\psi_{i,j}=h_{i,j}/(4(1+i+j)^2)$.

## `GreensCDRP.GreensFunction.Reading.TestDual`
**Name.** Canonical sample space $\mathcal H^\ast$
**Meaning.** The space of continuous linear functionals on $\mathcal H$, with the operator norm topology and its Borel $\sigma$-algebra. A point of this space is a realization of the noise.

## `GreensCDRP.GreensFunction.Reading.evaluation`
**Name.** Evaluation of a functional at a test vector
**Meaning.** $(f,\varphi)\mapsto\varphi(f)$ for $f\in\mathcal H$ and $\varphi\in\mathcal H^\ast$. The test vector comes first.
**Arguments.**
- `f`: the test vector $f\in\mathcal H$
- `φ`: the functional $\varphi\in\mathcal H^\ast$

## `GreensCDRP.GreensFunction.Reading.IsCanonicalLaw`
**Name.** Canonical Gaussian law on $\mathcal H^\ast$
**Meaning.** A probability measure $\mu$ on $\mathcal H^\ast$ with characteristic functional $\int e^{i\varphi(f)}\mu(d\varphi)=e^{-\lVert\iota f\rVert^2/2}$ for all $f\in\mathcal H$, where the norm is that of $L^2(\mathbb R^2)$.
**Arguments.**
- `μ`: the measure $\mu$ on $\mathcal H^\ast$

## `GreensCDRP.GreensFunction.Reading.CanonicalMeasure`
**Name.** The canonical measure $\mu$ with its defining property
**Meaning.** A Borel probability measure on $\mathcal H^\ast$ together with the formula $\int e^{i\varphi(f)}\mu(d\varphi)=e^{-\lVert\iota f\rVert^2/2}$.

## `GreensCDRP.GreensFunction.Reading.Symmetry`
**Name.** The six types of noise symmetry
**Meaning.** A label for one of: shift by $(s,y)$, shear about time $s$ with velocity $a$, time reflection, space reflection, dilation with factors $\alpha,\lambda > 0$ in time and space, and negation. The label carries only the parameters.

## `GreensCDRP.GreensFunction.Reading.inverseSymmetry`
**Name.** Inverse of a symmetry
**Meaning.** The label of the inverse: shift by $(-s,-y)$, shear about time $s$ with velocity $-a$, dilation with factors $\alpha^{-1},\lambda^{-1}$. The reflections and the negation are their own inverses.
**Arguments.**
- `1`: the symmetry that is inverted

## `GreensCDRP.GreensFunction.Reading.planeAction`
**Name.** Action of a symmetry on functions of $(t,x)$
**Meaning.** The function $f$ is sent to $f(t+s,x+y)$ by the shift, $f(t,x+a(t-s))$ by the shear, $f(-t,x)$ and $f(t,-x)$ by the reflections, $\sqrt{\alpha\lambda}f(\alpha t,\lambda x)$ by the dilation and $-f$ by the negation.
**Arguments.**
- `1`: the symmetry $q$
- `2`: the function $f$ that is transformed
- `3`: the point $(t,x)$ at which the result is evaluated

## `GreensCDRP.GreensFunction.Reading.IsL2Action`
**Name.** Action of the symmetries on $L^2(\mathbb R^2)$
**Meaning.** A family of linear isometric bijections $U_q$ of $L^2(\mathbb R^2)$, one for each symmetry $q$, given almost everywhere by the formulas for the action on functions.
**Arguments.**
- `U`: the family $q\mapsto U_q$ of isometries of $L^2(\mathbb R^2)$

## `GreensCDRP.GreensFunction.Reading.L2Actions`
**Name.** The isometries $U_q$ with their defining property
**Meaning.** A family of linear isometric bijections of $L^2(\mathbb R^2)$, one for each symmetry, together with the formulas they satisfy.

## `GreensCDRP.GreensFunction.Reading.IsTestAction`
**Name.** Action of the symmetries on the test space
**Meaning.** A family of bijections $\mathsf R_q$ of $\mathcal H$, linear and continuous with continuous inverse, such that $\iota\mathsf R_q=U_q\iota$ for every symmetry $q$.
**Arguments.**
- `R`: the family $q\mapsto\mathsf R_q$ of maps of $\mathcal H$

## `GreensCDRP.GreensFunction.Reading.TestActions`
**Name.** The maps $\mathsf R_q$ with their defining property
**Meaning.** A family of continuous linear bijections of $\mathcal H$, one for each symmetry, together with the relation $\iota\mathsf R_q=U_q\iota$.

## `GreensCDRP.GreensFunction.Reading.dualPullback`
**Name.** Adjoint of a map of the test space
**Meaning.** For a continuous linear map $\mathsf R:\mathcal H\to\mathcal H$, the map $\varphi\mapsto\varphi\circ\mathsf R$ of $\mathcal H^\ast$.
**Arguments.**
- `R`: the map $\mathsf R$ of $\mathcal H$

## `GreensCDRP.GreensFunction.Reading.dualSymmetry`
**Name.** Action of a symmetry on the canonical sample space
**Meaning.** $\varphi\mapsto\varphi\circ\mathsf R_{q^{-1}}$ on $\mathcal H^\ast$. The inverse symmetry appears, so that the noise satisfies $W(f)\circ G_q=W(U_{q^{-1}}f)$ almost surely.
**Arguments.**
- `R`: the action of the symmetries on $\mathcal H$, $q\mapsto\mathsf R_q$

## `GreensCDRP.GreensFunction.Reading.IsStronglyMixing`
**Name.** Strong mixing
**Meaning.** $\mathbb P$ is a probability measure, $G$ preserves $\mathbb P$, and $\mathbb P(A\cap G^{-n}B)\to \mathbb P(A)\mathbb P(B)$ as $n\to\infty$ for all measurable $A,B$. Time is discrete: the iterates of a single map are used.
**Arguments.**
- `G`: the map $G$ whose iterates are considered

## `GreensCDRP.GreensFunction.Reading.symmetryGroup`
**Name.** Group generated by the noise symmetries
**Meaning.** The subgroup of the homeomorphisms of $\Omega$ generated by the given maps $G_q$, one for each symmetry $q$.
**Arguments.**
- `G`: the maps of $\Omega$, $q\mapsto G_q$

## `GreensCDRP.GreensFunction.Reading.SatisfiesProbabilitySpaceHypotheses`
**Name.** Complete Polish space with noise, symmetries and mixing
**Meaning.** $\Omega$ is Polish, its $\sigma$-algebra contains the Borel sets, $\mathbb P$ is a complete probability measure and $W$ is a white noise. The group generated by the maps $G_q$ preserves $\mathbb P$, also on the $\sigma$-algebra of the noise, and for each $q$ and $f$, almost surely $W(f)\circ G_q=W(U_{q^{-1}}f)$. Every nonzero shift and every shear with nonzero velocity is strongly mixing on the $\sigma$-algebra of the noise.
**Arguments.**
- `G`: the action of the symmetries on $\Omega$, $q\mapsto G_q$

## `GreensCDRP.GreensFunction.Reading.ActsOnNoise`
**Name.** A transformation of $\Omega$ acting on the noise
**Reads.** {θ} acts on the noise {W} under {P} by the map {A} of test functions
**Meaning.** A map $\theta:\Omega\to\Omega$ acts on $W$ by the transformation $A$ of test functions if, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta=W(Af)$. The exceptional event may depend on $f$. Neither measurability of $\theta$ nor invariance of $\mathbb P$ is included.
**Arguments.**
- `θ`: the map $\theta$ of the sample space
- `A`: the transformation $A$ of test functions

## `GreensCDRP.GreensFunction.Reading.OnCompletion`
**Name.** Property of the completed probability space
**Meaning.** The given property holds for the completion of $\mu$, on the completed $\sigma$-algebra of sets that differ from a measurable set by a subset of a null set.
**Arguments.**
- `μ`: the measure $\mu$ on $\Omega$ that is completed
- `F`: the property. It is applied to the completed $\sigma$-algebra and the completed measure

## `GreensCDRP.GreensFunction.Reading.productNoise`
**Name.** Noise on a product space
**Meaning.** $\widetilde W(f)(\varphi,\xi)=W(f)(\varphi)$ on $\mathcal H^\ast\times\Xi$. The second coordinate does not enter.
**Arguments.**
- `W`: the noise $W(f)(\varphi)$ on $\mathcal H^\ast$, with the test function $f$ first

## `GreensCDRP.GreensFunction.Reading.productAction`
**Name.** Symmetries on a product space
**Meaning.** $\widetilde G_q(\varphi,\xi)=(G_q\varphi,\xi)$ on $\mathcal H^\ast\times\Xi$. The second coordinate is left unchanged.
**Arguments.**
- `G`: the action of the symmetries on $\mathcal H^\ast$, $q\mapsto G_q$
- `ω`: the point $(\varphi,\xi)\in\mathcal H^\ast\times\Xi$

## `GreensCDRP.GreensFunction.Reading.HasNoiseCovariance`
**Name.** The symmetries act on the noise as in Section 2
**Meaning.** For each $f\in L^2(\mathbb R^2)$, all fixed real $u,z,r,\nu$ and each fixed $l > 0$, almost surely $W(f)\circ G=W(g)$ in each of the following cases, where the exceptional event may depend on $f$ and on the parameters: $G$ is the shift by $(-u,-z)$ and $g(t,x)=f(t+u,x+z)$; $G$ is a reflection and $g(t,x)=f(-t,x)$ or $f(t,-x)$; $G$ is the shear about $r$ with velocity $-\nu$ and $g(t,x)=f(t,x+\nu(t-r))$; $G$ is the dilation with factors $l^{-2},l^{-1}$ and $g(t,x)=l^{3/2}f(l^2t,lx)$ for $l > 0$; $G$ is the negation and $g=-f$. This concerns the noise only, not the Green's function.
**Arguments.**
- `G`: the action of the symmetries on $\Omega$, $q\mapsto G_q$

## `GreensCDRP.GreensFunction.Reading.momentWeight`
**Name.** Power $|z|^a$ with a convention for negative moments
**Meaning.** The value is $1$ if $a=0$, $\infty$ if $a < 0$ and $z\le 0$, and $|z|^a$ otherwise, in $[0,\infty]$. For a strictly positive random variable this is the usual power.
**Arguments.**
- `a`: the exponent $a$
- `z`: the number whose power is taken

## `GreensCDRP.GreensFunction.Reading.momentEnvelope`
**Name.** Moment envelope $D_{a,H,\beta}$
**Meaning.** $D_{a,H,\beta}=\sup_{0\le r\le H}\mathbb E[\mathcal Z_\beta(r,0\mid 0,0)^a]\in[0,\infty]$, for real $a$, $H\ge 0$ and real $\beta$. A negative moment is infinite if the field is nonpositive with positive probability. The definition does not say that the value is finite. Finiteness is Lemma 3.2 of the paper. The Lean argument order is $a,H,\beta$.
**Arguments.**
- `a`: the exponent $a$ of the moment
- `H`: the time horizon $H\ge 0$

## `GreensCDRP.GreensFunction.Reading.spatialExponent`
**Name.** Space Hölder exponent below $1/2-4/p$
**Meaning.** The number $\gamma\in(0,\frac12-\frac4p)$, with $p > 56$, regarded as an element of $(0,1]$.

## `GreensCDRP.GreensFunction.Reading.temporalExponent`
**Name.** Time Hölder exponent below $b-4/p$
**Meaning.** The number $\alpha\in(0,b-\frac4p)$, with $p > 56$ and $b\le 1$, regarded as an element of $(0,1]$. It is used with $b=1/14$ up to equal times and with $b=1/4$ when the times are separated.

## `GreensCDRP.GreensFunction.Reading.horizon`
**Name.** Time horizon $2T$
**Meaning.** The number $2T$ for $T\ge 0$. It is the largest elapsed time between two times in $[-T,T]$.

## `GreensCDRP.GreensFunction.Reading.strictTimeOrderedQuadruples`
**Name.** Strictly ordered pairs of space-time points
**Meaning.** The set of $(s,y,t,x)\in\mathbb R^4$ with $s < t$.

## `GreensCDRP.GreensFunction.Reading.endpointHolderSeminorm`
**Name.** Hölder seminorm in the two endpoints
**Meaning.** For $f$ on a set $\Gamma$ of points $(s,y,t,x)$, the supremum over distinct pairs of points of $|f(p)-f(p')|$ divided by $|t-t'|^\alpha+|s-s'|^\alpha+|x-x'|^\gamma+|y-y'|^\gamma$, in $[0,\infty]$. The time exponent $\alpha$ comes first and the space exponent $\gamma$ second. It is $0$ if $\Gamma$ has at most one point.
**Arguments.**
- `Γ`: the set $\Gamma$ of points $(s,y,t,x)$
- `f`: the function on $\Gamma$ whose seminorm is taken

## `GreensCDRP.GreensFunction.Reading.holderOrder`
**Name.** Hölder exponent below $b$
**Meaning.** The number $a\in(0,b)$, with $b\le 1$, regarded as an element of $(0,1]$.

## `GreensCDRP.GreensFunction.Reading.initialMeasures`
**Name.** Class $\mathcal M_{\mathrm{HE}}$ of initial measures
**Notation.** $\mathcal M_{\mathrm{HE} }$
**Meaning.** The nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Such measures are locally finite.

## `GreensCDRP.GreensFunction.Reading.InitialMeasure`
**Name.** The space $\mathcal M_{\mathrm{HE}}$
**Notation.** $\mathcal M_{\mathrm{HE} }$
**Meaning.** The class of initial measures regarded as a space. Its topology is that of vague convergence together with convergence of $\int e^{-ax^2}\mu(dx)$ for every $a > 0$.

## `GreensCDRP.GreensFunction.Reading.InitialMeasureWithZero`
**Name.** The space $\mathcal M_{\mathrm{HE}}$ with the zero measure
**Notation.** $\mathcal M_{\mathrm{HE} }\cup\{0\}$
**Meaning.** $\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$, with the topology of vague convergence together with convergence of $\int e^{-ax^2}\mu(dx)$ for every $a > 0$.

## `GreensCDRP.GreensFunction.Reading.measureTopology`
**Name.** Topology on $\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$
**Meaning.** The coarsest topology for which $\zeta\mapsto\int\varphi d\zeta$ is continuous for every $\varphi\in \mathcal C_c(\mathbb R)$ and $\zeta\mapsto\int e^{-ay^2}\zeta(dy)$ is continuous for every $a > 0$.

## `GreensCDRP.GreensFunction.Reading.initialFunctions`
**Name.** Class $\mathcal C_{\mathrm{HE}}$ of initial functions
**Notation.** $\mathcal C_{\mathrm{HE} }$
**Meaning.** The continuous functions $f:\mathbb R\to(0,\infty)$ with $\int e^{-ax^2}f(x)dx < \infty$ for every $a > 0$.

## `GreensCDRP.GreensFunction.Reading.functionTopology`
**Name.** Topology on $\mathcal C_{\mathrm{HE}}$
**Meaning.** Locally uniform convergence of $f$ and of $1/f$, together with convergence of $\int e^{-ax^2}f(x)dx$ for every $a > 0$. Precisely, it is the coarsest topology for which these maps are continuous.

## `GreensCDRP.GreensFunction.Reading.heights`
**Name.** Class $\mathcal C_{\mathrm{KPZ}}$ of initial heights
**Notation.** $\mathcal C_{\mathrm{KPZ} }$
**Meaning.** The continuous functions $f:\mathbb R\to\mathbb R$ with $\int e^{f(x)-ax^2}dx < \infty$ for every $a > 0$, that is, those with $e^f\in\mathcal C_{\mathrm{HE}}$.

## `GreensCDRP.GreensFunction.Reading.heightTopology`
**Name.** Topology on $\mathcal C_{\mathrm{KPZ}}$
**Meaning.** The topology carried over from $\mathcal C_{\mathrm{HE}}$ by the bijection $f\mapsto e^f$. Equivalently, convergence is locally uniform convergence of $f$ together with convergence of $\int e^{f(x)-ax^2}dx$ for every $a > 0$.

## `GreensCDRP.GreensFunction.Reading.InitialFunction`
**Name.** The space $\mathcal C_{\mathrm{HE}}$
**Notation.** $\mathcal C_{\mathrm{HE} }$
**Meaning.** The class of initial functions regarded as a space, with locally uniform convergence of $f$ and $1/f$ and convergence of all Gaussian integrals.

## `GreensCDRP.GreensFunction.Reading.Height`
**Name.** The space $\mathcal C_{\mathrm{KPZ}}$
**Notation.** $\mathcal C_{\mathrm{KPZ} }$
**Meaning.** The class of initial heights regarded as a space, with the topology carried over from $\mathcal C_{\mathrm{HE}}$ by $f\mapsto e^f$.

## `GreensCDRP.GreensFunction.Reading.initialTopology`
**Name.** Topology on $\mathcal M_{\mathrm{HE}}$
**Meaning.** The subspace topology that $\mathcal M_{\mathrm{HE}}$ inherits from $\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$.

## `GreensCDRP.GreensFunction.Reading.OrderedTimes`
**Name.** Ordered pairs of times
**Meaning.** The set of $(s,t)\in\mathbb R^2$ with $s\le t$, including $s=t$.

## `GreensCDRP.GreensFunction.Reading.PositiveTimes`
**Name.** Strictly ordered pairs of times
**Meaning.** The set of $(s,t)\in\mathbb R^2$ with $s < t$.

## `GreensCDRP.GreensFunction.Reading.IsTestFamily`
**Name.** Test functions for the metric on $\mathcal M_{\mathrm{HE}}$
**Meaning.** A sequence $(\varphi_j)_{j\ge 0}$ of nonnegative functions in $\mathcal C_c(\mathbb R)$ such that, for every integer $k\ge 1$, every continuous $f\ge 0$ supported in $[-k,k]$ and every $\varepsilon > 0$, some $\varphi_j$ is supported in $[-k,k]$ and satisfies $|\varphi_j-f| < \varepsilon$ everywhere. The paper asks only for density in the supremum norm. The condition on supports is additional.
**Arguments.**
- `φ`: the sequence $j\mapsto\varphi_j$ of test functions

## `GreensCDRP.GreensFunction.Reading.measureDistance`
**Name.** Metric $d_{\mathcal M_{\mathrm{HE}}}$
**Notation.** $d^{ {φ} }_{\mathcal M_{\mathrm{HE} } }({ζ},{η})$
**Meaning.** $d_{\mathcal M_{\mathrm{HE}}}(\zeta,\eta)=\sum_{j\ge 1}2^{-j}\left(1\wedge\left|\int\varphi_jd\zeta-\int\varphi_jd\eta\right|\right)+\sum_{m\ge 1}2^{-m}\left(1\wedge\left|\int e^{-y^2/m}\zeta(dy)-\int e^{-y^2/m}\eta(dy)\right|\right)$. It depends on the chosen sequence of test functions. In Lean both sums are indexed from $0$. The test functions are $\varphi_0,\varphi_1,\dots$, and $\varphi_j$ has weight $2^{-(j+1)}$.
**Arguments.**
- `φ`: the chosen sequence of test functions
- `ζ`: the first measure
- `η`: the second measure

## `GreensCDRP.GreensFunction.Reading.functionDistance`
**Name.** Metric $d_{\mathcal C_{\mathrm{HE}}}$
**Notation.** $d_{\mathcal C_{\mathrm{HE} } }({f},{g})$
**Meaning.** $d_{\mathcal C_{\mathrm{HE}}}(f,g)=\sum_{m\ge 1}2^{-m}\left(1\wedge\sup_{|x|\le m}\left[|f-g|+\left|\frac1f-\frac1g\right|\right](x)\right)+\sum_{m\ge 1}2^{-m}\left(1\wedge\left|\int e^{-y^2/m}(f(y)-g(y))dy\right|\right)$. In Lean both sums are indexed from $0$, with the same terms.
**Arguments.**
- `f`: the first function
- `g`: the second function

## `GreensCDRP.GreensFunction.Reading.admissiblePairs`
**Name.** Admissible pairs of endpoint measures, $\mathcal M_{\mathrm{HE}}^2(p)$
**Notation.** $\mathcal M_{\mathrm{HE} }^2({p})$
**Meaning.** The pairs $(\mu,\zeta)$ of measures in $\mathcal M_{\mathrm{HE}}$ with $\iint e^{-a(w-z)^2}(1+|w|^p+|z|^p)\mu(dw)\zeta(dz) < \infty$ for every $a > 0$, for real $p\ge 0$. The initial measure comes first and the terminal measure second. The polymer results use $p=4$.
**Arguments.**
- `p`: the exponent $p$ of the polynomial weight

## `GreensCDRP.GreensFunction.Reading.TendstoVaguely`
**Name.** Vague convergence of measures
**Reads.** {μs} converges vaguely to {μ}
**Meaning.** $\mu_n$ and $\mu$ are locally finite and $\int\varphi d\mu_n\to\int\varphi d\mu$ for every $\varphi\in \mathcal C_c(\mathbb R)$. Integrability of the test functions is recorded explicitly.
**Arguments.**
- `μs`: the sequence $n\mapsto\mu_n$
- `μ`: the limit $\mu$

## `GreensCDRP.GreensFunction.Reading.variation`
**Name.** Variation measure $|\mu-\zeta|$ of a difference
**Notation.** $|{μ}-{ζ}|$
**Meaning.** For locally finite measures $\mu,\zeta$ on $\mathbb R$, $|\mu-\zeta|=\sup_M\left|\mu|_{[-M,M]}-\zeta|_{[-M,M]}\right|$ over integers $M\ge 0$, where each term is the variation of a finite signed measure and the supremum is an increasing limit. The difference $\mu-\zeta$ itself need not be a signed measure.
**Arguments.**
- `μ`: the first measure of the difference $\mu-\zeta$
- `ζ`: the measure that is subtracted

## `GreensCDRP.GreensFunction.Reading.endpointVariation`
**Name.** Variation measure $|\mu-\zeta|$ for initial measures
**Notation.** $|{μ}-{ζ}|$
**Meaning.** The variation measure of the difference of two measures in $\mathcal M_{\mathrm{HE}}$, defined through restrictions to $[-M,M]$.
**Arguments.**
- `μ`: the first measure of the difference $\mu-\zeta$
- `ζ`: the measure that is subtracted

## `GreensCDRP.GreensFunction.Reading.pathVariation`
**Name.** Total variation norm $\lVert M-N\rVert_{TV}$ of two path laws
**Notation.** $\|{M}-{N}\|_{TV}$
**Meaning.** The total mass $|M-N|(\mathcal C([s,t],\mathbb R))$ of the variation of the signed measure $M-N$. With this convention the norm is at most $2$, and half of it is the largest value of $|M(A)-N(A)|$.
**Arguments.**
- `M`: the first path law
- `N`: the path law that is subtracted

## `GreensCDRP.GreensFunction.Reading.positivePartKernel`
**Name.** Green's function with values in $[0,\infty]$
**Notation.** $Z^{ {z},+}_{ {β} }({t},{x}\mid {s},{y})$
**Meaning.** $\max(Z_\beta(t,x\mid s,y),0)$, regarded as an element of $[0,\infty]$. For a strictly positive field this is $Z_\beta(t,x\mid s,y)$. It is defined for $s < t$, with Lean argument order $\beta,s,y,t,x$.

## `GreensCDRP.GreensFunction.Reading.superposition`
**Name.** Solution with initial measure $\mu$, $Z_\beta(t,x\mid s;\mu)$
**Notation.** $Z^{ {z} }_{ {β} }({t},{x}\mid {s};{μ})$
**Meaning.** $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)\in[0,\infty]$, for $s < t$ and any Borel measure $\mu$. The Lean argument order is $\beta,s,t,x$, then $\mu$.

## `GreensCDRP.GreensFunction.Reading.terminalSuperposition`
**Name.** Solution with terminal measure $\zeta$, $Z_\beta(t;\zeta\mid s,y)$
**Notation.** $Z^{ {z} }_{ {β} }({t};{ζ}\mid {s},{y})$
**Meaning.** $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)\in[0,\infty]$, for $s < t$ and any Borel measure $\zeta$. The Lean argument order is $\beta,s,t,y$, then $\zeta$.

## `GreensCDRP.GreensFunction.Reading.partition`
**Name.** Partition function $Z_\beta(t;\zeta\mid s;\mu)$
**Notation.** $Z^{ {z} }_{ {β} }({t};{ζ}\mid {s};{μ})$
**Meaning.** $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)\in[0,\infty]$, for $s < t$. In Lean the initial measure $\mu$ comes before the terminal measure $\zeta$, the opposite of the order in the paper's notation.

## `GreensCDRP.GreensFunction.Reading.explosionThreshold`
**Name.** Supremum of the Gaussian rates at which an endpoint integral diverges
**Meaning.** $\sup\lbrace a > 0:\int e^{-ay^2}\mu(dy)=\infty\ \text{or}\ \int e^{-ax^2}\zeta(dx)=\infty\rbrace\in[0,\infty]$. The value is $0$ if both integrals are finite for every $a > 0$.
**Arguments.**
- `μ`: the initial measure $\mu$
- `ζ`: the terminal measure $\zeta$

## `GreensCDRP.GreensFunction.Reading.strictTimeOrderedTriples`
**Name.** Strictly ordered times with one space coordinate
**Meaning.** The set of $(s,t,x)\in\mathbb R^3$ with $s < t$. Both times come before the space coordinate.

## `GreensCDRP.GreensFunction.Reading.timeSpaceTripleGapBox`
**Name.** Bounded box of triples with separated times
**Meaning.** The set of $(s,t,x)$ with $s < t$, $s,t\in[-T,T]$, $x\in[-K,K]$ and $t-s\ge\delta$.

## `GreensCDRP.GreensFunction.Reading.solutionSeminorm`
**Name.** Hölder seminorm in $(s,t,x,\beta)$
**Meaning.** The supremum over distinct pairs of points of $|f(p)-f(p')|$ divided by $|t-t'|^\alpha+|s-s'|^\alpha+|x-x'|^\gamma+|\beta-\beta'|^\eta$, in $[0,\infty]$. The exponents come in the order time, space, inverse temperature.
**Arguments.**
- `Γ`: the set $\Gamma$ of points $(s,t,x,\beta)$, written as $((s,t,x),\beta)$
- `f`: the function on $\Gamma$ whose seminorm is taken

## `GreensCDRP.GreensFunction.Reading.solutionBox`
**Name.** Domain for the Hölder estimates of solutions
**Meaning.** The set of $(s,t,x,\beta)$ with $s < t$, $s,t\in[-T,T]$, $t-s\ge\delta$, $x\in[-K,K]$ and $\beta\in[-B,B]$.

## `GreensCDRP.GreensFunction.Reading.forwardMass`
**Name.** Solution with an initial measure on the box
**Meaning.** $(s,t,x,\beta)\mapsto Z_\beta(t,x\mid s;\mu)$ on the box of separated times, with values in $[0,\infty]$.
**Arguments.**
- `p`: the point $((s,t,x),\beta)$ of the box

## `GreensCDRP.GreensFunction.Reading.backwardMass`
**Name.** Solution with a terminal measure on the box
**Meaning.** $(s,t,y,\beta)\mapsto Z_\beta(t;\zeta\mid s,y)$ on the box of separated times, with values in $[0,\infty]$.
**Arguments.**
- `p`: the point $((s,t,y),\beta)$ of the box

## `GreensCDRP.GreensFunction.Reading.positivePartMeasure`
**Name.** Measure with density $f^+$
**Meaning.** The measure $\max(f(x),0)dx$ on $\mathbb R$. The positive part is a convention for functions that take negative values.
**Arguments.**
- `f`: the function whose positive part is the density

## `GreensCDRP.GreensFunction.Reading.densityMeasure`
**Name.** Measure $f(x)dx$
**Meaning.** The measure on $\mathbb R$ with density $f$ with respect to Lebesgue measure, for a Borel function $f\ge 0$.
**Arguments.**
- `f`: the density

## `GreensCDRP.GreensFunction.Reading.initialDensity`
**Name.** Measure of an initial function
**Meaning.** The measure $f(x)dx$ for $f\in\mathcal C_{\mathrm{HE}}$.
**Arguments.**
- `f`: the density, a function in $\mathcal C_{\mathrm{HE}}$

## `GreensCDRP.GreensFunction.Reading.exponentialMeasure`
**Name.** Measure $e^{f(x)}dx$
**Meaning.** The measure with density $e^f$ with respect to Lebesgue measure, for a Borel function $f:\mathbb R\to\mathbb R$.
**Arguments.**
- `f`: the function $f$ in the density $e^f$

## `GreensCDRP.GreensFunction.Reading.initialMeasureEvolution`
**Name.** Evolution of a measure forward in time
**Meaning.** The measure $Z_\beta(t,x\mid s;\mu)dx$ if $s < t$, and $\mu$ itself if $s=t$.
**Arguments.**
- `st`: the pair $(s,t)$ of times with $s\le t$

## `GreensCDRP.GreensFunction.Reading.terminalMeasureEvolution`
**Name.** Evolution of a measure backward in time
**Meaning.** The measure $Z_\beta(t;\zeta\mid s,y)dy$ if $s < t$, and $\zeta$ itself if $s=t$.
**Arguments.**
- `st`: the pair $(s,t)$ of times with $s\le t$

## `GreensCDRP.GreensFunction.Reading.asymptoticSlopeClass`
**Name.** Heights with asymptotic slopes, $H(\lambda_-,\lambda_+)$
**Notation.** $H({lm},{lp})$
**Meaning.** The Borel measurable, locally bounded functions $f:\mathbb R\to\mathbb R$ with $f(x)/x\to\lambda_-$ as $x\to-\infty$ and $f(x)/x\to\lambda_+$ as $x\to+\infty$. The slope at $-\infty$ comes first.
**Arguments.**
- `lm`: the slope $\lambda_-$ at $-\infty$
- `lp`: the slope $\lambda_+$ at $+\infty$

## `GreensCDRP.GreensFunction.Reading.HasSemigroupLaw`
**Name.** Semigroup property of superposition
**Meaning.** For every locally finite measure $\mu$, all $s < r < t$ and all $x,y,\beta$, as identities in $[0,\infty]$: $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid r,z)Z_\beta(r,z\mid s;\mu)dz$ and $Z_\beta(t;\mu\mid s,y)=\int Z_\beta(t;\mu\mid r,z)Z_\beta(r,z\mid s,y)dz$.
**Arguments.**
- `field`: a strictly positive realization of the normalized Green field $\mathcal Z$

## `GreensCDRP.GreensFunction.Reading.HasFunctionTrace`
**Name.** Initial functions are attained locally uniformly
**Meaning.** Both superpositions of $g(x)dx$ are finite for every $g\in\mathcal C_{\mathrm{HE}}$. For all $B,K,T > 0$ and $f\in\mathcal C_{\mathrm{HE}}$, both superpositions of $g(x)dx$ at the point $x$ converge to $f(x)$ as $t-s\downarrow 0$ and $d_{\mathcal C_{\mathrm{HE}}}(f,g)\to 0$, uniformly over $s,t\in[-T,T]$, $x\in[-K,K]$ and $\beta\in[-B,B]$.

## `GreensCDRP.GreensFunction.Reading.HasMeasureTrace`
**Name.** Initial measures are attained against Gaussian-dominated functions
**Meaning.** Let $f$ be continuous with $0\le f(x)\le Ae^{-ax^2}$ for some $A,a > 0$. For all $T,B > 0$ and $\mu\in\mathcal M_{\mathrm{HE}}$, $f$ is $\mu$-integrable, and $\iint f(x)Z_\beta(t,x\mid s,y)dx\zeta(dy)$ and $\iint f(y)Z_\beta(t,x\mid s,y)dy\zeta(dx)$ are finite for $\zeta\in\mathcal M_{\mathrm{HE}}$ and converge to $\int fd\mu$ as $t-s\downarrow 0$ and $d_{\mathcal M_{\mathrm{HE}}}(\mu,\zeta)\to 0$, uniformly over $s,t\in[-T,T]$ and $\beta\in[-B,B]$. This holds for every admissible choice of the test functions in $d_{\mathcal M_{\mathrm{HE}}}$. The rate may depend on that choice.

## `GreensCDRP.GreensFunction.Reading.IsMeasureFlow`
**Name.** Forward and backward evolution of measures
**Meaning.** Two maps $F,G$ from $(\beta,\mu,(s,t))$ with $s\le t$ to $\mathcal M_{\mathrm{HE}}$. $F$ is the measure $Z_\beta(t,x\mid s;\mu)dx$ and $G$ is $Z_\beta(t;\mu\mid s,y)dy$ for $s < t$. Both equal $\mu$ for $s=t$.
**Arguments.**
- `F`: the evolution forward in time, a function of $(\beta,\mu,(s,t))$
- `G`: the evolution backward in time, a function of $(\beta,\mu,(s,t))$

## `GreensCDRP.GreensFunction.Reading.IsDensityFlow`
**Name.** Evolution from measures to densities
**Meaning.** Two maps $F,G$ from $(\beta,\mu,(s,t))$ with $s < t$ to $\mathcal C_{\mathrm{HE}}$: $F$ is the function $x\mapsto Z_\beta(t,x\mid s;\mu)$ and $G$ is $y\mapsto Z_\beta(t;\mu\mid s,y)$.
**Arguments.**
- `F`: the evolution forward in time, a function of $(\beta,\mu,(s,t))$
- `G`: the evolution backward in time, a function of $(\beta,\mu,(s,t))$

## `GreensCDRP.GreensFunction.Reading.IsFunctionFlow`
**Name.** Forward and backward evolution of functions
**Meaning.** Two maps $F,G$ from $(\beta,f,(s,t))$ with $s\le t$ to $\mathcal C_{\mathrm{HE}}$. For $s < t$ they are $x\mapsto Z_\beta(t,x\mid s;f)$ and $y\mapsto Z_\beta(t;f\mid s,y)$, with $f$ standing for the measure $f(x)dx$. Both equal $f$ for $s=t$.
**Arguments.**
- `F`: the evolution forward in time, a function of $(\beta,f,(s,t))$
- `G`: the evolution backward in time, a function of $(\beta,f,(s,t))$

## `GreensCDRP.GreensFunction.Reading.forwardHeight`
**Name.** KPZ height forward in time, $h_\beta(t,x\mid s;f)$
**Notation.** $h^{ {z} }_{ {β} }({t},{x}\mid {s};{f})$
**Meaning.** $x\mapsto\log Z_\beta(t,x\mid s;e^f)$ for $s < t$. The definition requires that $Z_\beta(t,x\mid s;e^f)$ be strictly positive and finite for every $x$.
**Arguments.**
- `f`: the initial height $f$, at time $s$

## `GreensCDRP.GreensFunction.Reading.backwardHeight`
**Name.** KPZ height backward in time, $h_\beta(t;f\mid s,y)$
**Notation.** $h^{ {z} }_{ {β} }({t};{f}\mid {s},{y})$
**Meaning.** $y\mapsto\log Z_\beta(t;e^f\mid s,y)$ for $s < t$. The definition requires that $Z_\beta(t;e^f\mid s,y)$ be strictly positive and finite for every $y$.
**Arguments.**
- `f`: the terminal height $f$, at time $t$

## `GreensCDRP.GreensFunction.Reading.IsHeightFlow`
**Name.** Evolution of heights
**Meaning.** A map $F$ from $(\beta,f,(s,t))$ with $s\le t$ to $\mathcal C_{\mathrm{KPZ}}$, equal to $x\mapsto\log Z_\beta(t,x\mid s;e^f)$ for $s < t$ and to $f$ for $s=t$. The solution $Z_\beta(t,x\mid s;e^f)$ is required to be strictly positive and finite.
**Arguments.**
- `F`: the evolution of heights, a function of $(\beta,f,(s,t))$

## `GreensCDRP.GreensFunction.Reading.pathHolderSeminorm`
**Name.** Hölder seminorm of a path
**Meaning.** $\sup_{u\ne v}|X_u-X_v|/|u-v|^\eta\in[0,\infty]$ over $u,v\in[s,t]$, for $\eta\in(0,1]$.
**Arguments.**
- `η`: the Hölder exponent $\eta$ of the path
- `X`: the path $X$ on $[s,t]$

## `GreensCDRP.GreensFunction.Reading.bridgeMarginal`
**Name.** Interior marginals of the point-to-point polymer
**Meaning.** For $t_0 < t_1 < \dots < t_{k+1}$, the measure on $\mathbb R^k$ with density $\prod_{i=0}^kZ_\beta(t_{i+1},x_{i+1}\mid t_i,x_i)/Z_\beta(t_{k+1},x\mid t_0,y)$ at $(x_1,\dots,x_k)$, where $x_0=y$ and $x_{k+1}=x$. The definition requires that all normalized factors be strictly positive. In Lean the starting position $y$ comes before the terminal position $x$.
**Arguments.**
- `y`: the starting position, at time $t_0$
- `x`: the terminal position, at time $t_{k+1}$
- `τ`: the times $t_0 < t_1 < \dots < t_{k+1}$, both endpoints included

## `GreensCDRP.GreensFunction.Reading.IsPointPolymer`
**Name.** Point-to-point polymer law $Q^\beta_{(s,y),(t,x)}$
**Reads.** {Q} is the polymer law from $({s},{y})$ to $({t},{x})$ in the field {z} at inverse temperature {β}
**Meaning.** A probability measure on $\mathcal C([s,t],\mathbb R)$ such that, for all $k\ge 0$ and $s=t_0 < t_1 < \dots < t_k < t_{k+1}=t$, the law of $(X_{t_1},\dots,X_{t_k})$ has density $\prod_{i=0}^kZ_\beta(t_{i+1},x_{i+1}\mid t_i,x_i)/Z_\beta(t,x\mid s,y)$, with $x_0=y$ and $x_{k+1}=x$. The definition also requires every value of $\mathcal Z_\beta$ entering these densities to be strictly positive. Only interior times are prescribed. That $X_s=y$ and $X_t=x$ almost surely is a theorem.
**Arguments.**
- `Q`: the path law that is claimed to be the polymer

## `GreensCDRP.GreensFunction.Reading.IsMeasurePolymer`
**Name.** Mixture of point-to-point polymers
**Reads.** {M} is the mixture of the point-to-point laws {Q} over the endpoint measures {μ} at time {s} and {ζ} at time {t} in the field {z} at inverse temperature {β}
**Meaning.** For $(\mu,\zeta)\in\mathcal M_{\mathrm{HE}}^2(4)$ and the point-to-point laws $Q_{y,x}$ from $(s,y)$ to $(t,x)$, $M$ is the probability measure on paths with $M(A)=Z_\beta(t;\zeta\mid s;\mu)^{-1}\iint Z_\beta(t,x\mid s,y)Q_{y,x}(A)\zeta(dx)\mu(dy)$ for every Borel $A$. The definition includes $0 < Z_\beta(t;\zeta\mid s;\mu) < \infty$ and measurability of $(y,x)\mapsto Q_{y,x}(A)$. In Lean the family $Q$ is indexed by the starting position first.
**Arguments.**
- `Q`: the point-to-point laws $(y,x)\mapsto Q_{y,x}$, starting position first
- `M`: the path law that is claimed to be the polymer

## `GreensCDRP.GreensFunction.Reading.IsMeasurePolymerLaw`
**Name.** Measure-to-measure polymer law $Q^\beta_{(s;\mu),(t;\zeta)}$
**Reads.** {M} is the polymer law from the measure {μ} at time {s} to the measure {ζ} at time {t} in the field {z} at inverse temperature {β}
**Meaning.** The mixture of the point-to-point polymer laws over initial measure $\mu$ and terminal measure $\zeta$, for some choice of the point-to-point laws. That choice is unique almost surely. The definition includes the condition $(\mu,\zeta)\in\mathcal M_{\mathrm{HE}}^2(4)$. This condition holds whenever both measures are in $\mathcal M_{\mathrm{HE}}$ and one of them is a point mass (Remark 2.4). The initial measure comes first.
**Arguments.**
- `M`: the path law that is claimed to be the polymer

## `GreensCDRP.GreensFunction.Reading.mixedMarginal`
**Name.** Joint marginals of the measure-to-measure polymer
**Meaning.** For $s=t_0 < \dots < t_{k+1}=t$, the measure on $\mathbb R^{k+2}$ equal to $\prod_{i=0}^kZ_\beta(t_{i+1},x_{i+1}\mid t_i,x_i)/Z_\beta(t;\zeta\mid s;\mu)$ times $\mu(dx_0)dx_1\cdots dx_k\zeta(dx_{k+1})$. Both endpoints are included. The definition requires an admissible pair and $0 < Z_\beta(t;\zeta\mid s;\mu) < \infty$.
**Arguments.**
- `τ`: the times $s=t_0 < t_1 < \dots < t_{k+1}=t$

## `GreensCDRP.GreensFunction.Reading.IsBoundedBorelTest`
**Name.** Bounded Borel function
**Meaning.** A Borel measurable function $f:X\to\mathbb R$ with $\sup|f| < \infty$.
**Arguments.**
- `f`: the function that is claimed to be bounded and Borel

## `GreensCDRP.GreensFunction.Reading.HasSegmentConditionalLaw`
**Name.** Conditional law of a path segment
**Meaning.** For $s < u < v < t$, a path law $M$ on $[s,t]$ and laws $Q_{a,b}$ on $\mathcal C([u,v],\mathbb R)$: for every bounded Borel $F$, $E^M[F(X|_{[u,v]})\mid X_r,\ r\in[s,u]\cup[v,t]]=E^{Q_{X_u,X_v}}[F]$ almost surely under $M$. The right side is required to be measurable with respect to the path outside $(u,v)$.
**Arguments.**
- `M`: the law of the whole path on $[s,t]$
- `Q`: the laws $(a,b)\mapsto Q_{a,b}$ on paths over $[u,v]$, used with $a=X_u$ and $b=X_v$

## `GreensCDRP.GreensFunction.Reading.IsContinuousCompactlySupportedTest`
**Name.** Function in $\mathcal C_c(\mathbb R)$
**Meaning.** A continuous function $f:\mathbb R\to\mathbb R$ with compact support.
**Arguments.**
- `f`: the function that is claimed to be continuous with compact support

## `GreensCDRP.GreensFunction.Reading.Interior`
**Name.** Parameters with $r$ strictly between the two times
**Meaning.** The set of $(\beta,s,t,x)\in\mathbb R^4$ with $s < r < t$. The last coordinate is the position of the point endpoint.
**Arguments.**
- `r`: the time $r$ of observation

## `GreensCDRP.GreensFunction.Reading.ForwardBoundary`
**Name.** Parameters $(\beta,s,y)$ with $s\le r$ and $s < t$
**Meaning.** For fixed $r$ and terminal time $t$, the set of $(\beta,s,y)\in\mathbb R^3$ with $s\le r$ and $s < t$. The case $s=r$ is included when $r < t$.
**Arguments.**
- `r`: the time $r$ of observation

## `GreensCDRP.GreensFunction.Reading.BackwardBoundary`
**Name.** Parameters $(\beta,t,x)$ with $t\ge r$ and $s < t$
**Meaning.** For fixed initial time $s$ and fixed $r$, the set of $(\beta,t,x)\in\mathbb R^3$ with $t\ge r$ and $s < t$. The case $t=r$ is included when $s < r$.
**Arguments.**
- `r`: the time $r$ of observation

## `GreensCDRP.GreensFunction.Reading.observe`
**Name.** Function of the path at one time
**Meaning.** $X\mapsto f(X_r)$ for $r\in[s,t]$.
**Arguments.**
- `f`: the test function $f$
- `r`: the time $r\in[s,t]$ of observation
- `X`: the path $X$

## `GreensCDRP.GreensFunction.Reading.weylChamber`
**Name.** Weyl chamber $\mathbb W_n$
**Notation.** $\mathbb W_{ {n} }$
**Meaning.** The set of $x\in\mathbb R^n$ with $x_1 < \dots < x_n$.
**Arguments.**
- `n`: the number of points

## `GreensCDRP.GreensFunction.Reading.greenDeterminant`
**Name.** Determinant of the Green's function
**Meaning.** $\det[Z_\beta(t,x_j\mid s,y_i)]_{i,j=1}^n$, with starting points indexing rows and terminal points indexing columns. In Lean the starting vector $y$ comes before the terminal vector $x$.
**Arguments.**
- `y`: the starting positions $y_1,\dots,y_n$
- `x`: the terminal positions $x_1,\dots,x_n$

## `GreensCDRP.GreensFunction.Reading.IsStrictlyTotallyPositive`
**Name.** Strict total positivity
**Reads.** the Green's function of {z} is strictly totally positive
**Meaning.** $\det[Z_\beta(t,x_j\mid s,y_i)]_{i,j=1}^n > 0$ for all $n\ge 1$, $s < t$, $\beta\in\mathbb R$, $x_1 < \dots < x_n$ and $y_1 < \dots < y_n$.

## `GreensCDRP.GreensFunction.Reading.IsStochasticallyDominated`
**Name.** Stochastic order of path laws
**Reads.** {P} is stochastically dominated by {Q}
**Meaning.** $P$ and $Q$ are probability measures on $\mathcal C([s,t],\mathbb R)$ with $\int FdP\le\int FdQ$ for every bounded continuous $F$ that is increasing for the pointwise order of paths. The smaller law comes first.
**Arguments.**
- `P`: the smaller law
- `Q`: the larger law

## `GreensCDRP.GreensFunction.Reading.inverseDifference`
**Name.** Distance $|1/a-1/b|$ in $[0,\infty]$
**Meaning.** $(1/a-1/b)^++(1/b-1/a)^+$ for $a,b\in[0,\infty]$, with $1/0=\infty$ and $1/\infty=0$. For finite positive $a,b$ this is $|1/a-1/b|$.
**Arguments.**
- `a`: the first number
- `b`: the second number

## `GreensCDRP.GreensFunction.Reading.variationBound`
**Name.** Bound for the total variation of two polymer laws
**Meaning.** With $Z(\zeta;\mu)=Z_\beta(t;\zeta\mid s;\mu)$, the sum of $Z(|\zeta_2-\zeta_1|;\mu_1)/Z(\zeta_1;\mu_1)$, $Z(\zeta_2;\mu_1)|1/Z(\zeta_1;\mu_1)-1/Z(\zeta_2;\mu_1)|$, $Z(\zeta_2;|\mu_2-\mu_1|)/Z(\zeta_2;\mu_1)$ and $Z(\zeta_2;\mu_2)|1/Z(\zeta_2;\mu_1)-1/Z(\zeta_2;\mu_2)|$. If $Z(\zeta_2;\mu_1)=\infty$ the value is set to $\infty$.
**Arguments.**
- `μ₁`: the initial measure of the first polymer
- `ζ₁`: the terminal measure of the first polymer
- `μ₂`: the initial measure of the second polymer
- `ζ₂`: the terminal measure of the second polymer

## `GreensCDRP.GreensFunction.Reading.timeSpaceBox`
**Name.** Bounded box of ordered endpoints
**Meaning.** The set of $(s,y,t,x)$ with $s\le t$, $s,t\in[-T,T]$ and $x,y\in[-K,K]$. Equal times are included.

## `GreensCDRP.GreensFunction.Reading.fixedSeminorm`
**Name.** Hölder seminorm at fixed $\beta$ up to equal times
**Meaning.** The Hölder seminorm of $(s,y,t,x)\mapsto \mathcal Z_\beta(t,x\mid s,y)$ over $s\le t$ in $[-T,T]$ and $x,y\in[-K,K]$, with exponent $\alpha$ in the times and $\gamma$ in the space variables.

## `GreensCDRP.GreensFunction.Reading.timeSpaceGapBox`
**Name.** Bounded box of endpoints with separated times
**Meaning.** The set of $(s,y,t,x)$ with $s < t$, $t-s\ge\delta$, $s,t\in[-T,T]$ and $x,y\in[-K,K]$.

## `GreensCDRP.GreensFunction.Reading.gapSeminorm`
**Name.** Hölder seminorm at fixed $\beta$ with separated times
**Meaning.** The Hölder seminorm of $(s,y,t,x)\mapsto \mathcal Z_\beta(t,x\mid s,y)$ over $s,t\in[-T,T]$ with $t-s\ge\delta$ and $x,y\in[-K,K]$, with exponent $\alpha$ in the times and $\gamma$ in the space variables.

## `GreensCDRP.GreensFunction.Reading.fixedTemperaturePowerSup`
**Name.** Supremum of a power of the field at fixed $\beta$
**Meaning.** $\sup|\mathcal Z_\beta(t,x\mid s,y)|^a\in[0,\infty]$ over $s\le t$ in $[-T,T]$ and $x,y\in[-K,K]$, for real $a$. A negative power of $0$ is $\infty$.
**Arguments.**
- `a`: the exponent $a$

## `GreensCDRP.GreensFunction.Reading.windowPowerSup`
**Name.** Supremum of a power of the field over a range of $\beta$
**Meaning.** $\sup|\mathcal Z_\beta(t,x\mid s,y)|^a\in[0,\infty]$ over $s\le t$ in $[-T,T]$, $x,y\in[-K,K]$ and $\beta\in[-B,B]$, for real $a$. A negative power of $0$ is $\infty$.
**Arguments.**
- `a`: the exponent $a$

## `GreensCDRP.GreensFunction.Reading.jointSeminorm`
**Name.** Hölder seminorm in the endpoints and $\beta$
**Meaning.** The supremum over distinct pairs of points $(s,y,t,x,\beta)$ of $|f(p)-f(p')|$ divided by $|t-t'|^\alpha+|s-s'|^\alpha+|x-x'|^\gamma+|y-y'|^\gamma+|\beta-\beta'|^\eta$, in $[0,\infty]$. The exponents come in the order time, space, inverse temperature.
**Arguments.**
- `Γ`: the set $\Gamma$ of points $(s,y,t,x,\beta)$, written as $((s,y,t,x),\beta)$
- `f`: the function on $\Gamma$ whose seminorm is taken

## `GreensCDRP.GreensFunction.Reading.reciprocal`
**Name.** Reciprocal with values in $[0,\infty]$
**Meaning.** $1/z$ if $z > 0$, and $\infty$ if $z\le 0$.
**Arguments.**
- `z`: the number whose reciprocal is taken

## `GreensCDRP.GreensFunction.Reading.radius`
**Name.** Window size $T\ge 1$
**Meaning.** The number $T\ge 1$ regarded as a positive real number.

## `GreensCDRP.GreensFunction.Reading.strictRadius`
**Name.** Window size $T > 1$
**Meaning.** The number $T > 1$ regarded as a positive real number.

## `GreensCDRP.GreensFunction.Reading.JointlyContinuous`
**Name.** Joint continuity in $\beta$, data and times
**Meaning.** Continuity of a map from $\mathbb R\times X\times A$, with the product topology, to $Y$, where $X$ and $Y$ carry the stated topologies. $A$ is the set of times $s\le t$ or $s < t$.
**Arguments.**
- `tX`: the topology on $X$
- `tY`: the topology on $Y$
- `F`: the map from $\mathbb R\times X\times A$ to $Y$

## `GreensCDRP.GreensFunction.Reading.orderedEndpoints`
**Name.** Strictly ordered endpoints as ordered endpoints
**Meaning.** The point $(s,y,t,x)$ with $s < t$, regarded as a point of the set $s\le t$ on which the normalized field is defined.
**Arguments.**
- `q`: the point $(s,y,t,x)$ with $s < t$

## `GreensCDRP.GreensFunction.Reading.windowSup`
**Name.** Supremum of the field over a window
**Meaning.** $\sup|\mathcal Z_\beta(t,x\mid s,y)|$ over $s\le t$ in $[-T,T]$, $x,y\in[-K,K]$ and $\beta\in[-B,B]$, in $[0,\infty]$.

## `GreensCDRP.GreensFunction.Reading.windowReciprocalSup`
**Name.** Supremum of the reciprocal field over a window
**Meaning.** $\sup \mathcal Z_\beta(t,x\mid s,y)^{-1}$ over $s\le t$ in $[-T,T]$, $x,y\in[-K,K]$ and $\beta\in[-B,B]$, in $[0,\infty]$. It is $\infty$ if the field takes a value $\le 0$ there.

## `GreensCDRP.GreensFunction.Reading.windowSeminorm`
**Name.** Hölder seminorm over a window with separated times
**Meaning.** The Hölder seminorm of $\mathcal Z$ in $(s,y,t,x,\beta)$ over $s,t\in[-T,T]$ with $t-s\ge\delta$, $x,y\in[-K,K]$ and $\beta\in[-B,B]$, with exponents $\alpha$ in the times, $\gamma$ in the space variables and $\eta$ in $\beta$. The Lean argument order is $T,K,B,\delta$, then $\alpha,\gamma,\eta$.
