# Statements: the Green's function and the continuum directed polymer

**[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp)** shows these statements beside the Lean text. This file is their source.

Alberts, Janjigian, Rassoul-Agha and Seppäläinen, *The Green's function of the parabolic Anderson model and the continuum directed polymer*, arXiv:2208.11255v3. Result numbers are those of the arXiv version.

Throughout, $\rho(t,x)=(2\pi t)^{-1/2}e^{-x^2/(2t)}$ for $t > 0$ and $\rho(t,x)=0$ for $t \le 0$. A path starts at $(s,y)$ and ends at $(t,x)$. $\mathcal Z_\beta(t,x\mid s,y)$ is the normalized Green field, defined for $s \le t$, and $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ is the Green's function, defined for $s < t$. Superposition is written

$$Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy),\qquad Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx),\qquad Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx).$$

## `GreensCDRP.GreensFunction.Reading.initialMeasures_polish_with_zero`
**Paper.** Lemma D.1
**Title.** The space of initial measures is Polish
**In words.** Measures with finite Gaussian integrals, together with the zero measure, form a Polish space when convergence means vague convergence plus convergence of all Gaussian integrals.
**Statement.** Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$, and let $\overline 0$ be the zero measure. Give $\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$ the coarsest topology for which the maps $\zeta\mapsto\int\psi d\zeta$, $\psi\in \mathcal C_c(\mathbb R)$, and $\zeta\mapsto\int e^{-ay^2}\zeta(dy)$, $a > 0$, are all continuous. Then:

- every $\psi\in \mathcal C_c(\mathbb R)$ is integrable with respect to every $\zeta\in\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$;
- $y\mapsto e^{-ay^2}$ is integrable with respect to every $\zeta\in\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$, for every $a > 0$;
- $\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$ with this topology is a Polish space.

**Compared with the paper.** Lemma D.1 says that $\mathcal M_{\mathrm{HE}}\cup\lbrace\overline 0\rbrace$ is complete and separable for an explicit metric. Here the conclusion is that the topology is Polish, that is, separable and metrizable by some complete metric. The explicit metric is not part of this statement. The integrability of the tests is stated separately and is implicit in the paper.

## `GreensCDRP.GreensFunction.Reading.initialFunctions_polish`
**Paper.** Lemma D.2
**Title.** The space of positive continuous initial functions is Polish
**In words.** Strictly positive continuous initial densities form a Polish space when convergence means locally uniform convergence of the function and of its reciprocal, plus convergence of all Gaussian integrals.
**Statement.** Let $\mathcal C_{\mathrm{HE}}$ be the set of continuous $f:\mathbb R\to(0,\infty)$ with $\int e^{-ax^2}f(x)dx < \infty$ for every $a > 0$. Give it the coarsest topology for which $f\mapsto f$ and $f\mapsto 1/f$ are continuous into $\mathcal C(\mathbb R,\mathbb R)$ with locally uniform convergence, and $f\mapsto\int e^{-ax^2}f(x)dx$ is continuous for every $a > 0$. Then:

- $y\mapsto e^{-ay^2}f(y)$ is Lebesgue integrable for every $f\in\mathcal C_{\mathrm{HE}}$ and every $a > 0$;
- $\mathcal C_{\mathrm{HE}}$ with this topology is a Polish space.

**Compared with the paper.** Lemma D.2 says that $\mathcal C_{\mathrm{HE}}$ is complete and separable for an explicit metric. Here the conclusion is that the topology is Polish. The explicit metric is not part of this statement.

## `GreensCDRP.GreensFunction.Reading.heights_polish`
**Paper.** Section 2.3, remark in the text before Corollary 2.9 (not numbered)
**Title.** The space of initial heights is Polish
**In words.** Continuous heights whose exponentials are admissible initial functions form a Polish space, with the topology carried over from the exponentials.
**Statement.** Let $\mathcal C_{\mathrm{KPZ}}$ be the set of continuous $f:\mathbb R\to\mathbb R$ with $\int e^{f(x)-ax^2}dx < \infty$ for every $a > 0$. Let $\mathcal C_{\mathrm{HE}}$ be the set of continuous $g:\mathbb R\to(0,\infty)$ with $\int e^{-ax^2}g(x)dx < \infty$ for every $a > 0$, with the topology of locally uniform convergence of $g$ and $1/g$ together with convergence of all integrals $\int e^{-ax^2}g(x)dx$, $a > 0$. Give $\mathcal C_{\mathrm{KPZ}}$ the coarsest topology for which $f\mapsto e^f$ is continuous into $\mathcal C_{\mathrm{HE}}$. Then:

- $x\mapsto e^{-ax^2}e^{f(x)}$ is Lebesgue integrable for every $f\in \mathcal C_{\mathrm{KPZ}}$ and every $a > 0$;
- $\mathcal C_{\mathrm{KPZ}}$ with this topology is a Polish space.

**Compared with the paper.** Same as the statement in the text. The paper gives no numbered result for it.

## `GreensCDRP.GreensFunction.Reading.heightTopology_eq_inf`
**Paper.** Section 2.3, remark in the text before Corollary 2.9 (not numbered)
**Title.** Description of the topology on heights
**In words.** Heights converge exactly when they converge locally uniformly and all Gaussian integrals of their exponentials converge.
**Statement.** Let $\mathcal C_{\mathrm{KPZ}}$ be the set of continuous $f:\mathbb R\to\mathbb R$ with $\int e^{f(x)-ax^2}dx < \infty$ for every $a > 0$. Let $\mathcal C_{\mathrm{HE}}$ be the set of continuous $g:\mathbb R\to(0,\infty)$ with $\int e^{-ax^2}g(x)dx < \infty$ for every $a > 0$, with the topology of locally uniform convergence of $g$ and $1/g$ together with convergence of all integrals $\int e^{-ax^2}g(x)dx$, $a > 0$. For every $f\in \mathcal C_{\mathrm{KPZ}}$ and $a > 0$, the function $x\mapsto e^{-ax^2}e^{f(x)}$ is integrable. The topology on $\mathcal C_{\mathrm{KPZ}}$ carried over from $\mathcal C_{\mathrm{HE}}$ by $f\mapsto e^f$ is equal to the coarsest topology for which

- the inclusion of $\mathcal C_{\mathrm{KPZ}}$ into $\mathcal C(\mathbb R,\mathbb R)$, with locally uniform convergence, is continuous, and
- $f\mapsto\int e^{-ax^2}e^{f(x)}dx$ is continuous for every $a > 0$.

**Compared with the paper.** Same as the description of convergence in the text, stated as an equality of topologies.

## `GreensCDRP.GreensFunction.Reading.normalizedGreen_subpolynomial_ae`
**Paper.** Stated in words in Section 1 (after the Feynman–Kac formula) and before Corollary 3.10. Compare Remark 3.11
**Title.** Subpolynomial growth and decay of the normalized Green field
**In words.** On bounded sets of times and inverse temperatures, the normalized field and its reciprocal grow more slowly than any positive power of the spatial coordinates.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. On one event of probability one the following holds. For all $T,B,\varepsilon > 0$ there is a constant $C\in(0,\infty)$, depending on the realization, such that, simultaneously for all $s \le t$ in $[-T,T]$, all $x,y\in\mathbb R$ and all $\beta\in[-B,B]$,

$$C^{-1}\left(1+|x|^{\varepsilon}+|y|^{\varepsilon}\right)^{-1}\le \mathcal Z_\beta(t,x\mid s,y)\le C\left(1+|x|^{\varepsilon}+|y|^{\varepsilon}\right).$$

**Compared with the paper.** The paper announces subpolynomial growth in words. Its displayed estimates, Corollary 3.10(iii) and Remark 3.11, have the power $4$. The present statement allows every positive power $\varepsilon$.

## `GreensCDRP.GreensFunction.Reading.exists_regular_green_ratio`
**Paper.** Theorem 2.1(i)–(v)
**Title.** Existence of a regular normalized Green field
**In words.** One random continuous function of both endpoints and of the inverse temperature, including equal times, agrees with the chaos expansions, is strictly positive, and depends only on the noise between the two times.
**Statement.** Let $W$ be a space-time white noise on an arbitrary probability space $(\Omega,\mathcal F,\mathbb P)$. There is a random variable $\mathcal Z$ with values in the continuous functions on $\lbrace(s,y,t,x):s\le t\rbrace\times\mathbb R$ such that:

- $\mathcal Z$ is a normalized Green field driven by $W$: for each fixed $(s,y,t,x,\beta)$ with $s < t$, almost surely
  $$\mathcal Z_\beta(t,x\mid s,y)=1+\sum_{k\ge 1}\beta^k\int\frac{\prod_{i=0}^{k}\rho(t_{i+1}-t_i,x_{i+1}-x_i)}{\rho(t-s,x-y)}W(dt_1dx_1)\cdots W(dt_kdx_k),$$
  where $(t_0,x_0)=(s,y)$, $(t_{k+1},x_{k+1})=(t,x)$ and the series converges in $L^2(\mathbb P)$;
- $\mathcal Z$ is measurable with respect to the $\sigma$-algebra generated by $W(f)$, $f\in L^2(\mathbb R^2)$;
- one can choose multiple Wiener integrals and, for each dyadic rational $(s,y,t,x,\beta)$ with $s < t$, random variables $V(s,y,t,x,\beta)$ and $U(s,y,t,x,\beta)$ that are the $L^2(\mathbb P)$ sums over $k\ge 1$ of the normalized and of the unnormalized chaos series, so that on one event of probability one:
  - (i) simultaneously for all dyadic rational $(s,y,t,x,\beta)$ with $s < t$, $\mathcal Z_\beta(t,x\mid s,y)=1+V(s,y,t,x,\beta)$ and $Z_\beta(t,x\mid s,y)=\rho(t-s,y-x)+U(s,y,t,x,\beta)$, where $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ and $\rho$ is the heat kernel;
  - (ii) $\mathcal Z_\beta(t,x\mid t,y)=1$ simultaneously for all $t,x,y,\beta\in\mathbb R$;
  - (iii) $\mathcal Z_0(t,x\mid s,y)=1$ simultaneously for all $s\le t$ and $x,y\in\mathbb R$;
  - (iv) $\mathcal Z_\beta(t,x\mid s,y) > 0$ simultaneously for all $s\le t$ and $x,y,\beta\in\mathbb R$;
- (v) for all $s < t$, the map $(\omega,\beta,x,y)\mapsto \mathcal Z_\beta(t,x\mid s,y)(\omega)$ is measurable with respect to $\mathcal F^W_{s,t}\otimes\mathcal B(\mathbb R^3)$. Here $\mathcal F^W_{s,t}=\bigcap_{a < s,\ b > t}\mathcal F^{W,0}_{a,b}$, and $\mathcal F^{W,0}_{a,b}$ is generated by the null events and by $W(f)$ for $f$ supported in $[a,b]\times\mathbb R$.

**Compared with the paper.** Parts (i)–(v) are those of the printed theorem. The Lean statement does not assume that the probability space is complete or that it carries the noise symmetries. It also records that $\mathcal Z$ agrees almost surely with its chaos expansion at every fixed real parameter, not only at dyadic ones. Part (vi) of the theorem is the separate statement on mild solutions.

## `GreensCDRP.GreensFunction.Reading.greenFunction_mild_unique`
**Paper.** Theorem 2.1(vi)
**Title.** The Green's function is the unique mild solution
**In words.** For a fixed starting point and a fixed nonzero inverse temperature, the Green's function solves the stochastic heat equation in mild form, and every other solution in the same class agrees with it.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. For $s\le t$ let $\mathcal F^W_{s,t}=\bigcap_{a < s,\ b > t}\mathcal F^{W,0}_{a,b}$, where $\mathcal F^{W,0}_{a,b}$ is generated by the null events and by $W(f)$ for $f\in L^2(\mathbb R^2)$ supported in $[a,b]\times\mathbb R$. Fix $s,y\in\mathbb R$ and $\beta\ne 0$.

A *mild solution* is a random field $U(t,x)$, $t > s$, $x\in\mathbb R$, such that

- $(\omega,t,x)\mapsto U(t,x)(\omega)$ is jointly measurable, and $U(t,x)$ is $\mathcal F^W_{s,t}$-measurable for each $t > s$ and $x$;
- for each $t > s$ and $x$, the integrand $(\omega,r,z)\mapsto\mathbf 1_{(s,t)}(r)\rho(t-r,x-z)U(r,z)(\omega)$ belongs to the closure in $L^2(\mathbb P\otimes dr dz)$ of the span of the simple adapted integrands $Y\mathbf 1_{(a,b]\times B}$, with $s\le a < b$, $B$ a Borel set of finite measure and $Y$ square integrable and $\mathcal F^W_{s,a}$-measurable;
- for each $t > s$ and $x$, almost surely
  $$U(t,x)=\rho(t-s,x-y)+\beta\int_s^t\int_{\mathbb R}\rho(t-r,x-z)U(r,z)W(dr dz),$$
  with the stochastic integral in the sense of Walsh.

Then:

- (existence) the field $(t,x)\mapsto Z_\beta(t,x\mid s,y)$ is a mild solution;
- (uniqueness at fixed points) if $U$ is a mild solution, then for each $t > s$ and $x\in\mathbb R$, almost surely $U(t,x)=Z_\beta(t,x\mid s,y)$;
- (uniqueness of continuous solutions) if $U$ is a mild solution and almost surely $(t,x)\mapsto U(t,x)$ is continuous on $(s,\infty)\times\mathbb R$, then almost surely $U(t,x)=Z_\beta(t,x\mid s,y)$ simultaneously for all $t > s$ and $x\in\mathbb R$.

**Compared with the paper.** The paper states uniqueness, up to indistinguishability, among continuous adapted solutions that satisfy one of the two moment conditions referred to in Lemma A.3. Lean instead uses the class above: no moment condition is imposed beyond membership of the integrands in the $L^2$ domain of the Walsh integral, and path continuity is needed only for the last conclusion. The theorem does not compare the two solution classes.

## `GreensCDRP.GreensFunction.Reading.shift_covariance`
**Paper.** Proposition 2.2(i)
**Title.** Covariance under space-time shifts
**In words.** Translating the noise translates the Green's function.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Let $u,z\in\mathbb R$ and let $\theta:\Omega\to\Omega$ be a measure-preserving map such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta=W(g)$ with $g(t,x)=f(t+u,x+z)$. Then on one event of probability one:

- $\mathcal Z_\beta(t+u,x+z\mid s+u,y+z)\circ\theta=\mathcal Z_\beta(t,x\mid s,y)$ simultaneously for all $s\le t$ and $x,y,\beta\in\mathbb R$;
- $Z_\beta(t+u,x+z\mid s+u,y+z)\circ\theta=Z_\beta(t,x\mid s,y)$ simultaneously for all $s < t$ and $x,y,\beta\in\mathbb R$.

**Compared with the paper.** Same identities, with the event depending on $(u,z)$ as in the paper. The paper assumes that the probability space carries a group of such maps. Here $\theta$ is any measure-preserving map with the stated action on the noise, and its existence is a hypothesis.

## `GreensCDRP.GreensFunction.Reading.reflection_covariance`
**Paper.** Proposition 2.2(ii)
**Title.** Covariance under time and space reflections
**In words.** Reflecting the noise in time exchanges the two endpoints of the Green's function and changes the sign of both times. Reflecting it in space changes the sign of both spatial coordinates.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Let $\theta_1,\theta_2:\Omega\to\Omega$ be measure-preserving maps such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta_1=W(f_1)$ with $f_1(t,x)=f(-t,x)$, and almost surely $W(f)\circ\theta_2=W(f_2)$ with $f_2(t,x)=f(t,-x)$. Then on one event of probability one:

- simultaneously for all $s\le t$ and $x,y,\beta\in\mathbb R$,
  $$\mathcal Z_\beta(-s,y\mid -t,x)\circ\theta_1=\mathcal Z_\beta(t,x\mid s,y)\quad\text{and}\quad \mathcal Z_\beta(t,-x\mid s,-y)\circ\theta_2=\mathcal Z_\beta(t,x\mid s,y);$$
- simultaneously for all $s < t$ and $x,y,\beta\in\mathbb R$, the same two identities hold with $Z_\beta$ in place of $\mathcal Z_\beta$.

**Compared with the paper.** Same identities. The paper assumes that the probability space carries these reflections. Here both maps are given as hypotheses.

## `GreensCDRP.GreensFunction.Reading.shear_covariance`
**Paper.** Proposition 2.2(iii)
**Title.** Covariance under shears
**In words.** Shearing the noise moves the endpoints along lines of slope $\nu$. The normalized field is unchanged, and the Green's function acquires the exponential factor of the heat kernel.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Let $r,\nu\in\mathbb R$ and let $\theta:\Omega\to\Omega$ be a measure-preserving map such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta=W(g)$ with $g(t,x)=f(t,x+\nu(t-r))$. Then on one event of probability one:

- simultaneously for all $s\le t$ and $x,y,\beta\in\mathbb R$,
  $$\mathcal Z_\beta(t,x+\nu(t-r)\mid s,y+\nu(s-r))\circ\theta=\mathcal Z_\beta(t,x\mid s,y);$$
- simultaneously for all $s < t$ and $x,y,\beta\in\mathbb R$,
  $$e^{\nu(x-y)+\nu^2(t-s)/2} Z_\beta(t,x+\nu(t-r)\mid s,y+\nu(s-r))\circ\theta=Z_\beta(t,x\mid s,y).$$

**Compared with the paper.** Same identities, with the event depending on $(r,\nu)$ as in the paper. The existence of $\theta$ is a hypothesis here and part of the standing setting in the paper.

## `GreensCDRP.GreensFunction.Reading.scaling_covariance`
**Paper.** Proposition 2.2(iv)
**Title.** Covariance under diffusive scaling
**In words.** Scaling time by $\lambda^2$ and space by $\lambda$ changes the inverse temperature from $\beta$ to $\beta/\sqrt\lambda$.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Let $\lambda > 0$ and let $\theta:\Omega\to\Omega$ be a measure-preserving map such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta=W(g)$ with $g(t,x)=\lambda^{3/2}f(\lambda^2t,\lambda x)$. Then on one event of probability one:

- simultaneously for all $s\le t$ and $x,y,\beta\in\mathbb R$,
  $$\mathcal Z_{\beta/\sqrt\lambda}(\lambda^2t,\lambda x\mid\lambda^2s,\lambda y)\circ\theta=\mathcal Z_\beta(t,x\mid s,y);$$
- simultaneously for all $s < t$ and $x,y,\beta\in\mathbb R$,
  $$\lambda Z_{\beta/\sqrt\lambda}(\lambda^2t,\lambda x\mid\lambda^2s,\lambda y)\circ\theta=Z_\beta(t,x\mid s,y).$$

**Compared with the paper.** Same identities, with the event depending on $\lambda$ as in the paper. The existence of $\theta$ is a hypothesis here and part of the standing setting in the paper.

## `GreensCDRP.GreensFunction.Reading.negation_covariance`
**Paper.** Proposition 2.2(v)
**Title.** Covariance under a change of sign of the noise
**In words.** Changing the sign of the noise is the same as changing the sign of the inverse temperature.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Let $\theta:\Omega\to\Omega$ be a measure-preserving map such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta=W(-f)$. Then on one event of probability one:

- $\mathcal Z_\beta(t,x\mid s,y)\circ\theta=\mathcal Z_{-\beta}(t,x\mid s,y)$ simultaneously for all $s\le t$ and $x,y,\beta\in\mathbb R$;
- $Z_\beta(t,x\mid s,y)\circ\theta=Z_{-\beta}(t,x\mid s,y)$ simultaneously for all $s < t$ and $x,y,\beta\in\mathbb R$.

**Compared with the paper.** Same identities. The existence of $\theta$ is a hypothesis here and part of the standing setting in the paper.

## `GreensCDRP.GreensFunction.Reading.terminal_shift_of_shear`
**Paper.** Corollary 2.3, first statement
**Title.** Shifting the terminal point by a shear
**In words.** For fixed times, a shear of the noise about the initial time moves the terminal point by $z$ and leaves the starting point where it is.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $s < t$ and $z\in\mathbb R$, put $\nu=z/(t-s)$, and let $\theta:\Omega\to\Omega$ be a measure-preserving map such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\theta=W(g)$ with $g(r,w)=f(r,w+\nu(r-s))$. Then almost surely, simultaneously for all $x,y,\beta\in\mathbb R$,

$$\mathcal Z_\beta(t,x+z\mid s,y)\circ\theta=\mathcal Z_\beta(t,x\mid s,y).$$

**Compared with the paper.** Same identity. The existence of the shear $\theta$ is a hypothesis here and part of the standing setting in the paper.

## `GreensCDRP.GreensFunction.Reading.terminal_path_stationary`
**Paper.** Corollary 2.3, second statement
**Title.** Stationarity in the terminal point
**In words.** For fixed times, starting point and inverse temperature, the normalized field is a stationary process in the terminal position.
**Statement.** Let $W$ be a space-time white noise on a probability space $(\Omega,\mathcal F,\mathbb P)$ and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $s < t$ and $y,\beta\in\mathbb R$. Suppose that for every $\nu\in\mathbb R$ there is given a measure-preserving map $\Theta_\nu:\Omega\to\Omega$ such that, for each $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ\Theta_\nu=W(g)$ with $g(r,w)=f(r,w+\nu(r-s))$. Then $X(x)=\mathcal Z_\beta(t,x\mid s,y)$ is a stationary random element of $\mathcal C(\mathbb R,\mathbb R)$: for every $z\in\mathbb R$, the path $x\mapsto X(x+z)$ has the same law on $\mathcal C(\mathbb R,\mathbb R)$ as $X$.

**Compared with the paper.** Same conclusion. The family of shears about the initial time is a hypothesis here and part of the standing setting in the paper.

## `GreensCDRP.GreensFunction.Reading.superposition_initial_conditions_ae`
**Paper.** Theorem 2.5(i)–(vii)
**Title.** Solutions from general initial and terminal measures
**In words.** On a single event of probability one, integrating the Green's function against any admissible initial or terminal measure gives a positive, finite and locally Hölder solution that satisfies the semigroup law and attains its initial data. For measures that grow too fast the solution is infinite once the elapsed time is large enough.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Write $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)$, $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)$ and $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)$, with values in $[0,\infty]$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures on $\mathbb R$ with finite integral against $e^{-ax^2}$ for every $a > 0$, and $\mathcal C_{\mathrm{HE}}$ the set of strictly positive continuous densities of such measures. On one event of probability one, $\mathcal Z_\beta(t,x\mid s,y) > 0$ for all parameters and all of the following hold.

- (i) *Finiteness and positivity.* For all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$ with $\iint e^{-a(w-z)^2}(1+|w|^4+|z|^4)\mu(dw)\zeta(dz) < \infty$ for every $a > 0$, and all $s < t$ and $\beta\in\mathbb R$, $0 < Z_\beta(t;\zeta\mid s;\mu) < \infty$.
- (ii) *Preservation of the class.* For all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$, $s < t$ and $\beta\in\mathbb R$, the measures $Z_\beta(t,x\mid s;\mu)dx$ and $Z_\beta(t;\zeta\mid s,y)dy$ are in $\mathcal M_{\mathrm{HE}}$.
- (iii) *Explosion.* For all nonzero locally finite Borel measures $\mu,\zeta$ on $\mathbb R$ and all $s < t$, if
  $$\frac1{2(t-s)} < \sup\left\lbrace a > 0:\int e^{-ay^2}\mu(dy)=\infty\ \text{or}\ \int e^{-ax^2}\zeta(dx)=\infty\right\rbrace,$$
  then $Z_\beta(t;\zeta\mid s;\mu)=\infty$ for every $\beta\in\mathbb R$. The supremum of the empty set is $0$.
- (iv) *Local Hölder continuity.* For all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$, $Z_\beta(t,x\mid s;\mu)$ and $Z_\beta(t;\zeta\mid s,x)$ are finite for all $s < t$ and $x,\beta\in\mathbb R$. For all $\delta,B,K,T > 0$, $\alpha\in(0,1/4)$, $\gamma\in(0,1/2)$ and $\eta\in(0,1)$, both functions of $(s,t,x,\beta)$ have finite Hölder seminorm, with exponent $\alpha$ in $s$ and $t$, $\gamma$ in $x$ and $\eta$ in $\beta$, on the set where $s,t\in[-T,T]$, $t-s\ge\delta$, $x\in[-K,K]$ and $\beta\in[-B,B]$.
- (v) *Semigroup property.* For every locally finite Borel measure $\mu$ on $\mathbb R$, all $s < r < t$ and all $x,y,\beta\in\mathbb R$, as identities in $[0,\infty]$,
  $$Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid r,z)Z_\beta(r,z\mid s;\mu)dz,\qquad Z_\beta(t;\mu\mid s,y)=\int Z_\beta(t;\mu\mid r,z)Z_\beta(r,z\mid s,y)dz.$$
- (vi) *Initial functions.* For every $g\in\mathcal C_{\mathrm{HE}}$ both superpositions of $g(x)dx$ are finite at all $s < t$, $x$ and $\beta$. For all $B,K,T > 0$, $f\in\mathcal C_{\mathrm{HE}}$ and $\varepsilon > 0$ there is $\delta > 0$ such that, for all $g\in\mathcal C_{\mathrm{HE}}$ with $d_{\mathcal C_{\mathrm{HE}}}(f,g) < \delta$, all $s < t$ in $[-T,T]$ with $t-s < \delta$, all $x\in[-K,K]$ and all $\beta\in[-B,B]$,
  $$\left|\int Z_\beta(t,z\mid s,x)g(z)dz-f(x)\right| < \varepsilon\quad\text{and}\quad\left|\int Z_\beta(t,x\mid s,z)g(z)dz-f(x)\right| < \varepsilon.$$
- (vii) *Initial measures.* Let $T,B > 0$, $\mu\in\mathcal M_{\mathrm{HE}}$, and let $f$ be continuous with $0\le f(x)\le Ae^{-ax^2}$ for some $A,a > 0$. Then $f$ is $\mu$-integrable, and the double integrals below are finite for all $\zeta\in\mathcal M_{\mathrm{HE}}$, $s < t$ and $\beta$. For every family $\varphi$ of test functions used to define the metric $d_{\mathcal M_{\mathrm{HE}}}$ and every $\varepsilon > 0$ there is $\delta > 0$ such that, for all $\zeta\in\mathcal M_{\mathrm{HE}}$ with $d_{\mathcal M_{\mathrm{HE}}}(\mu,\zeta) < \delta$, all $s < t$ in $[-T,T]$ with $t-s < \delta$ and all $\beta\in[-B,B]$,
  $$\left|\iint f(x)Z_\beta(t,x\mid s,y)dx \zeta(dy)-\int f d\mu\right| < \varepsilon\quad\text{and}\quad\left|\iint f(y)Z_\beta(t,x\mid s,y)dy \zeta(dx)-\int f d\mu\right| < \varepsilon.$$

Here $d_{\mathcal C_{\mathrm{HE}}}$ is the metric of Appendix D of the paper. The metric $d_{\mathcal M_{\mathrm{HE}}}$ is built as in Appendix D from a sequence $\varphi_j\ge 0$ in $\mathcal C_c(\mathbb R)$ with this density property: for every integer $k\ge 1$, every continuous $f\ge 0$ supported in $[-k,k]$ and every $\varepsilon > 0$, some $\varphi_j$ is supported in $[-k,k]$ and satisfies $\sup|\varphi_j-f| < \varepsilon$.

**Compared with the paper.** The seven parts are those of the printed theorem. Finiteness is stated explicitly in (iv), (vi) and (vii), so that the differences there are defined. For the metric on $\mathcal M_{\mathrm{HE}}$ in (vii), Lean fixes the meaning of "dense" in Appendix D: a function supported in $[-k,k]$ is approximated uniformly by test functions supported in $[-k,k]$.

## `GreensCDRP.GreensFunction.Reading.superposition_continuous_ae`
**Paper.** Theorem 2.8
**Title.** Joint continuity of the solution maps
**In words.** The solution depends continuously on the inverse temperature, the initial data and both times together. Measures and functions are followed down to zero elapsed time, and for positive elapsed time a measure becomes a continuous positive density.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Write $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)$, $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)$ and $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)$, with values in $[0,\infty]$. For a function $g\ge 0$, $Z_\beta(t,x\mid s;g)$ and $Z_\beta(t;g\mid s,y)$ are the superpositions of the measure $g(x)dx$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $\mathcal C_{\mathrm{HE}}$ be the set of continuous $f:\mathbb R\to(0,\infty)$ with $\int e^{-ax^2}f(x)dx < \infty$ for every $a > 0$. Give $\mathcal M_{\mathrm{HE}}$ the topology of vague convergence together with convergence of all integrals $\int e^{-ax^2}\mu(dx)$, $a > 0$, and give $\mathcal C_{\mathrm{HE}}$ the topology of locally uniform convergence of $f$ and $1/f$ together with convergence of all integrals $\int e^{-ax^2}f(x)dx$, $a > 0$. On one event of probability one, $\mathcal Z$ is strictly positive for all parameters and the following hold.

- For all $\mu\in\mathcal M_{\mathrm{HE}}$, $f\in\mathcal C_{\mathrm{HE}}$, $s < t$ and $x,\beta\in\mathbb R$, the superpositions $Z_\beta(t,x\mid s;\mu)$ and $Z_\beta(t;\mu\mid s,x)$, and those of $f(x)dx$, are strictly positive and finite.
- (i) The maps $(\beta,\mu,s,t)\mapsto Z_\beta(t,x\mid s;\mu)dx$ and $(\beta,\mu,s,t)\mapsto Z_\beta(t;\mu\mid s,y)dy$, both set equal to $\mu$ when $s=t$, are well defined and jointly continuous from $\mathbb R\times\mathcal M_{\mathrm{HE}}\times\lbrace(s,t):s\le t\rbrace$ to $\mathcal M_{\mathrm{HE}}$.
- (ii) The maps $(\beta,\mu,s,t)\mapsto Z_\beta(t,\cdot\mid s;\mu)$ and $(\beta,\mu,s,t)\mapsto Z_\beta(t;\mu\mid s,\cdot)$ are well defined and jointly continuous from $\mathbb R\times\mathcal M_{\mathrm{HE}}\times\lbrace(s,t):s < t\rbrace$ to $\mathcal C_{\mathrm{HE}}$.
- (iii) The maps $(\beta,f,s,t)\mapsto Z_\beta(t,\cdot\mid s;f)$ and $(\beta,f,s,t)\mapsto Z_\beta(t;f\mid s,\cdot)$, both set equal to $f$ when $s=t$, are well defined and jointly continuous from $\mathbb R\times\mathcal C_{\mathrm{HE}}\times\lbrace(s,t):s\le t\rbrace$ to $\mathcal C_{\mathrm{HE}}$.

**Compared with the paper.** Same as the printed statement, with positivity and finiteness stated explicitly.

## `GreensCDRP.GreensFunction.Reading.height_continuous_ae`
**Paper.** Corollary 2.9
**Title.** Joint continuity of the KPZ height
**In words.** The Hopf–Cole solution of the KPZ equation depends continuously on the inverse temperature, the initial height and both times together, including zero elapsed time.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Write $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)$, $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)$ and $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)$, with values in $[0,\infty]$. For a function $g\ge 0$, $Z_\beta(t,x\mid s;g)$ and $Z_\beta(t;g\mid s,y)$ are the superpositions of the measure $g(x)dx$. Let $\mathcal C_{\mathrm{HE}}$ be the set of continuous $f:\mathbb R\to(0,\infty)$ with $\int e^{-ax^2}f(x)dx < \infty$ for every $a > 0$. Let $\mathcal C_{\mathrm{KPZ}}$ be the set of continuous $f$ with $\int e^{f(x)-ax^2}dx < \infty$ for every $a > 0$, with the topology carried over from $\mathcal C_{\mathrm{HE}}$ by $f\mapsto e^f$, that is, locally uniform convergence of $f$ together with convergence of all integrals $\int e^{f(x)-ax^2}dx$, $a > 0$. On one event of probability one, $\mathcal Z$ is strictly positive for all parameters and:

- $0 < Z_\beta(t,x\mid s;e^f) < \infty$ simultaneously for all $f\in \mathcal C_{\mathrm{KPZ}}$, $s < t$ and $x,\beta\in\mathbb R$;
- the map $(\beta,f,s,t)\mapsto h_\beta(t,\cdot\mid s;f)$, where $h_\beta(t,x\mid s;f)=\log Z_\beta(t,x\mid s;e^f)$ for $s < t$ and $h_\beta(s,\cdot\mid s;f)=f$, is well defined and jointly continuous from $\mathbb R\times \mathcal C_{\mathrm{KPZ}}\times\lbrace(s,t):s\le t\rbrace$ to $\mathcal C_{\mathrm{KPZ}}$.

**Compared with the paper.** Same as the printed statement, with positivity and finiteness stated explicitly. As in the paper, only the evolution forward in time is treated.

## `GreensCDRP.GreensFunction.Reading.height_preserves_slopes_ae`
**Paper.** Proposition 2.12
**Title.** Conservation of the asymptotic slopes
**In words.** If the initial height has slopes at $-\infty$ and $+\infty$, the KPZ height keeps the same two slopes at every later time, whatever the inverse temperature.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Write $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)$, $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)$ and $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)$, with values in $[0,\infty]$. For a function $g\ge 0$, $Z_\beta(t,x\mid s;g)$ and $Z_\beta(t;g\mid s,y)$ are the superpositions of the measure $g(x)dx$. For $\lambda_-,\lambda_+\in\mathbb R$ let $H(\lambda_-,\lambda_+)$ be the set of Borel measurable, locally bounded $f:\mathbb R\to\mathbb R$ with $f(x)/x\to\lambda_-$ as $x\to-\infty$ and $f(x)/x\to\lambda_+$ as $x\to+\infty$. On one event of probability one, simultaneously for all $\lambda_+,\lambda_-,\beta\in\mathbb R$, all $f\in H(\lambda_-,\lambda_+)$ and all $s < t$:

- $Z_\beta(t,x\mid s;e^f)$ and $Z_\beta(t;e^f\mid s,y)$ are strictly positive and finite for all $x,y\in\mathbb R$;
- the forward height $x\mapsto\log Z_\beta(t,x\mid s;e^f)$ and the backward height $y\mapsto\log Z_\beta(t;e^f\mid s,y)$ are both in $H(\lambda_-,\lambda_+)$.

**Compared with the paper.** Same as the printed statement, with positivity and finiteness stated explicitly.

## `GreensCDRP.GreensFunction.Reading.exists_unique_point_polymer_ae`
**Paper.** Theorem 2.13(i)
**Title.** Existence and uniqueness of point-to-point polymers
**In words.** On one event of probability one, all the point-to-point polymer measures exist at once, and each is determined by its finite-dimensional distributions.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. On one event of probability one, simultaneously for all $s < t$ and $x,y,\beta\in\mathbb R$, there is exactly one Borel probability measure $Q^\beta_{(s,y),(t,x)}$ on $\mathcal C([s,t],\mathbb R)$ with the following finite-dimensional distributions: for all $k\ge 0$ and $s=t_0 < t_1 < \dots < t_k < t_{k+1}=t$, with $x_0=y$ and $x_{k+1}=x$,

$$Q^\beta_{(s,y),(t,x)}(X_{t_1}\in dx_1,\dots,X_{t_k}\in dx_k)=\frac{\prod_{i=0}^kZ_\beta(t_{i+1},x_{i+1}\mid t_i,x_i)}{Z_\beta(t,x\mid s,y)}dx_1\cdots dx_k,$$

where every factor $\mathcal Z_\beta$ entering this formula is strictly positive.

**Compared with the paper.** Same as the printed statement. In the display of Section 1 that defines these distributions, read $x_0=y$ and $x_{k+1}=x$ for $x_0=x$ and $x_{k+1}=y$ (typographical).

## `GreensCDRP.GreensFunction.Reading.point_polymer_holder_endpoints_ae`
**Paper.** Theorem 2.13(ii)
**Title.** Endpoints and path regularity of point-to-point polymers
**In words.** Polymer paths start and end where they should, and are Hölder continuous of every order below $1/2$.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $Q^\beta_{(s,y),(t,x)}$ be the point-to-point polymer law from $(s,y)$ to $(t,x)$ of Theorem 2.13(i). On one event of probability one, simultaneously for all $s < t$, all $x,y,\beta\in\mathbb R$ and all $\eta\in(0,1/2)$, every point-to-point polymer law $Q=Q^\beta_{(s,y),(t,x)}$ satisfies

- $Q\left(\sup_{u\ne v}\dfrac{|X_u-X_v|}{|u-v|^\eta} < \infty\right)=1$, with $u,v$ ranging over $[s,t]$;
- $Q(X_s=y)=1$ and $Q(X_t=x)=1$.

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.point_polymer_conditional_segment_ae`
**Paper.** Theorem 2.13(iii)
**Title.** Markov property of point-to-point polymers
**In words.** Given the path outside a time interval, the path inside it is a point-to-point polymer between its values at the two ends of the interval.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. On one event of probability one the following holds, simultaneously for all $\beta,x,y\in\mathbb R$ and $s < u < v < t$. Let $Q$ be the point-to-point polymer law from $(s,y)$ to $(t,x)$ of Theorem 2.13(i), and for $a,b\in\mathbb R$ let $Q_{a,b}$ be the point-to-point polymer law from $(u,a)$ to $(v,b)$, all at inverse temperature $\beta$. Let $\mathcal G$ be the $\sigma$-algebra on $\mathcal C([s,t],\mathbb R)$ generated by $X_r$ for $r\in[s,u]\cup[v,t]$. Then for every bounded Borel function $F$ on $\mathcal C([u,v],\mathbb R)$, the function $E^{Q_{X_u,X_v}}[F]$ of the path is $\mathcal G$-measurable and

$$E^{Q}\left[F(X|_{[u,v]})\mid\mathcal G\right]=E^{Q_{X_u,X_v}}[F]\qquad Q\text{-almost surely}.$$

**Compared with the paper.** Same as the printed statement. The exceptional $Q$-null set may depend on $F$, as in the paper.

## `GreensCDRP.GreensFunction.Reading.continuous_point_polymer_ae`
**Paper.** Theorem 2.13(iv)
**Title.** Continuity of point-to-point polymers in endpoints and inverse temperature
**In words.** At fixed times, the point-to-point polymer law depends continuously, in the weak topology, on the two spatial endpoints and the inverse temperature.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $Q^\beta_{(s,y),(t,x)}$ be the point-to-point polymer law from $(s,y)$ to $(t,x)$ of Theorem 2.13(i). On one event of probability one, simultaneously for all $s < t$, the map

$$(x,y,\beta)\mapsto Q^\beta_{(s,y),(t,x)}$$

is continuous from $\mathbb R^3$ to the probability measures on $\mathcal C([s,t],\mathbb R)$ with the weak topology.

**Compared with the paper.** Same as the printed statement. The times $s$ and $t$ are fixed.

## `GreensCDRP.GreensFunction.Reading.exists_unique_measure_polymer_ae`
**Paper.** Theorem 2.14(i)
**Title.** Measure-to-measure polymers
**In words.** Mixing the point-to-point polymers over an admissible pair of initial and terminal measures, weighted by the Green's function, gives a probability measure on paths with explicit finite-dimensional distributions.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Write $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)$, $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)$ and $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)$, with values in $[0,\infty]$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. On one event of probability one, $\mathcal Z$ is strictly positive for all parameters and the following holds, simultaneously for all $\beta\in\mathbb R$, $s < t$ and all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$ with $\iint e^{-a(w-z)^2}(1+|w|^4+|z|^4)\mu(dw)\zeta(dz) < \infty$ for every $a > 0$. Let $Q^\beta_{(s,y),(t,x)}$ be the point-to-point polymer laws of Theorem 2.13(i). Then:

- $0 < Z_\beta(t;\zeta\mid s;\mu) < \infty$, and for every Borel set $A\subset \mathcal C([s,t],\mathbb R)$ the function $(y,x)\mapsto Q^\beta_{(s,y),(t,x)}(A)$ is Borel measurable;
- there is exactly one probability measure $M=Q^\beta_{(s;\mu),(t;\zeta)}$ on $\mathcal C([s,t],\mathbb R)$ such that, for every Borel set $A$,
  $$M(A)=\frac1{Z_\beta(t;\zeta\mid s;\mu)}\iint Z_\beta(t,x\mid s,y)Q^\beta_{(s,y),(t,x)}(A)\zeta(dx)\mu(dy);$$
- for all $k\ge 0$ and $s=t_0 < t_1 < \dots < t_k < t_{k+1}=t$, the joint law of $(X_{t_0},\dots,X_{t_{k+1}})$ under $M$ is
  $$\frac{\prod_{i=0}^kZ_\beta(t_{i+1},x_{i+1}\mid t_i,x_i)}{Z_\beta(t;\zeta\mid s;\mu)}\mu(dx_0)dx_1\cdots dx_k\zeta(dx_{k+1}).$$

**Compared with the paper.** Same as the printed statement, with uniqueness of the mixture and measurability of the point-to-point laws in the endpoints stated explicitly.

## `GreensCDRP.GreensFunction.Reading.measure_polymer_holder_ae`
**Paper.** Theorem 2.14(ii)
**Title.** Path regularity of measure-to-measure polymers
**In words.** Paths of every measure-to-measure polymer are Hölder continuous of every order below $1/2$.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one, simultaneously for all $\beta\in\mathbb R$, $s < t$, all $\eta\in(0,1/2)$ and all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$ with $\iint e^{-a(w-z)^2}(1+|w|^4+|z|^4)\mu(dw)\zeta(dz) < \infty$ for every $a > 0$, the measure-to-measure polymer law $Q^\beta_{(s;\mu),(t;\zeta)}$ satisfies

$$Q^\beta_{(s;\mu),(t;\zeta)}\left(\sup_{u\ne v}\frac{|X_u-X_v|}{|u-v|^\eta} < \infty\right)=1,$$

with $u,v$ ranging over $[s,t]$.

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.measure_polymer_dirac_endpoints_ae`
**Paper.** Theorem 2.14(iii)
**Title.** A point mass fixes the endpoint
**In words.** If the initial or the terminal measure is a point mass, the polymer path starts or ends at that point.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one, simultaneously for all $\beta,x,y\in\mathbb R$, $s < t$ and $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$,

$$Q^\beta_{(s;\delta_y),(t;\zeta)}(X_s=y)=1\qquad\text{and}\qquad Q^\beta_{(s;\mu),(t;\delta_x)}(X_t=x)=1.$$

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.measure_polymer_conditional_segment_ae`
**Paper.** Theorem 2.14(iv)
**Title.** Markov property of measure-to-measure polymers
**In words.** Given the path outside a time interval, the path inside it is a point-to-point polymer between its values at the ends of the interval. The initial and terminal measures no longer matter.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one the following holds, simultaneously for all $\beta\in\mathbb R$, $s < u < v < t$ and all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$ with $\iint e^{-a(w-z)^2}(1+|w|^4+|z|^4)\mu(dw)\zeta(dz) < \infty$ for every $a > 0$. Let $M=Q^\beta_{(s;\mu),(t;\zeta)}$, for $a,b\in\mathbb R$ let $Q_{a,b}$ be the point-to-point polymer law from $(u,a)$ to $(v,b)$ at inverse temperature $\beta$, and let $\mathcal G$ be the $\sigma$-algebra on $\mathcal C([s,t],\mathbb R)$ generated by $X_r$ for $r\in[s,u]\cup[v,t]$. Then for every bounded Borel function $F$ on $\mathcal C([u,v],\mathbb R)$, the function $E^{Q_{X_u,X_v}}[F]$ of the path is $\mathcal G$-measurable and

$$E^{M}\left[F(X|_{[u,v]})\mid\mathcal G\right]=E^{Q_{X_u,X_v}}[F]\qquad M\text{-almost surely}.$$

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.measure_polymer_variation_le_ae`
**Paper.** Theorem 2.14(v)
**Title.** Total variation comparison of two polymer laws
**In words.** The total variation distance between two measure-to-measure polymers is controlled by the masses that the Green's function gives to the differences of their endpoint measures.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. Write $Z_\beta(t,x\mid s;\mu)=\int Z_\beta(t,x\mid s,y)\mu(dy)$, $Z_\beta(t;\zeta\mid s,y)=\int Z_\beta(t,x\mid s,y)\zeta(dx)$ and $Z_\beta(t;\zeta\mid s;\mu)=\iint Z_\beta(t,x\mid s,y)\mu(dy)\zeta(dx)$, with values in $[0,\infty]$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. Write $Z(\zeta;\mu)$ for $Z_\beta(t;\zeta\mid s;\mu)$. On one event of probability one, simultaneously for all $\beta\in\mathbb R$, all $s < t$, and all pairs $(\mu_1,\zeta_1)$ and $(\mu_2,\zeta_2)$ in $\mathcal M_{\mathrm{HE}}^2$ that each satisfy $\iint e^{-a(w-z)^2}(1+|w|^4+|z|^4)\mu_i(dw)\zeta_i(dz) < \infty$ for every $a > 0$: first, $Z(\zeta_2;\mu_1) > 0$. Second, if $Z(\zeta_2;\mu_1) < \infty$, then

$$\frac12\left\lVert Q^\beta_{(s;\mu_1),(t;\zeta_1)}-Q^\beta_{(s;\mu_2),(t;\zeta_2)}\right\rVert_{TV}\le\frac{Z(|\zeta_2-\zeta_1|;\mu_1)}{Z(\zeta_1;\mu_1)}+Z(\zeta_2;\mu_1)\left|\frac1{Z(\zeta_1;\mu_1)}-\frac1{Z(\zeta_2;\mu_1)}\right|+\frac{Z(\zeta_2;|\mu_2-\mu_1|)}{Z(\zeta_2;\mu_1)}+Z(\zeta_2;\mu_2)\left|\frac1{Z(\zeta_2;\mu_1)}-\frac1{Z(\zeta_2;\mu_2)}\right|.$$

Here $\lVert\cdot\rVert_{TV}$ is the total mass of the variation measure, and $|\mu-\zeta|$ is the increasing limit of the variation measures of $\mu-\zeta$ restricted to $[-M,M]$. If $Z(\zeta_2;\mu_1)=\infty$, the bound is taken to be $\infty$ and nothing is asserted.

**Compared with the paper.** Same inequality. Lean makes one convention explicit: when the mixed mass $Z_\beta(t;\zeta_2\mid s;\mu_1)$ is infinite, the right side is $\infty$. This can happen under the hypotheses. At $\beta=0$, take $\zeta_1=\mu_2=\delta_0$ and $\mu_1(dx)=\zeta_2(dx)=e^{x^2/\log(2+|x|)}dx$.

## `GreensCDRP.GreensFunction.Reading.continuous_measure_polymer_dirac_ae`
**Paper.** Theorem 2.15(i)
**Title.** Weak continuity of polymers with one fixed endpoint
**In words.** At fixed times, a polymer with one endpoint at a point and the other distributed by an initial measure depends continuously, in the weak topology, on the point, the measure and the inverse temperature.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one, simultaneously for all $s < t$, the maps

$$(\beta,x,\mu)\mapsto Q^\beta_{(s;\mu),(t;\delta_x)}\qquad\text{and}\qquad(\beta,y,\zeta)\mapsto Q^\beta_{(s;\delta_y),(t;\zeta)}$$

are continuous from $\mathbb R\times\mathbb R\times\mathcal M_{\mathrm{HE}}$ to the probability measures on $\mathcal C([s,t],\mathbb R)$ with the weak topology. The topology on $\mathcal M_{\mathrm{HE}}$ is vague convergence together with convergence of $\int e^{-ax^2}\mu(dx)$ for every $a > 0$.

**Compared with the paper.** Same as the printed statement. The times $s$ and $t$ are fixed.

## `GreensCDRP.GreensFunction.Reading.tendsto_path_variation_ae`
**Paper.** Theorem 2.15(ii)
**Title.** Total variation continuity of polymers
**In words.** Fix one endpoint at a point. If the measures at the other end, initial or terminal, converge and their differences from the limit vanish locally in variation, then the polymer laws converge in total variation.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one the following holds. Let $\mu_n,\mu\in\mathcal M_{\mathrm{HE}}$ with $\mu_n\to\mu$ in $\mathcal M_{\mathrm{HE}}$, that is, vaguely and with $\int e^{-ax^2}\mu_n(dx)\to\int e^{-ax^2}\mu(dx)$ for every $a > 0$, and suppose that the variation measures $|\mu_n-\mu|$ converge vaguely to the zero measure. Then for all $s < t$ and all $x,y,\beta\in\mathbb R$,

$$\lim_{n\to\infty}\left\lVert Q^\beta_{(s;\mu_n),(t;\delta_x)}-Q^\beta_{(s;\mu),(t;\delta_x)}\right\rVert_{TV}=0\qquad\text{and}\qquad\lim_{n\to\infty}\left\lVert Q^\beta_{(s;\delta_y),(t;\mu_n)}-Q^\beta_{(s;\delta_y),(t;\mu)}\right\rVert_{TV}=0.$$

**Compared with the paper.** Same as the printed statement. The event does not depend on the sequence.

## `GreensCDRP.GreensFunction.Reading.continuous_interior_expectation_ae`
**Paper.** Theorem 2.15(iii)
**Title.** Strong Feller property at interior times
**In words.** The expectation of a bounded Borel function of the path at a time strictly between the endpoints depends continuously on the inverse temperature, both times and the fixed endpoint.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one, simultaneously for all $r\in\mathbb R$, all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$ and all bounded Borel $f:\mathbb R\to\mathbb R$, the maps

$$(\beta,s,t,y)\mapsto E^{Q^\beta_{(s;\delta_y),(t;\zeta)}}[f(X_r)]\qquad\text{and}\qquad(\beta,s,t,x)\mapsto E^{Q^\beta_{(s;\mu),(t;\delta_x)}}[f(X_r)]$$

are well defined and continuous on $\lbrace(\beta,s,t,x)\in\mathbb R^4:s < r < t\rbrace$.

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.continuous_boundary_expectation_ae`
**Paper.** Theorem 2.15(iv)
**Title.** Continuity of polymer expectations up to the endpoint time
**In words.** For a continuous compactly supported test function, the expectation of the path at time $r$ remains continuous as the time of the fixed endpoint reaches $r$.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. On one event of probability one, simultaneously for all $r\in\mathbb R$, all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$ and all $f\in \mathcal C_c(\mathbb R)$:

- for every $t\ge r$, the map $(\beta,s,y)\mapsto E^{Q^\beta_{(s;\delta_y),(t;\zeta)}}[f(X_r)]$ is well defined and continuous on $\lbrace(\beta,s,y)\in\mathbb R^3:s\le r,\ s < t\rbrace$;
- for every $s\le r$, the map $(\beta,t,x)\mapsto E^{Q^\beta_{(s;\mu),(t;\delta_x)}}[f(X_r)]$ is well defined and continuous on $\lbrace(\beta,t,x)\in\mathbb R^3:t\ge r,\ s < t\rbrace$.

**Compared with the paper.** Same as the printed statement. Lean makes the range of the remaining time explicit: any $t\ge r$ in the first map and any $s\le r$ in the second, with $s < t$.

## `GreensCDRP.GreensFunction.Reading.greenFunction_strict_total_positivity_ae`
**Paper.** Theorem 2.16
**Title.** Strict total positivity of the Green's function
**In words.** All determinants of the Green's function at ordered starting and ending points are strictly positive.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Its Green's function is $Z_\beta(t,x\mid s,y)=\rho(t-s,x-y)\mathcal Z_\beta(t,x\mid s,y)$ for $s < t$, where $\rho$ is the heat kernel of $\frac12\partial_x^2$. On one event of probability one, simultaneously for all integers $n\ge 1$, all $s < t$, all $\beta\in\mathbb R$ and all $x_1 < \dots < x_n$ and $y_1 < \dots < y_n$,

$$\det\left[Z_\beta(t,x_j\mid s,y_i)\right]_{i,j=1}^n > 0.$$

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.polymer_stochastic_monotonicity_ae`
**Paper.** Proposition 2.17
**Title.** Stochastic monotonicity in the fixed endpoint
**In words.** Moving the fixed endpoint of a polymer to the right moves the whole path to the right, in the sense of stochastic order.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. Let $\mathcal M_{\mathrm{HE}}$ be the set of nonzero Borel measures $\mu$ on $\mathbb R$ with $\int e^{-ax^2}\mu(dx) < \infty$ for every $a > 0$. Let $Q^\beta_{(s;\mu),(t;\zeta)}$ be the measure-to-measure polymer law of Theorem 2.14(i), the mixture of point-to-point laws with initial measure $\mu$ at time $s$ and terminal measure $\zeta$ at time $t$. For probability measures $\mathbf P,\mathbf Q$ on $\mathcal C([s,t],\mathbb R)$, write $\mathbf P\le_{\mathrm{st}}\mathbf Q$ if $\int F d\mathbf P\le\int F d\mathbf Q$ for every bounded continuous $F$ that is increasing for the pointwise order of paths. On one event of probability one, simultaneously for all $s < t$, all $\beta\in\mathbb R$, all $x_1 < x_2$ and $y_1 < y_2$, and all $\mu,\zeta\in\mathcal M_{\mathrm{HE}}$,

$$Q^\beta_{(s;\delta_{y_1}),(t;\zeta)}\le_{\mathrm{st}}Q^\beta_{(s;\delta_{y_2}),(t;\zeta)}\qquad\text{and}\qquad Q^\beta_{(s;\mu),(t;\delta_{x_1})}\le_{\mathrm{st}}Q^\beta_{(s;\mu),(t;\delta_{x_2})}.$$

**Compared with the paper.** Same as the printed statement.

## `GreensCDRP.GreensFunction.Reading.fixed_holder_moment_le`
**Paper.** Proposition 3.8(ii), first estimate
**Title.** Hölder moment bound at fixed inverse temperature
**In words.** At a fixed inverse temperature, the moments of the Hölder seminorm of the normalized field on a bounded box, including equal times, are bounded explicitly in terms of the box, $\beta$ and the moments of $\mathcal Z_\beta(r,0\mid 0,0)$.
**Statement.** Let $p > 56$, $\alpha\in(0,\frac1{14}-\frac4p)$ and $\gamma\in(0,\frac12-\frac4p)$. There is a constant $C=C(p,\alpha,\gamma) > 0$ such that, for every space-time white noise $W$ on a probability space, every normalized Green field $\mathcal Z$ driven by $W$, every $\beta\in\mathbb R$ and all $T,K\ge 1$,

$$\mathbb E\left[\left|\mathcal Z_\beta\right|^p_{\mathcal C^{\alpha,\gamma}(T,K)}\right]\le C|\beta|^pT^{2p}K^p D_{4p,2T,\beta}^{1/4}.$$

Here $|\cdot|_{\mathcal C^{\alpha,\gamma}(T,K)}$ is the Hölder seminorm with exponent $\alpha$ in $s,t$ and $\gamma$ in $x,y$ over the set where $s\le t$, $s,t\in[-T,T]$ and $x,y\in[-K,K]$, and $D_{a,H,\beta}=\sup_{0\le r\le H}\mathbb E[\mathcal Z_\beta(r,0\mid 0,0)^a]$. The right side may be read in $[0,\infty]$.

**Compared with the paper.** Erratum. For $D_{p,T,\beta}$ read $D_{4p,2T,\beta}^{1/4}$, which is at least as large. The box contains durations up to $2T$. The ranges of $p,\alpha,\gamma$ and the powers of $|\beta|$, $T$ and $K$ are as printed. See the [errata](https://github.com/cjanjigi/KPZ/blob/main/docs/errata.md).

## `GreensCDRP.GreensFunction.Reading.gap_holder_moment_le`
**Paper.** Proposition 3.8(ii), second estimate
**Title.** Hölder moment bound away from equal times
**In words.** If the two times are at least $\delta$ apart, the Hölder exponent in time improves from below $1/14$ to below $1/4$, at the cost of a negative power of $\delta$.
**Statement.** Let $p > 56$, $\alpha\in(0,\frac14-\frac4p)$ and $\gamma\in(0,\frac12-\frac4p)$. There is a constant $C=C(p,\alpha,\gamma) > 0$ such that, for every space-time white noise $W$ on a probability space, every normalized Green field $\mathcal Z$ driven by $W$, every $\beta\in\mathbb R$, all $T,K\ge 1$ and all $\delta\in(0,1)$,

$$\mathbb E\left[\left|\mathcal Z_\beta\right|^p_{\mathcal C^{\alpha,\gamma}(T,K,\delta)}\right]\le C|\beta|^pT^{2p}K^p\delta^{-3p/2} D_{3p/2,2T,\beta}^{2/3}.$$

Here $|\cdot|_{\mathcal C^{\alpha,\gamma}(T,K,\delta)}$ is the Hölder seminorm with exponent $\alpha$ in $s,t$ and $\gamma$ in $x,y$ over the set where $t-s\ge\delta$, $s,t\in[-T,T]$ and $x,y\in[-K,K]$, and $D_{a,H,\beta}=\sup_{0\le r\le H}\mathbb E[\mathcal Z_\beta(r,0\mid 0,0)^a]$. The right side may be read in $[0,\infty]$.

**Compared with the paper.** Erratum. For $D_{p,T,\beta}$ read $D_{3p/2,2T,\beta}^{2/3}$, which is at least as large. The box contains durations up to $2T$. The ranges of the parameters and the powers of $|\beta|$, $T$, $K$ and $\delta$ are as printed. See the [errata](https://github.com/cjanjigi/KPZ/blob/main/docs/errata.md).

## `GreensCDRP.GreensFunction.Reading.power_sup_moments_le`
**Paper.** Corollary 3.10(i)–(ii)
**Title.** Moments of the supremum of the field and of its reciprocal
**In words.** The moments of the largest value of the normalized field on a bounded box, and of the largest value of its reciprocal, are bounded for all high orders, uniformly over bounded inverse temperatures and also at each fixed one. All the bounds except the first involve the moments of $\mathcal Z_\beta(r,0\mid 0,0)$.
**Statement.** There is $p_0 > 0$ such that for every $p\ge p_0$ there is a constant $C=C(p) > 0$ with the following property. Let $W$ be a space-time white noise on a probability space, let $\mathcal Z$ be a normalized Green field driven by $W$, and let $T,K,B > 1$. Write $\sup_{T,K}$ for the supremum over $s\le t$ in $[-T,T]$ and $x,y\in[-K,K]$, and $D_{a,H,\beta}=\sup_{0\le r\le H}\mathbb E[\mathcal Z_\beta(r,0\mid 0,0)^a]$. Then

- (i) uniformly in the inverse temperature,
  $$\mathbb E\left[\sup_{|\beta|\le B}\sup_{T,K}\mathcal Z_\beta(t,x\mid s,y)^p\right]\le Ce^{CB^pT^{p/4}}K^{3p},$$
  $$\mathbb E\left[\sup_{|\beta|\le B}\sup_{T,K}\mathcal Z_\beta(t,x\mid s,y)^{-p}\right]\le Ce^{CB^{2p}T^{p/2}}K^{3p} D_{-8p,2T,2B}^{1/4};$$
- (ii) for every $\beta\in\mathbb R$, with the same constant $C$,
  $$\mathbb E\left[\sup_{T,K}\mathcal Z_\beta(t,x\mid s,y)^p\right]\le C+C|\beta|^p(TK)^{3p} D_{p,2T,\beta},$$
  $$\mathbb E\left[\sup_{T,K}\mathcal Z_\beta(t,x\mid s,y)^{-p}\right]\le C+C|\beta|^p(TK)^{3p} D_{-8p,2T,\beta}^{1/4} D_{2p,2T,\beta}^{3/2}.$$

All quantities are in $[0,\infty]$. Powers are taken of $|\mathcal Z|$. In the suprema a negative power is $\infty$ where $\mathcal Z$ vanishes, and in $D$ it is $\infty$ wherever $\mathcal Z\le 0$. Almost surely $\mathcal Z > 0$, so these conventions play no role.

**Compared with the paper.** Part (i) is as printed. Erratum for (ii): add the constant $C$ to both right sides. See the [errata](https://github.com/cjanjigi/KPZ/blob/main/docs/errata.md).

## `GreensCDRP.GreensFunction.Reading.growth_and_holder_ae`
**Paper.** Corollary 3.10(iii)–(iv)
**Title.** Almost sure growth of the field, its reciprocal and its Hölder seminorm
**In words.** On growing spatial boxes the normalized field and its reciprocal are of smaller order than $K^4$, and the Hölder seminorm away from equal times is of smaller order than $K^7$.
**Statement.** Let $W$ be a space-time white noise on a probability space and let $\mathcal Z$ be a normalized Green field driven by $W$. On one event of probability one, simultaneously for all $T,B > 0$:

- (iii) as $K\to\infty$, with suprema over $s\le t$ in $[-T,T]$, $x,y\in[-K,K]$ and $\beta\in[-B,B]$,
  $$K^{-4}\sup \mathcal Z_\beta(t,x\mid s,y)\to 0\qquad\text{and}\qquad K^{-4}\sup \mathcal Z_\beta(t,x\mid s,y)^{-1}\to 0;$$
- (iv) for all $\alpha\in(0,1/4)$, $\gamma\in(0,1/2)$ and $\eta\in(0,1)$, as $K\to\infty$, $K^{-7}$ times the Hölder seminorm of $\mathcal Z$, with exponent $\alpha$ in $s,t$, $\gamma$ in $x,y$ and $\eta$ in $\beta$, over the set where $s,t\in[-T,T]$, $t-s\ge 1/K$, $x,y\in[-K,K]$ and $\beta\in[-B,B]$, tends to $0$.

**Compared with the paper.** Part (iii) is as printed, for all $B > 0$ on one event. In (iv) read $\alpha\in(0,1/4)$ and $\gamma\in(0,1/2)$, as in Theorem 2.5(iv) (typographical). The first exponent of $\mathcal C^{\alpha,\gamma,\eta}$ is the one in time.

## `GreensCDRP.GreensFunction.Reading.canonical_white_noise_iff`
**Paper.** No numbered result. Section 2, definition of white noise
**Title.** Two definitions of white noise agree
**In words.** The definition of white noise used for the canonical Hilbert-space construction is the same as the one used for the Green's function.
**Statement.** Let $\mathbb P$ be a measure on a measurable space and let $W(f)$, $f\in L^2(\mathbb R^2)$, be a family of real-valued functions on it. Then $W$ is a white noise in the sense of the canonical construction if and only if it is a white noise in the sense of the paper. Both definitions say that each $W(f)$ is measurable, that $W$ is a Gaussian process with mean zero and $\mathbb E[W(f)W(g)]=\int fg$, and that $W(af+bg)=aW(f)+bW(g)$ almost surely for each $a,b\in\mathbb R$ and $f,g\in L^2(\mathbb R^2)$.
**Compared with the paper.** This is a consistency check between two definitions with the same clauses. It has no counterpart in the paper.

## `GreensCDRP.GreensFunction.Reading.canonical_null_sigma_eq`
**Paper.** No numbered result. Section 2, the $\sigma$-algebra of null sets
**Title.** Two definitions of the null $\sigma$-algebra agree
**In words.** The canonical construction and the Green's function setting use the same $\sigma$-algebra of null events.
**Statement.** For every measure $\mathbb P$ on a measurable space $(\Omega,\mathcal F)$, the null $\sigma$-algebra of the canonical construction is equal to the null $\sigma$-algebra of the setting. Both are generated by the events $A\in\mathcal F$ with $\mathbb P(A)=0$.
**Compared with the paper.** This is a consistency check between two definitions with the same content. It has no counterpart in the paper.

## `GreensCDRP.GreensFunction.Reading.canonical_noise_sigma_eq`
**Paper.** No numbered result. Section 2, the $\sigma$-algebras of the noise
**Title.** The full noise $\sigma$-algebra is that of the band from $-\infty$ to $+\infty$
**In words.** The $\sigma$-algebra generated by the whole noise and the null events is the one obtained from the time band $[-\infty,+\infty]$.
**Statement.** Let $\mathbb P$ be a measure on a measurable space and let $W(f)$, $f\in L^2(\mathbb R^2)$, be a family of real-valued functions on it. The $\sigma$-algebra generated by all $W(f)$ and by the null events is equal to $\mathcal F^{W,0}_{-\infty,\infty}$, where $\mathcal F^{W,0}_{a,b}$ is generated by the null events and by the $W(f)$ with $f=0$ almost everywhere outside $[a,b]\times\mathbb R$.
**Compared with the paper.** This is a consistency check between two definitions. It has no counterpart in the paper.

## `GreensCDRP.GreensFunction.Reading.exists_completed_polymer_model`
**Paper.** No numbered result. Section 2, the standing assumptions on the probability space
**Title.** A complete Polish probability space with all the required structure
**In words.** The assumptions of Section 2 can be satisfied: there is one complete probability space, the dual of a Hilbert space of test functions, that carries a white noise, all the noise symmetries, compatible filtrations and a normalized Green field.
**Statement.** There exist

- a continuous linear map $\iota$ from $\mathcal H=\ell^2(\mathbb N^2)$ to $L^2(\mathbb R^2)$, where $\mathbb N$ includes $0$, such that the Hermite coefficient of $\iota h$ of index $(i,j)$ is $h_{i,j}/(4(1+i+j)^2)$;
- linear isometric bijections $U_q$ of $L^2(\mathbb R^2)$, one for each shift, shear, time reflection, space reflection, dilation and negation $q$, that act by the formulas of Section 2, and continuous linear bijections $\mathsf R_q$ of $\mathcal H$ with $\iota\mathsf R_q=U_q\iota$;
- a Borel probability measure $\mu$ on the dual space $\mathcal H^\ast$ with $\int e^{i\varphi(h)}\mu(d\varphi)=e^{-\lVert\iota h\rVert^2/2}$ for all $h\in\mathcal H$;
- a white noise $W$ on $(\mathcal H^\ast,\mu)$ with $W(\iota h)(\varphi)=\varphi(h)$ for all $h\in\mathcal H$ and $\varphi\in\mathcal H^\ast$;
- continuous linear bijections $G_q$ of $\mathcal H^\ast$ given by $G_q\varphi=\varphi\circ\mathsf R_{q^{-1}}$, such that the group they generate preserves $\mu$.

With $\mathbb P$ the completion of $\mu$, on the completed $\sigma$-algebra $\mathcal F$, the following hold.

- $\mathcal F$ is generated by the noise and the null events. The space $\mathcal H^\ast$ is Polish, $\mathcal F$ contains its Borel sets, $\mathbb P$ is a complete probability measure, and $W$ is a white noise under $\mathbb P$.
- The group generated by the $G_q$ preserves $\mathbb P$, and for each $q$ and $f\in L^2(\mathbb R^2)$, almost surely $W(f)\circ G_q=W(U_{q^{-1}}f)$.
- Each nonzero shift and each shear with nonzero velocity is strongly mixing: its iterates $G^n$ satisfy $\mathbb P(A\cap G^{-n}B)\to \mathbb P(A)\mathbb P(B)$ for all $A,B\in\mathcal F$.
- For every $s\in\mathbb R$, the $\sigma$-algebras $\mathcal F^W_{s,t}$, $t\ge s$, are contained in $\mathcal F$ and increase in $t$. For $s < t$, $\mathcal F^W_{s,t}$ contains the noise in $[s,t]$. For $t\ge s$, $\mathcal F^W_{s,t}$ is independent of the noise in $[t,\infty)$.
- There is a normalized Green field driven by $W$ on this space.

**Compared with the paper.** The paper assumes such a space and refers to the companion paper of Janjigian, Rassoul-Agha and Seppäläinen for a Polish example. The statement here is the existence of a Polish example, together with mixing of shifts and shears, which the present paper does not assume.

## `GreensCDRP.GreensFunction.Reading.canonical_noise_covariances`
**Paper.** No numbered result. Section 2, action of the symmetries on the noise
**Title.** The canonical space carries the noise symmetries
**In words.** On the completed canonical space, the maps $G_q$ of the canonical construction preserve the measure and act on the noise as Proposition 2.2 requires. That such maps exist is part of the preceding theorem.
**Statement.** Let $\mathcal H=\ell^2(\mathbb N^2)$, and let $\iota:\mathcal H\to L^2(\mathbb R^2)$, $U_q$ and $\mathsf R_q$ be as in the canonical construction: $\iota$ has the weights $(4(1+i+j)^2)^{-1}$ in the Hermite basis, $U_q$ is the action of the symmetry $q$ on $L^2(\mathbb R^2)$, and $\iota\mathsf R_q=U_q\iota$. Let $\mu$ be a Borel probability measure on $\mathcal H^\ast$ with $\int e^{i\varphi(h)}\mu(d\varphi)=e^{-\lVert\iota h\rVert^2/2}$. Let $W$ be a white noise on $(\mathcal H^\ast,\mu)$ with $W(\iota h)(\varphi)=\varphi(h)$ for all $h,\varphi$, and let $G_q$ be continuous linear bijections of $\mathcal H^\ast$ with $G_q\varphi=\varphi\circ\mathsf R_{q^{-1}}$. With $\mathbb P$ the completion of $\mu$, $\mathbb P$ is a complete probability measure, $W$ is a white noise under $\mathbb P$, every $G_q$ preserves $\mathbb P$, and each of the following identities holds almost surely for each fixed $f\in L^2(\mathbb R^2)$ and each fixed value of its parameters. The exceptional event may depend on $f$ and on the parameters.

- $W(f)\circ G=W(g)$ with $g(t,x)=f(t+u,x+z)$, where $G$ is the shift by $(-u,-z)$, for each $u,z\in\mathbb R$;
- $W(f)\circ G=W(g)$ with $g(t,x)=f(-t,x)$ for the time reflection $G$, and with $g(t,x)=f(t,-x)$ for the space reflection $G$;
- $W(f)\circ G=W(g)$ with $g(t,x)=f(t,x+\nu(t-r))$, where $G$ is the shear about time $r$ with velocity $-\nu$, for each $r,\nu\in\mathbb R$;
- $W(f)\circ G=W(g)$ with $g(t,x)=\lambda^{3/2}f(\lambda^2t,\lambda x)$, where $G$ is the dilation with factors $\lambda^{-2}$ and $\lambda^{-1}$, for each $\lambda > 0$;
- $W(f)\circ G=W(-f)$ for the negation $G$.

**Compared with the paper.** These are the actions on the noise that the paper assumes in Section 2, for dilations only in the diffusive case used in Proposition 2.2(iv). They are the hypotheses of the covariance statements. The covariance of the Green's function itself is not part of this conclusion.

## `GreensCDRP.GreensFunction.Reading.product_noise_covariances`
**Paper.** No numbered result. Section 2, action of the symmetries on the noise
**Title.** The noise symmetries with additional independent randomness
**In words.** The noise symmetries still exist after enlarging the canonical space by an independent random variable, which they leave unchanged.
**Statement.** Let $\mathcal H$, $\iota$, $U_q$, $\mathsf R_q$, $\mu$, $W$ and $G_q$ be as in the canonical construction: $\iota:\mathcal H=\ell^2(\mathbb N^2)\to L^2(\mathbb R^2)$ has the weights $(4(1+i+j)^2)^{-1}$ in the Hermite basis, $\iota\mathsf R_q=U_q\iota$, $\mu$ is a Borel probability measure on $\mathcal H^\ast$ with $\int e^{i\varphi(h)}\mu(d\varphi)=e^{-\lVert\iota h\rVert^2/2}$, $W$ is a white noise under $\mu$ with $W(\iota h)(\varphi)=\varphi(h)$, and $G_q\varphi=\varphi\circ\mathsf R_{q^{-1}}$. Let $\Xi$ be a Polish space with its Borel $\sigma$-algebra and let $\mathbb Q$ be a probability measure on $\Xi$. On $\mathcal H^\ast\times\Xi$ put

$$\widetilde W(f)(\varphi,\xi)=W(f)(\varphi),\qquad\widetilde G_q(\varphi,\xi)=(G_q\varphi,\xi),$$

and let $\mathbb P$ be the completion of $\mu\otimes\mathbb Q$. Then $\mathbb P$ is a complete probability measure, $\widetilde W$ is a white noise under $\mathbb P$, every $\widetilde G_q$ preserves $\mathbb P$, and each of the following identities holds almost surely for each fixed $f\in L^2(\mathbb R^2)$ and each fixed value of its parameters. The exceptional event may depend on $f$ and on the parameters.

- $\widetilde W(f)\circ\widetilde G=\widetilde W(g)$ with $g(t,x)=f(t+u,x+z)$, where $\widetilde G$ comes from the shift by $(-u,-z)$, for each $u,z\in\mathbb R$;
- the same with $g(t,x)=f(-t,x)$ for the time reflection, and with $g(t,x)=f(t,-x)$ for the space reflection;
- the same with $g(t,x)=f(t,x+\nu(t-r))$, where $\widetilde G$ comes from the shear about time $r$ with velocity $-\nu$, for each $r,\nu\in\mathbb R$;
- the same with $g(t,x)=\lambda^{3/2}f(\lambda^2t,\lambda x)$, where $\widetilde G$ comes from the dilation with factors $\lambda^{-2}$ and $\lambda^{-1}$, for each $\lambda > 0$;
- $\widetilde W(f)\circ\widetilde G=\widetilde W(-f)$ for the negation.

**Compared with the paper.** The paper does not discuss product spaces. As in the case without the extra coordinate, the conclusion concerns the action on the noise and does not mention the Green's function.
