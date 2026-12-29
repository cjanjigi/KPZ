# Errata

[Paper catalogue](../README.md#paper-catalogue) · **[Interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/)** · [Notation](notation.md)

This page corrects printed statements of the papers formalized here. A **correction** concerns a statement that does not hold as printed. Each entry gives the printed text, the corrected text and the effect on the rest of the paper. **Typographical corrections** are listed separately. Where a Lean statement is linked, Lean proves the corrected statement. Notation and numbering are those of the version named at the head of each section.

## The Green's function of the parabolic Anderson model and the continuum directed polymer

Tom Alberts, Christopher Janjigian, Firas Rassoul-Agha and Timo Seppäläinen, [arXiv:2208.11255v3](https://arxiv.org/abs/2208.11255v3).

**The theorems of Section 2 hold as printed.** The corrections concern auxiliary estimates in Sections 3–5 and the appendices.

Here $D_{p,t,\beta}=\sup_{0\le s\le t}\mathbb E[\mathcal Z_\beta(s,0\mid 0,0)^p]$, as in Section 3.

| Result | What changes |
| --- | --- |
| [Theorem B.1](#theorem-b1-kolmogorovchentsov) | Hölder range when the exponents differ between coordinates |
| [Remark 3.3](#remark-33) | Value of a Lyapunov exponent |
| [Lemma 3.5](#lemma-35) | $p\ge4$ in place of $p>2$ |
| [Lemma 3.6](#lemma-36) | The moment factor depends on $\beta$, and $\delta\le1$ |
| [Proposition 3.7](#proposition-37) | $B\ge1$ in place of $B>0$ |
| [Proposition 3.8(ii)](#proposition-38ii) | Order and time horizon of the moment factor |
| [Corollary 3.10(ii)](#corollary-310ii) | An additive constant |
| [Lemma 4.3(i)](#lemma-43i) | The constant depends on a lower bound for $t-s$ |
| [Proposition 5.1(iii)](#proposition-51iii) | A strict inequality |
| [Proposition 5.2(i)](#proposition-52i-second-identity) | The event in the second identity |
| [Appendix A](#appendix-a-enlarged-filtration) | The independence assumption on random initial data |
| [Proposition C.10(ii)](#proposition-c10ii) | $\delta\le1$ |

### Theorem B.1 (Kolmogorov–Chentsov)

**Printed.** Suppose $\mathbb E[\varrho(X_s,X_r)^\nu]\le A\sum_{i=1}^d|s^i-r^i|^{d+\alpha_i}$. Then the Hölder bound holds for all $\sigma_i\in(0,\alpha_i/\nu)$.

**Read.** If all $\alpha_i$ are equal, the statement is as printed. In general, let $\tau_i=d+\alpha_i$. The Hölder bound holds for $0<\sigma_i<\frac{\tau_i}{\nu}\bigl(1-\sum_j\tau_j^{-1}\bigr)$, with a constant $A C(d,\alpha,\nu,\sigma)$ on the right side.

**Effect.** None on the main results. The continuous modification in part (a), and part (b), hold as printed. Lemma 4.3 uses the case of equal exponents. Proposition 3.8 uses different exponents, and its printed Hölder ranges follow from the corrected theorem and moments of higher order.

**Lean.** [Equal exponents](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-b.1&statement=GreensCDRP.kolmogorov_chentsov_isotropic&view=reading) · [General exponents](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=theorem-b.1&statement=GreensCDRP.kolmogorov_chentsov_anisotropic&view=reading)

### Remark 3.3

**Printed.** For all $p>0$, $\lim_{t\to\infty}t^{-1}\log D_{p,t,1}=\frac{p^3-p}{12}$.

**Read.** For $p>1$ the limit is $\frac{p^3-p}{24}$. For $0<p\le 1$ it is $0$.

**Effect.** None. The remark is not used.

### Lemma 3.5

**Printed.** For each $p>2$.

**Read.** For each $p\ge 4$, with the same bound. For every $p\ge2$ the bound holds with $e^{C\beta_1^4t}$ in place of $e^{C|\beta_1|^pt^{p/4}}$.

**Effect.** None. The lemma is used only for $p>14$.

**Lean.** [Statement for $p\ge4$](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=lemma-3.5&statement=GreensCDRP.chaos_inverse_temperature_increment_moment_le&view=reading)

### Lemma 3.6

**Printed.** Both bounds have the factor $\sup_{0\le s\le T}\mathbb E[\mathcal Z_1(s,0\mid0,0)^p]$. The second bound holds for each $\delta>0$.

**Read.** The factor is $D_{p,T,\beta}$, and the second bound holds for $0<\delta\le1$.

**Effect.** None. The lemma is used in the proof of Proposition 3.7, whose statement has the factor $D_{p,T,B}$ and $\delta<1$.

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=lemma-3.6&statement=GreensCDRP.chaos_time_increment_moment_le_min_gap_le_one&view=reading)

### Proposition 3.7

**Printed.** $B>0$ throughout.

**Read.** $B\ge1$ in the second display of (i) and in (ii) and (iii). The first display of (i) holds for every $B>0$.

**Effect.** None. The proposition is applied with $B\ge1$. For $B<1$ one can use the bounds with $B=1$.

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=proposition-3.7&view=reading)

### Proposition 3.8(ii)

**Printed.** Both bounds have the factor $D_{p,T,\beta}$.

**Read.** The factor is $D_{4p,2T,\beta}^{1/4}$ in the first bound and $D_{3p/2,2T,\beta}^{2/3}$ in the second.

**Effect.** None on later results. Corollary 3.10(ii) is stated with the horizon $2T$.

**Lean.** [First bound](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=proposition-3.8&statement=GreensCDRP.normalizedGreenField_holder_moment_le_fixed_inverse_temperature_v2&view=reading) · [Second bound](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=proposition-3.8&statement=GreensCDRP.normalizedGreenField_holder_moment_le_fixed_inverse_temperature_of_pos_time_gap_v2&view=reading)

### Corollary 3.10(ii)

**Printed.** The right sides are $C D_{p,2T,\beta}|\beta|^p(TK)^{3p}$ and $C D_{-8p,2T,\beta}^{1/4}D_{2p,2T,\beta}^{3/2}|\beta|^p(TK)^{3p}$.

**Read.** Add $C$ to both right sides.

**Effect.** None. No later result of the paper uses (ii).

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=corollary-3.10&statement=GreensCDRP.normalizedGreenField_sup_and_reciprocal_sup_moments_le_v2&view=reading)

### Lemma 4.3(i)

**Printed.** $C=C(T,B,\eta,\epsilon,\omega)$ for all $s<t$ in $[-T,T]$.

**Read.** Let $\delta>0$. Then $C=C(T,B,\eta,\epsilon,\delta,\omega)$ for all $s<t$ in $[-T,T]$ with $t-s\ge\delta$.

**Effect.** None. Later results use (i) at fixed $s<t$. Part (ii) holds as printed.

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=lemma-4.3&statement=GreensCDRP.p2pPolymer_lintegral_pathHolderSeminorm_le_ae&view=reading)

### Proposition 5.1(iii)

**Printed.** For some $a\le\frac1{2(t-s)}$.

**Read.** For some $a<\frac1{2(t-s)}$.

**Effect.** None. Theorem 2.15(ii) allows a choice of $a<\frac1{2(t-s)}$.

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=proposition-5.1&statement=GreensCDRP.m2mPolymer_totalVariation_tendsto_of_formalTV_tendstoVaguely_ae&view=reading)

### Proposition 5.2(i), second identity

**Printed.** The event is $\lbrace\tau^{(n)}_{s:t}>r\rbrace$, no collision on $[s,r]$.

**Read.** The event is no collision on $[r,t]$.

**Effect.** None on the main results. The proof of Theorem 2.16 uses the second identity, and it applies with the corrected event.

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=proposition-5.2&statement=GreensCDRP.karlin_mcgregor_and_strict_total_positivity_ae&view=reading)

### Appendix A, enlarged filtration

**Printed.** $X$ is independent of the white noise after time $s$.

**Read.** $X$ and the white noise before time $s$ are jointly independent of the white noise after time $s$.

**Effect.** None. The random initial data in the paper are functions of the past noise and satisfy the corrected assumption.

**Lean.** [Statement](../GreensCDRP/Frozen/MildSolutions/NoiseFiltrationWithCompatible.lean)

### Proposition C.10(ii)

**Printed.** For $\delta>0$.

**Read.** For $0<\delta\le1$.

**Effect.** None on later results. The bound is used with $\delta<1$, except in Lemma 3.6, which is corrected above.

**Lean.** [Statement](https://cjanjigi.github.io/KPZ/docs/?paper=greens-cdrp&result=proposition-c.10&statement=GreensCDRP.integral_bridge_time_increment_sq_le_min_gap_le_one&view=reading)

### Typographical corrections

The intended statement is clear from the context in each case.

| Place | Printed | Read |
| --- | --- | --- |
| Section 1, definition of the point-to-point polymer | $x_0=x$, $x_{k+1}=y$ | $x_0=y$, $x_{k+1}=x$, as in Theorem 2.13(ii) |
| Corollary 3.10(iv) | $\alpha\in(0,1/2)$, $\gamma\in(0,1/4)$ | $\alpha\in(0,1/4)$, $\gamma\in(0,1/2)$, as in Theorem 2.5(iv). The first exponent is the one in time |

## Other papers

The scope of each result in the [interactive graph and Lean guide](https://cjanjigi.github.io/KPZ/docs/) says where a formalized statement differs from the printed one.
