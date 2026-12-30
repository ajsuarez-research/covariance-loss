# Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing

- **Author:** Adam J. Suarez
- **Date:** December 2026
- **Version:** `v1.0.0`
- **Edition:** Main paper (25 pp.) — [Main paper PDF](article.pdf) · [Main + supplement TeX](main-supplement-tex.zip) · [Interactive Lean reader](v1.0.0/reader/) · [Lean verification](verification/) · [Paper overview](./)
- **Other editions:** [Complete preprint PDF](reading.pdf) (108 pp.) · [Complete preprint Markdown](paper.md) · [Preprint TeX](preprint-tex.zip) · [Supplement PDF](supplement.pdf) (87 pp.) · [Supplement Markdown](supplement.md)
- **Terms:** Manuscript © 2026 Adam J. Suarez (Main paper, v1.0.0) ([Paper terms](LICENSE-PAPER.txt) — personal study/research read & download; excluded from software license) · Lean formalization & reader software: [Apache 2.0](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md) · [Licenses overview](LICENSES.md)

> Full-text UTF-8 Markdown edition with LaTeX mathematics (`$...$` / `$$...$$`). Formalized statements carry permanent IDs linked to the versioned Lean reader.

**Abstract.** Under independent sampling, a consistent predictive-resampling rule can yield nominal $95\%$ equal-tailed intervals covering only $83.42\%$ in the limit, matching an unsmoothed Pólya urn stopped early. With unit harmonic weights and current-law-preserving Markov smoothing, continuation can remove conditional variance relative to Dirichlet continuation from the same predictive law (*covariance loss*). For a bounded nondegenerate scalar feature, require at least nominal asymptotic equal-tailed coverage across confidence levels and fixed local tilts. Pairing this coverage with a level-averaged squared half-width asymptotically at most the efficient Gaussian value is equivalent to first-order Bayesian-bootstrap agreement in conditional quadratic Wasserstein distance around the empirical mean. Even under this agreement, the width bound leaves covariance loss unidentified. A one-sided predictive-variance ceiling implies the width bound and, with local coverage at levels dense in an interval up to one, forces variance consistency and vanishing $n$-scaled loss. Dropping the width bound allows exact all-level coverage with unbounded inefficiency, while testing levels bounded away from one can still hide positive loss. Refining dyadic grids keep positive finite-time densities and calibrate nondegenerate bounded Lipschitz features, including cell widths of order $n^{-1/3}$ under smoothness and tail conditions on the log density ratio.

**MSC 2020:** Primary: 62G20;62F15; Secondary: 60G42;62G15;62L20

**Keywords:** Bernstein–von Mises theorem; Conditionally identically distributed sequence; Dirichlet process; Frequentist coverage; Martingale posterior; Predictive resampling; Stochastic approximation

<a id="S1"></a>

## 1 Introduction

Why can a nominal $95\%$ equal-tailed credible interval from predictive resampling cover only $83.42\%$ of the time? Consider a two-color urn under independent $\operatorname{Bernoulli}(p)$ sampling ($p\in(0,1)$, $\sigma^{2}=p(1-p)$) with concentration $a>0$ and interior initial proportions $(q_{0},1-q_{0})$. Giving refresh weight $c\in(1/2,1)$ to the observed color and distributing $1-c$ in the current proportions updates the color-$1$ probability by $q_{i+1}=q_{i}+c(X_{i+1}-q_{i})/(a+i+1)$. Then $q_{n}\to p$ almost surely, yet downweighting new draws inflates the asymptotic sampling variance of $n^{1/2}(q_{n}-p)$ to $\{c^{2}/(2c-1)\}\sigma^{2}$ (Chung, [1954](#bib.bib18), Theorem 9) while shrinking the limiting conditional variance of $n^{1/2}(q_{\infty}-q_{n})$ to $c^{2}\sigma^{2}$ ([Section 5](#S5)). At $c=3/4$, sampling variance is twice continuation variance, giving $83.42\%$ limiting coverage. Stopping an unsmoothed Pólya urn early at $N=2n$ gives the exact same $83.42\%$ limit. There sampling variance stays $\sigma^{2}$, while truncation leaves half the continuation variance ([Section 6.3](#S6.SS3)). Simulating longer cures early stopping, not persistent smoothing. Across samples the fitted center moves; given one sample, continuation reflects only conditional spread, so frequentist calibration is separate from working-law convergence.

Predictive resampling (Fong, Holmes and Walker, [2023](#bib.bib22)) quantifies uncertainty without a prior over parameters by simulating future draws sequentially and taking the conditional law of the random limit as a *martingale posterior*. Related conditionally identically distributed (c.i.d.) rules are framed by their authors as Bayesian predictive inference (Berti, Pratelli and Rigo, [2004](#bib.bib5); Berti et al., [2021](#bib.bib10); Fortini and Petrone, [2020](#bib.bib26)), though directly specified rules need not arise from conditioning a prior. For independent observations $X_{1},\ldots,X_{n}\sim P$ on a standard Borel space $E$, starting from an initial opinion $Q_{0}$ and concentration $a>0$, a history-dependent Markov kernel $K_{i}$ satisfying $Q_{i}K_{i}=Q_{i}$ updates the predictive distribution by

$$
Q_{i+1}=Q_{i}+\frac{K_{i}(X_{i+1},\cdot)-Q_{i}}{a+i+1}.
$$

Invariance makes $(Q_{i})_{i\geq n}$ a martingale under continuation ($X_{i+1}\sim Q_{i}$, $i\geq n$) with weak limit $Q_{\infty}$; at $K_{i}=I$, continuation is a Blackwell–MacQueen Pólya urn (Blackwell and MacQueen, [1973](#bib.bib14)) yielding $\operatorname{DP}\{(a+n)Q_{n}\}$. Unit harmonic weight governs our undercoverage analysis: under identity updates, slower power-law weights $(a+i+1)^{-\zeta}$ ($\zeta\in(1/2,1)$) push coverage toward $100\%$ ([Remark 5.7](#S5.Thmtheorem7)). For any Hilbert feature $\Phi$ with $Q_{n}\|\Phi\|^{2}<\infty$, coupling the smoothed path to one $\operatorname{DP}\{(a+n)Q_{n}\}$ draw contracts centered means in convex order and writes the posterior covariance reduction relative to $\operatorname{DP}\{(a+n)Q_{n}\}$, or *covariance loss*, as an exact harmonic sum of expected future within-kernel deficits, with $n$-scaled trace $\Omega_{n}$ ([Theorem 3.1](#S3.Thmtheorem1)).

[Theorem 3.5](#S3.Thmtheorem5) characterizes calibration for bounded scalar $f$ ($\sigma^{2}=\operatorname{Var}_{P}(f)>0$) along local tilts $dP_{n,h}=\{1+hn^{-1/2}(f-Pf)/\sigma\}\,dP$ ($h\in\mathbb{R}$) under a fixed strategy. At least nominal asymptotic equal-tailed coverage for every fixed $h$ and all confidence levels (or a dense set of them), with integrated squared half-width $W_{n}\leq 1+o_{P}(1)$ in $\sigma/n^{1/2}$ units, is equivalent to first-order Bayesian-bootstrap agreement (Rubin, [1981](#bib.bib44); Lo, [1987](#bib.bib40)): $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-\mathbb{P}_{n}f)\}\to N(0,\sigma^{2})$ in $\mathsf{W}_{2}$ in $P^{\infty}$-probability ([Section 3.3](#S3.SS3)). The predictive-variance ceiling $[\operatorname{Var}_{Q_{n}}(f)-\sigma^{2}]_{+}\to 0$ implies $W_{n}\leq 1+o_{P}(1)$ and needs local coverage only at levels dense in some $(1-\alpha_{0},1)$ to force $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$, $\Omega_{n}(f)\to 0$, $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\to 0$, and all-level calibration; width alone leaves $\Omega_{n}(f)$ unidentified. Without the width bound, a full-support four-point rule achieves exact all-level tilted coverage with positive loss and unbounded inefficiency ([Proposition 3.6](#S3.Thmtheorem6)); under the ceiling, a stopped Brownian urn achieves exact $95\%$ tilted coverage (overcovering below $95\%$, [Proposition 3.7](#S3.Thmtheorem7)) and a clipped-normal rule in the supplement achieves exact coverage up to any cutoff $1-\alpha_{0}<1$, both with positive loss.

At full-support $p\in\Delta_{d}^{\circ}$ ($d\geq 2$) from any $q_{0}\in\Delta_{d}$, window contiguity reduces local non-undercoverage for every coordinate $e_{j}$ (under its own tilts) to repeated-sampling conditions on realized kernels and fitted means ([Theorem 4.1](#S4.Thmtheorem1)), ruling out continuous interior smoothers with $K(p)\neq I_{d}$ ([Corollary 5.1](#S5.Thmtheorem1)). Under almost-sure consistency and stability for every eigenvalue $\lambda$ of $K(p)^{T}$ on the simplex tangent space ($\operatorname{Re}\lambda>1/2$), the asymptotic sampling, multinomial, and continuation covariances satisfy $V\succeq\Sigma\succeq\Gamma$, with $V\neq\Gamma$ when $K(p)\neq I_{d}$ and equality possible on contrasts fixed by $K(p)$ ([Theorem 5.2](#S5.Thmtheorem2) and [Corollary 5.3](#S5.Thmtheorem3)). Any nonzero tangent eigenvalue of $K(p)^{T}$ with $\operatorname{Re}\lambda\leq 1/2$ drives joint Euclidean-ball coverage to zero ([Theorem 5.5](#S5.Thmtheorem5)), as at the uniform law for a unit-harmonic, common-rate, fixed-order binary flip-$1/4$ adaptation of Agnoletto, Rigon and Dunson ([2026b](#bib.bib2)). Outside $\Delta_{d}^{\circ}$, centering and future loss decouple ([Proposition 4.3](#S4.Thmtheorem3)).

[Section 6](#S6) develops two sufficient calibration regimes. On $\mathbb{R}$ from a positive initial density, refining dyadic grids (Berti et al., [2021](#bib.bib10), [2023a](#bib.bib11)) keep positive finite-time densities and calibrate nondegenerate bounded Lipschitz features under [Proposition 6.1](#S6.Thmtheorem1)(a) (widths $\sum_{i<n}w_{i}=o(n^{1/2})$ for arbitrary Borel $P$) or [Proposition 6.1](#S6.Thmtheorem1)(b) (including widths as large as order $n^{-1/3}$ in its smooth-ratio class). Separate summability gives density-valued limits (Berti, Pratelli and Rigo, [2013](#bib.bib7)) and total-variation consistency for sampling densities ([Proposition 6.1](#S6.Thmtheorem1)(c)). Without localization, no-reset waning budgets calibrate at $o(n^{1/2})$ in general and $o(n)$ under bounded operators while approaching $\mathbb{P}_{n}$ in total variation ([Proposition 6.2](#S6.Thmtheorem2) and [Theorem 6.3](#S6.Thmtheorem3)). For finite horizons $N/n\to r\in(1,\infty)$, [Section 6.3](#S6.SS3) compares $(1-n/N)^{-1/2}$ rescaling with $\operatorname{DP}\{(a+N)Q_{N}\}$ completion. Completion is exact for unsmoothed post-$N$ tails ($K_{i}=I$, $i\geq N$) and otherwise controlled in squared $\mathsf{W}_{2,\mathcal{H}}$ by the post-$N$ $n$-scaled loss.

Our unit-harmonic class covers fixed-kernel Dirichlet sequences (Berti et al., [2023b](#bib.bib12)), refining partitions (Berti et al., [2021](#bib.bib10), [2023a](#bib.bib11)), unit-weight discrete Metropolis–Hastings rules (Agnoletto, Rigon and Dunson, [2026b](#bib.bib2), rule MAD-1), and unit-weight Gaussian-copula updates (Hahn, Martin and Walker, [2018](#bib.bib33); Holmes and Walker, [2023](#bib.bib35)), also from a fitted start (Bissiri and Walker, [2025](#bib.bib13), (17)). For a continuous distribution function, interior rows, and $0<|\rho|<1$ ($\rho=0$ is complete refresh), the larger weight of Fong, Holmes and Walker ([2023](#bib.bib22)) eventually leaves this Markov class ([Remark 5.7](#S5.Thmtheorem7)). Prior work gives working-law central limit theorems (Berti, Pratelli and Rigo, [2021](#bib.bib8); Fortini and Petrone, [2020](#bib.bib26), [2025](#bib.bib29); Fortini et al., [2026a](#bib.bib30)), also for regression (Agnoletto, Rigon and Dunson, [2026a](#bib.bib1), Theorem 2), and frequentist results for parametric (Fong and Yiu, [2026a](#bib.bib23)) and quantile (Fong and Yiu, [2026b](#bib.bib24), Theorems 3–4) continuations. Wang, Fong and Frazier ([2026](#bib.bib49)) express equal-tailed interval coverage through the limiting sampling and continuation variances in Corollary 1(i), note in Appendix C.2.1 that the two can differ even when the predictive limit equals $P$, and propose bootstrap bagging as a conservative remedy. Here we characterize external frequentist calibration of unadjusted nonparametric martingale posteriors. The supplementary material (Suarez, [2026c](#bib.bib47)) contains the proofs and the code for [Figure 1](#S4.F1).

<a id="S2"></a>

## 2 Two laws and one predictive strategy

### 2.1 Invariant harmonic updates and simulated continuation

Let $E$ be a standard Borel space. On $E^{\mathbb{N}}$, write $X_{1},X_{2},\ldots$ for the coordinate observations, $\mathcal{F}_{n}=\sigma(X_{1},\ldots,X_{n})$ for the $\sigma$-field of the first $n$ observations ($\mathcal{F}_{0}$ trivial), and $\mathbb{P}_{n}=n^{-1}\sum_{j=1}^{n}\delta_{X_{j}}$ for the empirical distribution. Write $Qf=\int f\,dQ$ for $Q$-integrable $f$. Unsubscripted logarithms are natural.

Fix an initial opinion, $Q_{0}$, on $E$, and a concentration parameter $a>0$. After each finite history $x_{1:n}\in E^{n}$ ($n\geq 0$), the observer specifies a Markov kernel $K_{n}$ such that $(x_{1:n},x)\mapsto K_{n}(x_{1:n},x,A)$ is Borel measurable on $E^{n}\times E$ and $(Q_{n}K_{n})(A)=\int K_{n}(x_{1:n},x,A)\,Q_{n}(dx)=Q_{n}(A)$ for every Borel set $A\subseteq E$. Suppressing $X_{1:n}$ in $K_{n}(X_{n+1},\cdot)$, the opinion updates at unit harmonic step weight $\gamma_{n+1}=(a+n+1)^{-1}$ by

<a id="S2.E1"></a>

$$
Q_{n+1}=Q_{n}+\frac{K_{n}(X_{n+1},\cdot)-Q_{n}}{a+n+1}.
\tag{2.1}
$$

This unit harmonic weight matches the Pólya urn and defines the scope of our undercoverage analysis; under identity updates, larger power-law weights $(a+n+1)^{-\zeta}$ ($\zeta\in(1/2,1)$) yield asymptotic overcoverage ([Remark 5.7](#S5.Thmtheorem7)). Any recursion with predictable step weight $g_{n}/(a+n+1)$ and a $Q_{n}$-invariant Markov kernel $K_{n}$ enters ([2.1](#S2.E1)) through $\widetilde{K}_{n}=g_{n}K_{n}+(1-g_{n})Q_{n}$ whenever $0\leq g_{n}\leq 1$, or when $g_{n}>1$ and $K_{n}(x,\cdot)\geq(1-g_{n}^{-1})Q_{n}$ for every $x\in E$; weights $g_{n}>1$ violating this minorization leave the Markov class ([2.1](#S2.E1)) ([Remark 5.7](#S5.Thmtheorem7)).

Write $\mathsf{R}$ for the working law on $E^{\mathbb{N}}$ generated by $X_{n+1}\mid\mathcal{F}_{n}\sim Q_{n}$, with prefix laws $\mathsf{R}_{n}$. By Berti, Pratelli and Rigo ([2012](#bib.bib6), Theorem 3.1) and Berti et al. ([2021](#bib.bib10), Theorem 3), the sequence is c.i.d. if and only if $Q_{n}$ is stationary for $x\mapsto Q_{n+1}(x_{1:n},x)$ at the empty history and for $\mathsf{R}_{n}$-almost every $x_{1:n}$ thereafter. Integrating ([2.1](#S2.E1)) against $Q_{n}(dx)$ reduces this to $Q_{n}K_{n}=Q_{n}$. We impose it for every $x_{1:n}$, so under continuation from any supplied history $(Q_{i}f)_{i\geq n}$ is a martingale for each bounded Borel $f$, without requiring exchangeability (Kallenberg, [1988](#bib.bib37), Proposition 2.2). See also Berti, Pratelli and Rigo ([2004](#bib.bib5)). For $K_{n}=K$ fixed across steps and histories, this is equivalent to $Q_{0}K=Q_{0}$ and $K(x,\cdot)K=K(x,\cdot)$ for all $x$, giving a pointwise version of the kernel-based Dirichlet construction (Fortini, Petrone and Sariev, [2021](#bib.bib27); Berti et al., [2023b](#bib.bib12)) (Supplement, Section A.2). Write $\mathsf{P}_{n,x_{1:n}}^{*}$ for the continuation law on $E^{\mathbb{N}}$ from $x_{1:n}\in E^{n}$, drawing $X_{i+1}\sim Q_{i}$ and applying ([2.1](#S2.E1)) for $i\geq n$ with all history-dependent state and cumulative smoothing weight retained. We abbreviate it to $\mathsf{P}_{n}^{*}$, with expectation $\mathsf{E}_{n}^{*}$ and conditional law $\mathcal{L}_{n}^{*}$.

We study inferential targets in a separable real Hilbert space, $\mathcal{H}$, defined by a Borel feature map $\Phi:E\to\mathcal{H}$ (covering scalar means, probability vectors in $\mathbb{R}^{d}$ or $\ell^{2}(\mathbb{N}_{0})$, and kernel mean embeddings (Sriperumbudur et al., [2010](#bib.bib46), Theorem 1)), writing

<a id="S2.E2"></a>

$$
\mu_{\Phi}(Q)=Q\Phi,\qquad C_{\Phi}(Q)=Q(\Phi\otimes\Phi)-(Q\Phi)\otimes(Q\Phi).
\tag{2.2}
$$

Along $(X_{i})_{i>n}\sim\mathsf{P}_{n,x_{1:n}}^{*}$ whenever $Q_{n}\|\Phi\|^{2}<\infty$, the martingale $(Q_{i}\Phi)_{i\geq n}$ converges almost surely and in $L^{2}(\mathsf{P}_{n,x_{1:n}}^{*})$ to a terminal limit, $\Theta_{\infty}$, with $\mathsf{E}_{n}^{*}\Theta_{\infty}=Q_{n}\Phi$; our fixed-history coupling and covariance results require only $Q_{n}\|\Phi\|^{2}<\infty$, whereas the asymptotic calibration theorems assume a uniform bound $\sup_{x}\|\Phi(x)\|\leq B<\infty$. Equipping $E$ with any compatible Polish metric, Lemma A.1 of the Supplement shows that $(Q_{N})_{N\geq n}$ and $(\mathbb{P}_{N})_{N\geq 1}$ converge weakly $\mathsf{P}_{n,x_{1:n}}^{*}$-almost surely (and in total variation when $E$ is countable and discrete) to a Borel measurable random probability measure $Q_{\infty}=\mathcal{T}$ defining a measurable martingale posterior kernel

<a id="S2.E3"></a>

$$
\Pi_{n}(x_{1:n},\cdot)=\mathcal{L}_{\mathsf{P}_{n,x_{1:n}}^{*}}(Q_{\infty}),\qquad\mathsf{E}_{n}^{*}Q_{\infty}=Q_{n},
\tag{2.3}
$$

and that $\Theta_{\infty}=Q_{\infty}\Phi$ $\mathsf{P}_{n,x_{1:n}}^{*}$-almost surely for each fixed Borel map $\Phi$ with $Q_{n}\|\Phi\|^{2}<\infty$.

<a id="S2.SS2"></a>

### 2.2 Independent sampling, credible sets, and the Pólya–Dirichlet baseline

We evaluate coverage under independent sampling from $P$ on $E$, with product laws $P^{\otimes n}$ and $P^{\infty}$, under which $n^{1/2}(\mathbb{P}_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ for bounded Borel $\Phi$. External sampling and the working law can differ sharply (Dreassi et al., [2027](#bib.bib20), Examples 1 and 4): pure empirical updating ($a=0$) from one draw repeats that value forever under $\mathsf{R}$, whereas restarting from $n$ observations generates a Pólya urn on the observed values. Defining $\mathsf{P}_{n,x_{1:n}}^{*}$ via ([2.1](#S2.E1)) on every $x_{1:n}\in E^{n}$ constructs credible sets without a de Finetti representation for $\mathsf{R}$ or domination of $P^{\otimes n}$ by $\mathsf{R}_{n}$. Write $\Phi_{\mathrm{N}}$, $\phi=\Phi_{\mathrm{N}}^{\prime}$, and $z_{u}=\Phi_{\mathrm{N}}^{-1}(u)$ for the standard normal distribution function, density, and $u$-quantile, and normalize total variation distance by

<a id="S2.E4"></a>

$$
\operatorname{TV}(P,Q)=\sup_{A}|P(A)-Q(A)|=\tfrac{1}{2}\|P-Q\|_{1}.
\tag{2.4}
$$

For nominal level $1-\alpha\in(0,1)$, set $R_{n,\alpha}=\inf\{u\geq 0:\mathsf{P}_{n}^{*}(\|\Theta_{\infty}-Q_{n}\Phi\|\leq u)\geq 1-\alpha\}$ and, for $\ell\in\mathcal{H}$ and $u\in(0,1)$, $\xi^{*}_{n,u}(\ell)=\inf\{x\in\mathbb{R}:\mathsf{P}_{n}^{*}(\langle\ell,\Theta_{\infty}\rangle\leq x)\geq u\}$. The closed Hilbert-norm credible ball for $P\Phi$ and equal-tailed credible interval for $\langle\ell,P\Phi\rangle$ are

<a id="S2.E5"></a>

$$
B_{n,\alpha}=\bigl{\{}\theta\in\mathcal{H}:\|\theta-Q_{n}\Phi\|\leq R_{n,\alpha}\bigr{\}},
\tag{2.5}
$$

and

<a id="S2.E6"></a>

$$
I_{n,\alpha}(\ell)=\bigl{[}\xi^{*}_{n,\alpha/2}(\ell),\,\xi^{*}_{n,1-\alpha/2}(\ell)\bigr{]}.
\tag{2.6}
$$

For a scalar Borel function $f:E\to\mathbb{R}$ with $Q_{n}f^{2}<\infty$, we write $\xi^{*}_{n,u}(f)$ for the conditional $u$-quantile of $Q_{\infty}f$, and $I_{n,\alpha}(f)$ and $\Omega_{n}(f)$ for the interval ([2.6](#S2.E6)) (with $\mathcal{H}=\mathbb{R}$, $\Phi=f$, and $\ell=1$) and its weighted future variance deficit. On a finite space $E=\{1,\ldots,d\}$ with coordinate map $\Phi(x)=e_{x}\in\mathbb{R}^{d}$, where $Q_{n}\Phi=q_{n}$ and $\Theta_{\infty}=q_{\infty}$, $I_{n,\alpha}(f)$ coincides with ([2.6](#S2.E6)) for the contrast vector $f\in\mathbb{R}^{d}$. Throughout this paper, we consider coverage only for bounded feature means $P\Phi$ and their linear projections $\langle\ell,P\Phi\rangle$. Total-variation density bands and unbounded moments are outside our scope.

When $K_{i}(x,\cdot)=\delta_{x}$ at every step, ([2.1](#S2.E1)) reduces to the Pólya urn (Blackwell and MacQueen, [1973](#bib.bib14)). Restarting at the supplied history gives the usual posterior formula for conditionally independent sampling (Ferguson, [1973](#bib.bib21), Proposition 4 and Theorem 1),

<a id="S2.E7"></a>

$$
Q_{n}=\frac{aQ_{0}+n\mathbb{P}_{n}}{a+n},\qquad\Pi_{n}=\operatorname{DP}(aQ_{0}+n\mathbb{P}_{n}),
\tag{2.7}
$$

where $a\downarrow 0$ recovers the Bayesian bootstrap (Rubin, [1981](#bib.bib44)) by the coupling of Lo ([1987](#bib.bib40), (6.12)), and $n^{1/2}\|(Q_{n}-\mathbb{P}_{n})\Phi\|\leq 2aBn^{1/2}/(a+n)\to 0$ pathwise. For distribution functions, Lo ([1983](#bib.bib39), Theorem 2.1) states a Brownian bridge limit for a continuous sampling law on $[0,1]$ dominated by $Q_{0}$, Lo ([1987](#bib.bib40), Theorem 2.1) gives a Gaussian approximation on $\mathbb{R}$ including $a=0$, and Ray and van der Vaart ([2021](#bib.bib42), Theorem 1) treat conditional Laplace transforms of projections. Matching weak limits need not yield nominal coverage for closed balls at a discontinuous quantile: when $P$ is a point mass, the Bayesian-bootstrap radius is $R_{n,\alpha}=0$ and $B_{n,\alpha}$ covers $P\Phi$ with probability one. Assuming $C_{\Phi}(P)\neq 0$ for $B_{n,\alpha}$ ensures that the limiting norm distribution function is continuous and strictly increasing on $[0,\infty)$, while assuming $\langle\ell,C_{\Phi}(P)\ell\rangle>0$ for $I_{n,\alpha}(\ell)$ ensures the same on $\mathbb{R}$ (Lemma A.3 of the Supplement).

<a id="S3"></a>

## 3 Dirichlet comparison and local coverage characterization

<a id="S3.SS1"></a>

### 3.1 Same-start Dirichlet coupling and exact covariance loss

Let $f:E\to\mathbb{R}$ be a bounded Borel function. Along a simulated continuation from $X_{1},\ldots,X_{n}$, drawing $X_{i+1}$ from $Q_{i}$ at step $i\geq n$ updates $Q_{i}f$ by $\gamma_{i+1}\{(K_{i}f)(X_{i+1})-Q_{i}f\}$, where $\gamma_{i+1}=(a+i+1)^{-1}$. Replacing the identity kernel $K_{i}=I$ by a $Q_{i}$-invariant Markov kernel $K_{i}$ reduces the conditional step variance from $\gamma_{i+1}^{2}\operatorname{Var}_{Q_{i}}(f)$ to $\gamma_{i+1}^{2}\operatorname{Var}_{Q_{i}}(K_{i}f)$; since $Q_{i}=Q_{i}K_{i}$, the law of total variance gives

$$
\operatorname{Var}_{Q_{i}}(f)-\operatorname{Var}_{Q_{i}}(K_{i}f)=\int Q_{i}(dx)\operatorname{Var}_{Y\sim K_{i}(x,\cdot)}\{f(Y)\}\geq 0.
$$

More generally, for a Borel feature map $\Phi:E\to\mathcal{H}$ into a separable real Hilbert space $\mathcal{H}$ with $Q_{n}\|\Phi\|^{2}<\infty$ at the fixed starting history $x_{1:n}\in E^{n}$, invariance gives $\mathsf{E}_{n}^{*}Q_{i}\|\Phi\|^{2}=Q_{n}\|\Phi\|^{2}<\infty$ for every $i\geq n$, so $m_{i}=Q_{i}\Phi$ converges almost surely and in $L^{2}(\mathsf{P}_{n}^{*})$ to $\Theta_{\infty}$. At step $i\geq n$, smoothing removes the positive within-kernel covariance operator

<a id="S3.E1"></a>

$$
\mathcal{D}_{i}=C_{\Phi}(Q_{i})-\operatorname{Cov}_{Q_{i}}(K_{i}\Phi)=\int Q_{i}(dx)\operatorname{Cov}_{Y\sim K_{i}(x,\cdot)}\{\Phi(Y)\}\succeq 0,\qquad\mathfrak{d}_{i}=\operatorname{tr}\mathcal{D}_{i},
\tag{3.1}
$$

and summing expected trace losses across future steps defines the *weighted future covariance deficit*

<a id="S3.E2"></a>

$$
\Omega_{n}=n\sum_{i=n}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathfrak{d}_{i}}{(a+i+1)(a+i+2)}.
\tag{3.2}
$$

Write $Z_{n}=n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)$. The next theorem couples $(X_{i})_{i>n}$ with a single draw $\widetilde{Q}_{\infty,n}\sim\operatorname{DP}\{(a+n)Q_{n}\}$ on an extended probability space (still denoted by $\mathsf{E}_{n}^{*}$ when averaging over both variables) whose feature mean generates the entire smoothed martingale by conditioning.

<a id="S3.Thmtheorem1"></a>

**Theorem 3.1.** — [CL-016](v1.0.0/reader/#lean-CL-016)

*Fix any finite history $x_{1:n}\in E^{n}$ in the invariant harmonic rule ([2.1](#S2.E1)), and let $\Phi:E\to\mathcal{H}$ be a Borel map with $Q_{n}\|\Phi\|^{2}<\infty$. One probability space carries $(X_{i})_{i>n}\sim\mathsf{P}_{n}^{*}$ and $\widetilde{Q}_{\infty,n}\sim\operatorname{DP}\{(a+n)Q_{n}\}$ such that $\mathsf{E}_{n}^{*}(\widetilde{Q}_{\infty,n}\Phi\mid\mathcal{F}_{N})=Q_{N}\Phi$ for every $N\geq n$ and $\Theta_{\infty}=\mathsf{E}_{n}^{*}(\widetilde{Q}_{\infty,n}\Phi\mid\mathcal{F}_{\infty})$ almost surely, where $\mathcal{F}_{\infty}=\sigma(\bigcup_{N\geq n}\mathcal{F}_{N})$. Moreover, $\widetilde{Z}_{n}=n^{1/2}(\widetilde{Q}_{\infty,n}\Phi-Q_{n}\Phi)$ satisfies $\mathsf{E}_{n}^{*}\|Z_{n}-\widetilde{Z}_{n}\|^{2}=\Omega_{n}$.*

To relate the coupling cost to the terminal covariance, set $C_{i}=C_{\Phi}(Q_{i})$ and $\sigma_{n}=[\{n/(a+n+1)\}\operatorname{tr}C_{\Phi}(Q_{n})]^{1/2}=\{\mathsf{E}_{n}^{*}\|\widetilde{Z}_{n}\|^{2}\}^{1/2}$ by the Dirichlet moment formulas (Ferguson, [1973](#bib.bib21), Theorems 3–4). Under continuation, $m_{i+1}-m_{i}$ has conditional covariance $\gamma_{i+1}^{2}(C_{i}-\mathcal{D}_{i})$ while $Q_{i}(\Phi\otimes\Phi)$ is a trace-class martingale, so expanding $C_{i+1}=Q_{i+1}(\Phi\otimes\Phi)-m_{i+1}\otimes m_{i+1}$ gives

<a id="S3.E3"></a>

$$
\mathsf{E}_{i}^{*}C_{i+1}=(1-\gamma_{i+1}^{2})C_{i}+\gamma_{i+1}^{2}\mathcal{D}_{i}.
\tag{3.3}
$$

Setting $L_{i}=(m_{i}-m_{n})\otimes(m_{i}-m_{n})+C_{i}/(a+i+1)$, ([3.3](#S3.E3)) gives $\mathsf{E}_{i}^{*}L_{i+1}-L_{i}=-\mathcal{D}_{i}/\{(a+i+1)(a+i+2)\}$, and summing across $i\geq n$ (Supplement, Section A.2) yields the exact trace-class terminal covariance

<a id="S3.E4"></a>

$$
\operatorname{Cov}_{n}^{*}(\Theta_{\infty})=\frac{C_{\Phi}(Q_{n})}{a+n+1}-\sum_{i=n}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathcal{D}_{i}}{(a+i+1)(a+i+2)}.
\tag{3.4}
$$

Beyond ([3.4](#S3.E4)), conditional Jensen contracts centered means in convex order: $\mathsf{E}_{n}^{*}\psi(Z_{n})\leq\mathsf{E}_{n}^{*}\psi(\widetilde{Z}_{n})$ for convex Lipschitz $\psi:\mathcal{H}\to\mathbb{R}$. For $\mathcal{W}_{n}=\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})\}$, orthogonality gives $\mathcal{W}_{n}^{2}\leq\Omega_{n}=\sigma_{n}^{2}-\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}$, hence $\mathcal{W}_{n}\leq\sigma_{n}$; squaring the reverse $L^{2}$ triangle inequality yields

<a id="S3.E5"></a>

$$
\mathcal{W}_{n}^{2}\leq\Omega_{n}\leq 2\sigma_{n}\mathcal{W}_{n}-\mathcal{W}_{n}^{2}.
\tag{3.5}
$$

At $\sigma_{n}=0$ all terms vanish; for $\sigma_{n}>0$, every $(\mathcal{W}_{n}/\sigma_{n},\Omega_{n}/\sigma_{n}^{2})$ obeying ([3.5](#S3.E5)) is attained across rules and features, with lower-edge equality characterized in Supplement, Section A.2. When $\sup_{x}\|\Phi(x)\|\leq B<\infty$, $\sigma_{n}\leq B$ equates $\mathcal{W}_{n}\to 0$ with $\Omega_{n}\to 0$ without covariance consistency; under trace-norm covariance consistency this transfers the Dirichlet Gaussian limit ([Lemma 3.2](#S3.Thmtheorem2)). Restarting the coupling at $N$ yields $\operatorname{DP}\{(a+N)Q_{N}\}$ completion, exact for unsmoothed post-$N$ tails ([Section 6.3](#S6.SS3)).

In Letac and Piccioni ([2018](#bib.bib38), Theorem 1.2), Dirichlet means contract in convex order as concentration grows at a fixed base law with finite first moment; here concentration and $Q_{n}$ stay fixed while the continuation rule varies. For one set $A$ and refresh kernels $K_{i}=(1-u_{i})I+u_{i}Q_{i}$ with deterministic $u_{i}\in[0,1]$, the masses $Q_{i}(A)$ follow a time-dependent Pólya urn, and Pemantle ([1990](#bib.bib41), Proposition 1) already gives this convex order against the Beta law. With one regular conditional kernel $K$, continuation stays exchangeable, so stick-breaking (Berti et al., [2023b](#bib.bib12), Theorems 9 and 13) already yields the feature-path coupling and $\Omega_{n}=n\mathfrak{d}_{n}/(a+n+1)$ (Supplement, Section A.2), leaving conditional-mean variation as in Berti, Pratelli and Rigo ([2021](#bib.bib8), Theorem 1 and Example 2). Varying $K_{i}$ can break exchangeability (reversing Kallenberg, [1988](#bib.bib37), pp. 514–515): one refresh $K_{n}(x,\cdot)=Q_{n}$ before identity steps makes draws $n+1,n+2$ independent yet $n+2,n+3$ dependent for nondegenerate $Q_{n}$, so we couple step by step.

At step $N\geq n$ ($s=a+N$, $q=Q_{N}$), draw independent $X\sim q$, $W\sim\operatorname{Beta}(s,1)$, $M\sim\operatorname{DP}(sq)$, then $R\mid X\sim\operatorname{DP}\{K_{N}(X,\cdot)\}$ and $Y\mid R\sim R$, and set $M^{-}=WM+(1-W)\delta_{Y}$, $M^{+}=WM+(1-W)R$. By gamma aggregation (Ferguson, [1973](#bib.bib21), Section 2 and Theorem 1) and Dirichlet mixing (Sethuraman, [1994](#bib.bib45), Lemmas 3.1–3.2), $M^{+}\mid X\sim\operatorname{DP}\{(s+1)Q_{N+1}\}$, while $qK_{N}=q$ gives $M^{-}\sim\operatorname{DP}(sq)$ with $E\{M^{-}(A)\mid X,M^{+}\}=M^{+}(A)$. Chaining via disintegration gives a reverse martingale $(M_{i}\Phi)_{i\geq n}$ from $\widetilde{Q}_{\infty,n}=M_{n}$ whose orthogonal steps have conditional covariance $\mathcal{D}_{i}/\{(a+i+1)(a+i+2)\}$ given $\mathcal{F}_{i}$, directly yielding ([3.2](#S3.E2)) (Supplement, Section A.2).

<a id="S3.SS2"></a>

### 3.2 Conditional Gaussian limits, empirical centering, and calibration

For bounded $\Phi$, vanishing loss $\Omega_{n}\to 0$ is characterized by the expected fraction of continuation steps in $[n,\lfloor\kappa n\rfloor]$ with $\mathfrak{d}_{i}>t$, and under trace-norm covariance consistency it characterizes the conditional Gaussian limit (Supplement, Section A.4).

<a id="S3.Thmtheorem2"></a>

**Lemma 3.2.** — [CL-021](v1.0.0/reader/#lean-CL-021)

*Let $\Phi:E\to\mathcal{H}$ be a Borel map with $\sup_{x}\|\Phi(x)\|\leq B<\infty$, and let $\mathsf{S}$ be a probability law on the observed sequence $(X_{1},X_{2},\ldots)$. Then $\Omega_{n}\to 0$ in $\mathsf{S}$-probability if and only if, for every $\kappa>1$ and $t>0$,*

<a id="S3.E6"></a>

$$
\frac{1}{n}\mathsf{E}_{n}^{*}\sum_{i=n}^{\lfloor\kappa n\rfloor}1\{\mathfrak{d}_{i}>t\}\longrightarrow 0
\tag{3.6}
$$

*in $\mathsf{S}$-probability. If, in addition, $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ in $\mathsf{S}$-probability for a distribution $P$ on $E$, where $\|\cdot\|_{1}$ denotes trace norm, then $\Omega_{n}\to 0$ in $\mathsf{S}$-probability holds if and only if $\mathcal{L}_{n}^{*}(Z_{n})$ converges to $N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ in $\mathsf{S}$-probability in bounded-Lipschitz distance, and equivalently in $\mathsf{W}_{2,\mathcal{H}}$.*

Trace-norm consistency follows from $\operatorname{TV}(Q_{n},P)\to 0$, because $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\leq 6B^{2}\operatorname{TV}(Q_{n},P)$, or from weak convergence under any Polish realization of $E$ when $\Phi$ is bounded and $P$-almost everywhere continuous (Supplement, Section A.4). Because $\mathfrak{d}_{i}$ measures only variance lost inside $K_{i}$, centering $Q_{n}\Phi$ around $\mathbb{P}_{n}\Phi$ requires control of the past kernel residuals $R_{i}(x)=K_{i}\Phi(x)-\Phi(x)$.

<a id="S3.Thmtheorem3"></a>

**Theorem 3.3.** — [CL-023](v1.0.0/reader/#lean-CL-023)

*Let $\Phi:E\to\mathcal{H}$ be a Borel map with $\sup_{x}\|\Phi(x)\|\leq B<\infty$, let $X_{1},X_{2},\ldots$ be independent draws from $P$, and put $R_{i}(x)=K_{i}\Phi(x)-\Phi(x)$.*

- (a) *If*

  <a id="S3.E7"></a>

  $$
  \frac{1}{n}\sum_{i=0}^{n-1}P\|R_{i}-PR_{i}\|^{2}\longrightarrow 0,\qquad\frac{1}{n^{1/2}}\Bigl{\|}\sum_{i=0}^{n-1}PR_{i}\Bigr{\|}\longrightarrow 0
  \tag{3.7}
  $$

  *in* $P^{\infty}$*-probability, then* $n^{1/2}(Q_{n}\Phi-\mathbb{P}_{n}\Phi)\to 0$ *in* $P^{\infty}$*-probability and* $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$.

- (b) *Whenever* $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$, $\Omega_{n}\to 0$*, and* $n^{1/2}(Q_{n}\Phi-\mathbb{P}_{n}\Phi)\to 0$ *in* $P^{\infty}$*-probability, the credible sets (*[2.5](#S2.E5))–([2.6](#S2.E6)*) satisfy* $P^{\infty}(P\Phi\in B_{n,\alpha})\to 1-\alpha$ *when* $C_{\Phi}(P)\neq 0$*, and* $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 1-\alpha$ *when* $\langle\ell,C_{\Phi}(P)\ell\rangle>0$*, for every* $\alpha\in(0,1)$.

Multiplying ([2.1](#S2.E1)) by $a+i+1$ and summing over $0\leq i<n$ yields the exact telescoping identity

<a id="S3.E8"></a>

$$
(a+n)(Q_{n}\Phi-\mathbb{P}_{n}\Phi)=a(Q_{0}\Phi-\mathbb{P}_{n}\Phi)+\sum_{i=0}^{n-1}R_{i}(X_{i+1}),
\tag{3.8}
$$

which underlies the scalar martingale increments in Berti, Pratelli and Rigo ([2004](#bib.bib5), Theorem 3.3). Under $P^{\infty}$, $R_{i}(X_{i+1})-PR_{i}$ is a bounded Hilbert martingale difference, so ([3.7](#S3.E7)) immediately gives part (a) while permitting drift cancellation and displacements outside the support of $P$. Because $Q_{i}R_{i}=0$ gives $PR_{i}=(P-Q_{i})R_{i}$, an auxiliary predictable Hellinger–displacement test and its layer-cake representation appear in Supplement, Section A.5. Part (b) follows from [Lemma 3.2](#S3.Thmtheorem2) and quantile convergence for nondegenerate Gaussian norms and projections (Supplement, Section A.5). Fortini and Petrone ([2023](#bib.bib28), Theorem 3.1 and Section 4) and Fortini and Petrone ([2025](#bib.bib29), arXiv:2402.10126v2, Section 2.4) ask when working-law conditional Gaussian limits yield frequentist coverage (the latter as an open problem), Fong and Yiu ([2026a](#bib.bib23), Theorems 2–3 and Section 4.4) establish coverage in regular parametric models from a strongly consistent start with matching sampling variance, and Fortini et al. ([2026b](#bib.bib31), slides 13–17) adjust distribution-function credibility levels using empirical centering error. Part (b) supplies sufficient conditions for unadjusted coverage; we next ask what such coverage implies in return.

<a id="S3.SS3"></a>

### 3.3 Local coverage converse at efficient width

Fix a single invariant harmonic strategy ([2.1](#S2.E1)), a probability distribution $P$ on $E$, and a bounded Borel function $f:E\to\mathbb{R}$ with $\sigma^{2}=\operatorname{Var}_{P}(f)>0$. Set $g=(f-Pf)/\sigma$ and, for each $h\in\mathbb{R}$ and all $n>h^{2}\|g\|_{\infty}^{2}$, define the tilted distribution

<a id="S3.E9"></a>

$$
dP_{n,h}=\bigl{(}1+hn^{-1/2}g\bigr{)}\,dP,\qquad P_{n,h}f=Pf+h\sigma n^{-1/2},
\tag{3.9}
$$

keeping the observer’s update and continuation policy fixed across all $h$. Measure the spread of the equal-tailed continuation intervals across levels in efficient standard-error units $\sigma/n^{1/2}$ by the *reported squared half-width*

<a id="S3.E10"></a>

$$
W_{n}=\frac{n}{4\sigma^{2}}\int_{0}^{1}\bigl{\{}\xi^{*}_{n,(1+u)/2}(f)-\xi^{*}_{n,(1-u)/2}(f)\bigr{\}}^{2}\,du.
\tag{3.10}
$$

For a Gaussian posterior of variance $\sigma^{2}/n$, $W_{n}=\int_{0}^{1}z_{(1+u)/2}^{2}\,du=1$. Pairing the $(1\pm u)/2$ quantiles across $u\in(0,1)$ splits the scaled continuation variance into $W_{n}$ plus the level-averaged squared offset of the interval midpoint from the posterior mean $Q_{n}f$ (in $\sigma/n^{1/2}$ units), bounding $W_{n}$ by that variance without capping any single level separately. The proof of our main converse rests on the following Gaussian-shift uniqueness lemma.

<a id="S3.Thmtheorem4"></a>

**Lemma 3.4.** — [CL-029](v1.0.0/reader/#lean-CL-029)

*Let $(T,U)$ be defined under a family of probability laws $(R_{h})_{h\in\mathbb{R}}$ such that $T\sim N(0,1)$ under $R_{0}$ and $dR_{h}/dR_{0}=\exp(hT-h^{2}/2)$ for every $h\in\mathbb{R}$, so $T\sim N(h,1)$ under $R_{h}$ with the conditional law of any auxiliary randomization $U$ given $T$ fixed across $h$. For each $u\in(0,1)$, report a closed interval $[C_{u}-r_{u},C_{u}+r_{u}]$ with finite, jointly measurable midpoint $C_{u}$ and radius $r_{u}\geq 0$ determined by $(T,U)$ independently of $h$. If, for every $h\in\mathbb{R}$,*

$$
R_{h}\bigl{(}|C_{u}-h|\leq r_{u}\bigr{)}\geq u\quad\text{for Lebesgue-almost every }u\in(0,1),\qquad E_{R_{h}}\!\int_{0}^{1}r_{u}^{2}\,du\leq 1,
$$

*then for every $h\in\mathbb{R}$, $R_{h}$-almost surely, $C_{u}=T$ and $r_{u}=z_{(1+u)/2}$ for Lebesgue-almost every $u\in(0,1)$.*

**Proof.**

Mix the shifts with $H\sim N(0,\sigma_{0}^{2})$ ($\sigma_{0}>0$). Set $b=\sigma_{0}^{2}/(1+\sigma_{0}^{2})$ and write $M_{b}$ for the marginal law of $(T,U)$. Completing the square gives $H\mid(T,U)\sim N(bT,b)$ and

$$
\frac{dM_{b}}{dR_{0}}=(1-b)^{1/2}\exp(bT^{2}/2)\geq(1-b)^{1/2}.
$$

Let $A_{b}(u)=\Pr(|C_{u}-H|\leq r_{u}\mid T,U)$ be the conditional $N(bT,b)$ mass of $[C_{u}-r_{u},C_{u}+r_{u}]$, and abbreviate $q_{u}=z_{(1+u)/2}>0$, so $2\Phi_{\mathrm{N}}(q_{u})-1=u$ and $\int_{0}^{1}q_{u}^{2}\,du=1$. Centering at $bT$ maximizes the $N(bT,b)$ mass of an interval of half-width $r_{u}$, and the map $s\mapsto 2\Phi_{\mathrm{N}}\{(s/b)^{1/2}\}-1$ is strictly concave on $[0,\infty)$ with derivative $\phi(q_{u})/(bq_{u})$ at $s=bq_{u}^{2}$. Its tangent line at $bq_{u}^{2}$ therefore yields

$$
A_{b}(u)\leq 2\Phi_{\mathrm{N}}(r_{u}/b^{1/2})-1\leq u+\frac{\phi(q_{u})}{bq_{u}}\bigl{(}r_{u}^{2}-bq_{u}^{2}\bigr{)},
$$

with equality throughout if and only if $C_{u}=bT$ and $r_{u}=b^{1/2}q_{u}$. Hence the slack

$$
L_{b}(u):=r_{u}^{2}-bq_{u}^{2}-\frac{bq_{u}}{\phi(q_{u})}\bigl{\{}A_{b}(u)-u\bigr{\}}\geq 0
$$

is nonnegative for all $u\in(0,1)$. For Lebesgue-almost every $u$, integrating $R_{h}(|C_{u}-h|\leq r_{u})\geq u$ against $H\sim N(0,\sigma_{0}^{2})$ by Fubini gives $E_{M_{b}}A_{b}(u)\geq u$, so $E_{M_{b}}L_{b}(u)\leq E_{M_{b}}r_{u}^{2}-bq_{u}^{2}$. Taking expectation at fixed $u$ first and then integrating the nonnegative slack $L_{b}(u)$ over $u\in(0,1)$ by Tonelli avoids integrating the unbounded factor $q_{u}/\phi(q_{u})$ near $u=1$ separately and gives

$$
(1-b)^{1/2}E_{R_{0}}\!\int_{0}^{1}L_{b}(u)\,du\leq E_{M_{b}}\!\int_{0}^{1}L_{b}(u)\,du=\int_{0}^{1}E_{M_{b}}L_{b}(u)\,du\leq E_{M_{b}}\!\int_{0}^{1}r_{u}^{2}\,du-b\leq 1-b,
$$

using $\int_{0}^{1}q_{u}^{2}\,du=1$ and $E_{M_{b}}\int_{0}^{1}r_{u}^{2}\,du\leq 1$. Dividing by $(1-b)^{1/2}$ gives $E_{R_{0}}\int_{0}^{1}L_{b}(u)\,du\leq(1-b)^{1/2}\to 0$ as $b\uparrow 1$. For every fixed $(T,U,u)$, $A_{b}(u)\to A_{1}(u)=\Pr(|C_{u}-H_{1}|\leq r_{u}\mid T,U)$ with $H_{1}\sim N(T,1)$, so $L_{b}(u)\to L_{1}(u)\geq 0$ pointwise. Fatou’s lemma yields $E_{R_{0}}\int_{0}^{1}L_{1}(u)\,du=0$, so $L_{1}(u)=0$ $R_{0}\otimes du$-almost everywhere. The equality condition at $b=1$ forces $C_{u}=T$ and $r_{u}=q_{u}=z_{(1+u)/2}$ for Lebesgue-almost every $u$, $R_{0}$-almost surely, and mutual equivalence of $R_{h}$ and $R_{0}$ extends this to every $h\in\mathbb{R}$. ∎

We now separate calibration at efficient reported width from the stronger predictive-variance ceiling that identifies $\Omega_{n}(f)$. Let $B_{n}$ denote the Bayesian bootstrap (Rubin, [1981](#bib.bib44)) on $X_{1},\ldots,X_{n}$, assigning $\operatorname{Dirichlet}(1,\ldots,1)$ weights to the observed sample.

<a id="S3.Thmtheorem5"></a>

**Theorem 3.5.** — [CL-030](v1.0.0/reader/#lean-CL-030)

*In the invariant harmonic rule ([2.1](#S2.E1)), let $f:E\to\mathbb{R}$ be a bounded Borel function with $\sigma^{2}=\operatorname{Var}_{P}(f)>0$, and let $W_{n}$ be the reported squared half-width ([3.10](#S3.E10)).*

- (a) *The following are equivalent:*

  - (i) *for every fixed* $h\in\mathbb{R}$ *and every* $\alpha$ *in* $(0,1)$ *(or in a dense subset of* $(0,1)$),

    <a id="S3.E11"></a>

    $$
    \liminf_{n\to\infty}P_{n,h}^{\otimes n}\bigl{\{}P_{n,h}f\in I_{n,\alpha}(f)\bigr{\}}\geq 1-\alpha,
    \tag{3.11}
    $$

    *and* $(W_{n}-1)_{+}\to 0$ *in* $P^{\infty}$*-probability;*

  - (ii) $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-\mathbb{P}_{n}f)\},N(0,\sigma^{2})]\to 0$ *in* $P^{\infty}$*-probability;*

  - (iii) $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-\mathbb{P}_{n}f)\},\mathcal{L}_{n}^{*}\{n^{1/2}(B_{n}f-\mathbb{P}_{n}f)\}]\to 0$ *in* $P^{\infty}$*-probability.*

- (b) *If, in addition, the one-sided predictive-variance ceiling*

  <a id="S3.E12"></a>

  $$
  \bigl{[}\operatorname{Var}_{Q_{n}}(f)-\sigma^{2}\bigr{]}_{+}\longrightarrow 0\quad\text{in }P^{\infty}\text{-probability}
  \tag{3.12}
  $$

  *holds, then* $(W_{n}-1)_{+}\to 0$ *in* $P^{\infty}$*-probability automatically, and for any* $\alpha_{0}\in(0,1)$ *and* $D\subseteq(0,1)$ *with* $(0,\alpha_{0})\subseteq\overline{D}$*, requiring (*[3.11](#S3.E11)*) for every fixed* $h\in\mathbb{R}$ *and* $\alpha\in D$ *is equivalent to each of* (ii)–(iii) *and to*

  - (iv) $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\to 0$, $\Omega_{n}(f)\to 0$*, and* $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ *in* $P^{\infty}$*-probability.*

*Moreover, under* (a)(i)–(iii)*, or any of the equivalent conditions in* (b)*, $\sup_{|h|\leq M}|P_{n,h}^{\otimes n}\{P_{n,h}f\in I_{n,\alpha}(f)\}-(1-\alpha)|\to 0$ for every fixed $\alpha\in(0,1)$ and $M<\infty$.*

Supplement, Section A.8 proves part (a) from [Lemma 3.4](#S3.Thmtheorem4): a universal fourth-moment bound on $\mu_{n}=\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}$ and coverage at $h=0$ give tightness of $(\mu_{n},Y_{n})$ ($Y_{n}=n^{1/2}Q_{n}g$), while $T_{n}=n^{1/2}\mathbb{P}_{n}g\Rightarrow N(0,1)$. Along any subsequential limit $(T,Y,\mu)$ under $R_{0}$, Le Cam contiguity (van der Vaart, [1998](#bib.bib48), Theorem 6.6) gives $dR_{h}=e^{hT-h^{2}/2}\,dR_{0}$, Fubini gives almost-sure quantile continuity levels, and $\mathsf{W}_{2}$-continuity gives $\int_{0}^{1}r_{\mu}(u)^{2}\,du\leq 1$ $R_{0}$-almost surely; [Lemma 3.4](#S3.Thmtheorem4) and centering of $\mu$ then force $Y=T$ and $\mu=N(0,1)$, yielding (ii) and (iii). In (b), pairing centered quantiles combines with ([3.4](#S3.E4)) to give

<a id="S3.E13"></a>

$$
W_{n}\leq\int x^{2}\,\mu_{n}(dx)=\frac{n}{a+n+1}\frac{\operatorname{Var}_{Q_{n}}(f)}{\sigma^{2}}-\frac{\Omega_{n}(f)}{\sigma^{2}}.
\tag{3.13}
$$

Thus ([3.12](#S3.E12)) gives $(W_{n}-1)_{+}\to 0$, and (ii) forces $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ and $\Omega_{n}(f)\to 0$. Under ([3.12](#S3.E12)), appending independent signs gives each limit $\mu$ a completion $X+(1-A)^{1/2}Z\sim N(0,1)$ ($X\sim\mu$, $A\in[0,1]$, $Z\sim N(0,1)$ independent of $(X,A)$), bounding $\int_{1-\alpha_{0}}^{1}r_{\mu}(u)^{2}\,du\leq\int_{1-\alpha_{0}}^{1}z_{(1+u)/2}^{2}\,du$ strictly unless $\mu=N(0,1)$. Filling $u\leq 1-\alpha_{0}$ with $[T-z_{(1+u)/2},T+z_{(1+u)/2}]$ applies [Lemma 3.4](#S3.Thmtheorem4): when (iv) fails under ([3.12](#S3.E12)), every $(1-\alpha_{0},1)$ contains a fixed level with $\liminf$ coverage below nominal at some fixed tilt $h$. By contrast, part (a) assumes all/dense levels and efficient width alone leaves $\Omega_{n}(f)$ unidentified when inflated $\operatorname{Var}_{Q_{n}}(f)>\sigma^{2}$ offsets $\Omega_{n}(f)>0$.

The ceiling ([3.12](#S3.E12)) holds automatically whenever $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ in $P^{\infty}$-probability, for instance under weak consistency of $Q_{n}$ for continuous $f$, or for an indicator $f=1_{A}$ once ([3.11](#S3.E11)) gives tightness of $n^{1/2}Q_{n}g$ and hence mean consistency $Q_{n}f\to Pf$ (indicator status alone cannot cap $\operatorname{Var}_{Q_{n}}(f)$ without mean consistency). For single-level normal intervals, Joshi ([1969](#bib.bib36), Section 8) uses the diffuse-prior argument of Blyth ([1951](#bib.bib15), Section 5) with a length penalty (see also Brown and Fox, [1974](#bib.bib17), pp. 807–808, 811), and normal-mean squared-error admissibility appears in Brown ([1966](#bib.bib16), Theorem 2.1.1); integrating squared half-width across levels in [Lemma 3.4](#S3.Thmtheorem4) fixes both midpoint and radius in one step without assuming Gaussianity, symmetry, or a per-level length cap. In contrast to compact-tilt uniformity as a consequence of the theorem, no fixed bounded shift range $|h|\leq M$ suffices for the converse even with exact all-level coverage under both ceilings (Supplement, Section A.9).

<a id="S3.SS4"></a>

### 3.4 Why neither the width ceiling nor multiple levels can be dropped

Without a width or variance ceiling, discarding magnitude information can still achieve exact all-level local calibration with positive covariance loss and arbitrarily poor efficiency.

<a id="S3.Thmtheorem6"></a>

**Proposition 3.6.** — [CL-035](v1.0.0/reader/#lean-CL-035)

*Fix $t>1$ and $a>0$, set $E=\{-t,-1,1,t\}$ and $f(x)=x$, let $Q_{0}$ be uniform on $E$, and let $P$ draw a fair sign independent of magnitude with $P(|X|=t)=(t+1)^{-1}$ and $P(|X|=1)=t(t+1)^{-1}$, so $Pf=0$ and $\sigma^{2}=\operatorname{Var}_{P}(f)=t$. Run ([2.1](#S2.E1)) with the fixed kernel $K(x,\cdot)$ that keeps $\operatorname{sgn}(x)$ and draws $|Y|$ uniformly from $\{1,t\}$. Then $Q_{i}K=Q_{i}$ on every finite history, both $Q_{0}$ and $P$ have full support on $E$, and for every fixed $h\in\mathbb{R}$ and every $\alpha\in(0,1)$,*

$$
P_{n,h}^{\otimes n}\bigl{\{}P_{n,h}f\in I_{n,\alpha}(f)\bigr{\}}\longrightarrow 1-\alpha.
$$

*Nevertheless, putting $d=(t+1)/2$ and $v=(t-1)^{2}/4$, under $P^{\infty}$ we have $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\Rightarrow N(0,v)$, $\operatorname{Var}_{Q_{n}}(f)\to t+2v$, $\Omega_{n}(f)\to v>0$, and*

$$
W_{n}\longrightarrow\frac{d^{2}}{t}=1+\frac{v}{t}=\frac{(t+1)^{2}}{4t}>1
$$

*in $P^{\infty}$-probability, so the ratio of asymptotic posterior variance to $\sigma^{2}$ diverges as $t\to\infty$.*

At $t=3$, $\sigma^{2}=3$, both fitted and continuation variances tend to $d^{2}=4$, $\operatorname{Var}_{Q_{n}}(f)\to 5$, $\Omega_{n}(f)\to 1$, and $W_{n}\to 4/3>1$ ([Figure 1](#S4.F1)A,C); rescaling $f$ by $1/t$ keeps $|f|\leq 1$. Here $Q_{n}$ is inconsistent for $P$, so [Theorem 4.1](#S4.Thmtheorem1)(b) fails on the four-state vector. Supplement, Section A.9 proves [Proposition 3.6](#S3.Thmtheorem6), characterizes calibrated fixed-partition smoothers ($Pm=Pf$, $\operatorname{Cov}_{P}(m,f)=\sigma^{2}$ for $m=Kf$, including $m=f$ $P$-almost surely with $W_{n}\to 1$ and positive loss), and gives a zero-loss inefficient projection.

Conversely, under ([3.12](#S3.E12)), checking ([3.11](#S3.E11)) on levels bounded away from one does not rule out positive covariance loss even across all $h\in\mathbb{R}$.

<a id="S3.Thmtheorem7"></a>

**Proposition 3.7.** — [CL-036](v1.0.0/reader/#lean-CL-036)

*Fix any confidence level $1-\alpha_{0}\in(0,1)$ and set $z_{0}=z_{1-\alpha_{0}/2}$. On $E=[0,1]$ with $P=Q_{0}=\operatorname{Unif}[0,1]$, concentration $a>0$, and $g(x)=2\,1_{\{x>1/2\}}-1$, consider the strategy in ([2.1](#S2.E1)) that uses $K_{i}=I$ until the first repeated observation $X_{j}\in\{X_{1},\ldots,X_{j-1}\}$ (including step $j-1$), records $k=j-1$ and $Q_{k}g$, continues with $K_{i}=I$ until the first step $i\geq j$ satisfying $k^{1/2}|(Q_{i}-Q_{k})g|\geq z_{0}$, and switches to $K_{r}(x,\cdot)=Q_{r}$ for all $r\geq i$. Then $Q_{i}K_{i}=Q_{i}$ on every finite history, $n^{1/2}(Q_{n}g-\mathbb{P}_{n}g)\to 0$ and $\operatorname{Var}_{Q_{n}}(g)\to 1$ $P^{\infty}$-almost surely, and for every fixed $h\in\mathbb{R}$,*

<a id="S3.E14"></a>

$$
P_{n,h}^{\otimes n}\bigl{\{}P_{n,h}g\in I_{n,\alpha_{0}}(g)\bigr{\}}\longrightarrow 1-\alpha_{0}.
\tag{3.14}
$$

*Nevertheless, letting $(B_{t})_{t\geq 0}$ be standard Brownian motion and $\tau=\inf\{t\geq 0:|B_{t}|=z_{0}\}$, we have $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\},\mathcal{L}(B_{\tau\wedge 1})]\to 0$ and $\Omega_{n}(g)\to 1-E(\tau\wedge 1)>0$ in $P^{\infty}$-probability.*

Under $P$ and each $P_{n,h}$, sample draws are almost surely distinct, whereas continuation repeats an atom at step $n+1$ with probability $n/(a+n)\to 1$, converging on the clock $t_{i}=1-(a+n)/(a+i)$ to $B_{\tau\wedge 1}$ (Supplement, Section A.9). By reflection, atoms at $\pm z_{0}$ carry mass $\Pr(\tau\leq 1)/2>\alpha_{0}/2$, fixing the $\alpha_{0}/2$ and $1-\alpha_{0}/2$ quantiles at $\pm z_{0}$ despite $E(\tau\wedge 1)<1$. At $1-\alpha_{0}=0.95$, $\Pr(\tau>1)>0.9000$ (by a positive correction below $10^{-8}$) and $1-E(\tau\wedge 1)\approx 0.0259$: levels from $\Pr(\tau>1)$ upward share endpoints $\pm z_{0}$ and $95\%$ coverage, while levels below $95\%$ strictly overcover ([Figure 1](#S4.F1)A). By contrast, a backward-heat mixture after the first repeat (Supplement, Section A.9) converges in $\mathsf{W}_{2}$ to $\max\{-z_{0},\min(Z,z_{0})\}$ ($Z\sim N(0,1)$), giving exact coverage $1-\alpha$ at every fixed level up to $1-\alpha_{0}$ (and $1-\alpha_{0}$ above) across all fixed tilts with loss $E\{(Z^{2}-z_{0}^{2})_{+}\}>0$.

<a id="S4"></a>

## 4 When empirical centering suffices

<a id="S4.SS1"></a>

### 4.1 Interior finite-state contiguity and observable calibration

When a smoothing rule lacks a deterministic displacement bound forcing $\Omega_{n}\to 0$, can empirical centering of $Q_{n}\Phi$ around $\mathbb{P}_{n}\Phi$ on the observed sample already force $\Omega_{n}\to 0$, and can [Theorem 3.5](#S3.Thmtheorem5) be tested from realized updates? Infinite-horizon transfer (Berti et al., [2009](#bib.bib9), Theorems 1 and 2) requires absolute continuity on $E^{\mathbb{N}}$, which fails even for a two-color Pólya urn because the limiting frequency equals $p$ almost surely under $P^{\infty}$ and with probability zero under the beta mixture $\mathsf{R}$. Instead, for each $\kappa>1$ and $N=\lfloor\kappa n\rfloor$, define the hybrid law $\mathsf{H}_{n}$ on $E^{N}$ that draws $X_{1},\ldots,X_{n}$ independently from $P$ and continues $X_{n+1},\ldots,X_{N}$ under $\mathsf{P}_{n,X_{1:n}}^{*}$. On $E=\{1,\ldots,d\}$ with simplex $\Delta_{d}$ and interior $\Delta_{d}^{\circ}=\{q\in\Delta_{d}:\min_{x}q(x)>0\}$, for any $q_{0}\in\Delta_{d}$ and $p\in\Delta_{d}^{\circ}$ with $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$, the laws $\mathsf{H}_{n}$ and $P^{\otimes N}$ are mutually contiguous on $E^{N}$ (Lemma B.1 of the Supplement): events on $X_{1:N}$ have vanishing probability under $\mathsf{H}_{n}$ if and only if they have vanishing probability under $P^{\otimes N}$. Write $\Phi(x)=e_{x}\in\mathbb{R}^{d}$, so $Q_{n}\Phi=q_{n}$, $\mathbb{P}_{n}\Phi=\widehat{p}_{n}$, $\Theta_{\infty}=q_{\infty}$, and $\Sigma_{0}=\operatorname{diag}(p)-pp^{T}$.

<a id="S4.Thmtheorem1"></a>

**Theorem 4.1.** — [CL-040](v1.0.0/reader/#lean-CL-040)

*Let $E=\{1,\ldots,d\}$ be finite, fix $a>0$, $q_{0}\in\Delta_{d}$, and $p\in\Delta_{d}^{\circ}$, and run any invariant harmonic rule ([2.1](#S2.E1)) (with row-stochastic $K_{i}$ satisfying $K_{i}^{T}q_{i}=q_{i}$ on every history).*

- (a) *If* $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$*, the following are equivalent in* $P^{\infty}$*-probability:*

  - (i) $\Omega_{n}\to 0$;

  - (ii) $n^{-1}\mathsf{E}_{n}^{*}\sum_{i=n}^{\lfloor\kappa n\rfloor}1\{\mathfrak{d}_{i}>t\}\to 0$ *for all* $\kappa>1$ *and* $t>0$;

  - (iii) $n^{-1}\sum_{i=n}^{\lfloor\kappa n\rfloor}1\{\mathfrak{d}_{i}>t\}\to 0$ *for all* $\kappa>1$ *and* $t>0$;

  - (iv) $n^{-1}\sum_{i<n}\mathfrak{d}_{i}\to 0$.

- (b) *For* $d\geq 2$*, the following are equivalent:*

  - (i) *for each coordinate indicator* $e_{j}$ ($1\leq j\leq d$), $I_{n,\alpha}(e_{j})$ *satisfies the local non-undercoverage condition (*[3.11](#S3.E11)*) along its tilted family (*[3.9](#S3.E9));

  - (ii) $n^{1/2}\|q_{n}-\widehat{p}_{n}\|_{2}\to 0$ *in* $P^{\infty}$*-probability;*

  - (iii) $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$ *and* $n^{-1}\sum_{i<n}\|K_{i}-I\|_{F}^{2}\to 0$ *in* $P^{\infty}$*-probability;*

  - (iv) $n^{1/2}\|q_{n}-\widehat{p}_{n}\|_{2}=O_{P^{\infty}}(1)$ *and* $n^{-1}\sum_{i<n}\{1-\min_{x}K_{i}(x,x)\}\to 0$ *in* $P^{\infty}$*-probability.*

  *When* (i)–(iv) *hold,* $n^{-1}\sum_{i<n}E_{P}\|K_{i}-I\|_{F}^{2}\to 0$*, both* $\Omega_{n}$ *and* $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(q_{\infty}-q_{n})\},N_{\mathbb{R}^{d}}(0,\Sigma_{0})]$ *converge to zero in* $P^{\infty}$*-probability,* $P^{\infty}(p\in B_{n,\alpha})\to 1-\alpha$ *for every* $\alpha\in(0,1)$*, and every fixed nonconstant contrast* $f\in\mathbb{R}^{d}$ *satisfies the conclusions of* [Theorem 3.5](#S3.Thmtheorem5).

- (c) *Fix* $f\in\mathbb{R}^{d}$ *with* $f^{T}\Sigma_{0}f>0$*. If* $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$ *and* $n^{1/2}f^{T}(q_{n}-\widehat{p}_{n})\to 0$ *in* $P^{\infty}$*-probability, then* $\Omega_{n}(f)$ *and* $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}f^{T}(q_{\infty}-q_{n})\},N(0,f^{T}\Sigma_{0}f)]$ *converge to zero in* $P^{\infty}$*-probability, and* $P^{\infty}\{f^{T}p\in I_{n,\alpha}(f)\}\to 1-\alpha$ *for every* $\alpha\in(0,1)$.

The proportional-window contiguity mechanism behind [Theorem 4.1](#S4.Thmtheorem1) is elementary (Lemma B.1 of the Supplement). Let $p_{\min}=\min_{x}p(x)>0$, $V_{i}=\|q_{i}-p\|_{2}^{2}$, and $N=\lfloor\kappa n\rfloor$ ($\kappa>1$). On the prefix event $G_{n}(L)=\{nV_{n}\leq L\}$ with $n\geq 4L/p_{\min}^{2}$, every coordinate satisfies $q_{n}(x)\geq p_{\min}/2$, and $q_{i+1}\geq(1-\gamma_{i+1})q_{i}$ keeps $q_{i}(x)>p_{\min}/(2\kappa)=:\rho>0$ across every extension $n\leq i\leq N$, even when $q_{0}$ lies on the boundary of $\Delta_{d}$. Hence $\mathsf{P}_{n}^{*}$ and $P^{\otimes(N-n)}$ are mutually absolutely continuous on $X_{n+1:N}$ on $G_{n}(L)$, with one-step chi-square divergences $\chi^{2}(q_{i}\|p)$ and $\chi^{2}(p\|q_{i})$ both at most $V_{i}/\rho$. Iterating the one-step conditional $L^{2}$ bound $E_{i}V_{i+1}\leq\{1+(1+2d)\gamma_{i+1}\}V_{i}+\gamma_{i+1}^{2}$ (valid under both laws) bounds $E(\sum_{i=n}^{N-1}V_{i}\mid\mathcal{F}_{n})\leq C(\kappa,L)$ on $G_{n}(L)$, while iterating $(1+V_{i}/\rho)e^{-V_{i}/\rho}\leq 1$ yields the damped likelihood bound

$$
E_{\mu}\!\left\{\left(\frac{d\nu}{d\mu}\right)^{2}\exp\!\left(-\frac{1}{\rho}\sum_{i=n}^{N-1}V_{i}\right)\right\}\leq 1
$$

for both $(\nu,\mu)=(\mathsf{P}_{n}^{*},P^{\otimes(N-n)})$ and $(P^{\otimes(N-n)},\mathsf{P}_{n}^{*})$ on $G_{n}(L)$. Splitting on $\{\sum_{i=n}^{N-1}V_{i}\leq M\}$ with Cauchy–Schwarz and Markov’s inequality, and choosing $L$ then $M$ using $nV_{n}=O_{P^{\infty}}(1)$, transfers vanishing event probabilities both ways between $\mathsf{H}_{n}$ and $P^{\otimes N}$ after averaging over the prefix.

With window contiguity in hand, $n^{1/2}$-scale empirical centering at $n$ and $N=\lfloor\kappa n\rfloor$ makes $\sum_{j=n}^{N-1}R_{j}(X_{j+1})=o_{P^{\infty}}(n^{1/2})$ by ([3.8](#S3.E8)); contiguity carries this to $\mathsf{H}_{n}$, where $R_{j}(X_{j+1})$ is a bounded martingale difference, and fourth-moment uniform integrability forces $n^{-1}\sum_{j=n}^{N-1}E_{\mathsf{H}_{n}}(Q_{j}\|R_{j}\|^{2})\to 0$, yielding $\Omega_{n}\to 0$ and $n^{-1}\sum_{i<n}E_{P}\|K_{i}-I\|_{F}^{2}\to 0$. Conversely, $\max_{x}\{1-K_{i}(x,x)\}^{2}\leq\|K_{i}-I\|_{F}^{2}\leq 2d\max_{x}\{1-K_{i}(x,x)\}^{2}$ makes (iii) and (iv) equivalent and controls both noise and drift over late windows $[\lfloor\delta n\rfloor,n)$ (Supplement, Section B.1). Both clauses of (iv) involve only realized kernels and fitted means under repeated sampling $P^{\infty}$, with no continuation expectation; a single observed path cannot certify them. Neither tightness assumption can be dropped (Proposition B.3 of the Supplement), and in part (c) centering only $f$ without full-vector tightness allows other coordinates to break window contiguity (Supplement, Section B.1).

<a id="S4.Thmtheorem2"></a>

**Remark 4.2.** — [CL-041](v1.0.0/reader/#lean-CL-041)

Positive minimum mass $\min_{x\in E}p(x)>0$ cannot be replaced by full support on $\mathbb{R}^{d}$ or $\mathbb{N}_{0}$ (Supplement, Section B.3). On $\mathbb{R}^{d}$ with diffuse full-support $P=Q_{0}$, sample ties have probability zero whereas continuation repeats a draw at step $n+1$ with probability $n/(a+n)\to 1$; freezing via $K_{i}(x,\cdot)=Q_{i}$ after the first repeat matches the Pólya–Dirichlet opinion $P^{\infty}$-almost surely yet shrinks $R_{n,\alpha}$ and $|I_{n,\alpha}(\ell)|$ to $O(n^{-1})$ and drives nondegenerate coverage to zero (Proposition B.5 of the Supplement). On $\mathbb{N}_{0}$ with infinite-support $P$, window contiguity already fails for the calibrated identity urn $K_{i}=I$ (Proposition B.6 of the Supplement), and a full-support power-law repeat trigger satisfies $n^{1/2}\operatorname{TV}(Q_{n},\mathbb{P}_{n})\to 0$ $P^{\infty}$-almost surely and in $L^{2}(P^{\infty})$ while driving nondegenerate coverage to zero (Proposition B.7 of the Supplement).

<a id="S4.SS2"></a>

### 4.2 A boundary trigger with exact non-Gaussian undercoverage

At the boundary of the simplex, window contiguity fails even under pathwise empirical centering, so the interior assumption $p\in\Delta_{d}^{\circ}$ is needed in [Theorem 4.1](#S4.Thmtheorem1)(b). Let $E=\{1,2,3\}$ with $a>0$ and $q_{0}\in\Delta_{3}^{\circ}$, and set $\eta=aq_{0}(3)>0$. Consider the invariant rule that uses $K_{i}=I$ while state $3$ has not appeared ($3\notin\{X_{1},\ldots,X_{i}\}$) and switches to complete refresh, $K_{i}(x,\cdot)=Q_{i}$, after the first visit to state $3$, a predictable full freeze permitted by Berti et al. ([2021](#bib.bib10), (1) and (4)).

Under independent draws from $p=(1/2,1/2,0)^{T}$ with contrast $f=(1,-1,0)^{T}$, state $3$ never occurs, so $q_{n}=(aq_{0}+n\widehat{p}_{n})/(a+n)$, $nE_{P}\|q_{n}-\widehat{p}_{n}\|_{2}^{2}\to 0$, and $n^{1/2}Q_{n}f\Rightarrow N(0,1)$; by contrast, whenever $p(3)>0$, state $3$ occurs at a finite step almost surely and freezes $q_{n}$, making it inconsistent for $p$ (Supplement, Section B.2). Along a continuation under $\mathsf{P}_{n}^{*}$ from a state-$3$-free sample of size $n$, let $\tau_{n}>n$ be the first draw of state $3$. Before $\tau_{n}$, the continuation is a Pólya urn of mass $a+n$ and trigger mass $\eta$, giving

<a id="S4.E1"></a>

$$
\mathsf{P}_{n}^{*}(\tau_{n}>n+k)=\prod_{j=0}^{k-1}\left(1-\frac{\eta}{a+n+j}\right),\qquad\mathsf{P}_{n}^{*}(\tau_{n}/n>t)\longrightarrow t^{-\eta}\quad(t\geq 1).
\tag{4.1}
$$

Because complete refresh freezes $Q_{i}=Q_{\tau_{n}}$ for $i\geq\tau_{n}$ and $\operatorname{Var}_{Q_{\tau_{n}}}(f)\to 1$, summing harmonic weights from $\tau_{n}$ onward yields, $P^{\infty}$-almost surely,

<a id="S4.E2"></a>

$$
\Omega_{n}(f)=n\mathsf{E}_{n}^{*}\frac{\operatorname{Var}_{Q_{\tau_{n}}}(f)}{a+\tau_{n}+1}\longrightarrow\frac{\eta}{1+\eta}>0,
\tag{4.2}
$$

and hence

<a id="S4.E3"></a>

$$
n\operatorname{Var}_{n}^{*}(Q_{\infty}f)\longrightarrow\frac{1}{1+\eta}<1,\qquad n\operatorname{Var}_{P}(Q_{n}f)\longrightarrow 1.
\tag{4.3}
$$

Factoring the pre-trigger miss count from the $\{1,2\}$ Pólya urn and averaging its normal limit over $1-n/\tau_{n}\Rightarrow V_{\eta}\sim\operatorname{Beta}(1,\eta)$ gives the conditional weak and $\mathsf{W}_{2}$ limits $P^{\infty}$-almost surely. The same construction extends on any standard Borel space to bounded Hilbert features and to freezing after the $k$-th hit of any $P$-null trigger set $A$ with $0<Q_{0}(A)<1$, where $\eta=aQ_{0}(A)$ and $V\sim\operatorname{Beta}(k,\eta)$ (Supplement, Section B.2).

<a id="S4.Thmtheorem3"></a>

**Proposition 4.3.** — [CL-046](v1.0.0/reader/#lean-CL-046)

*On $E=\{1,2,3\}$, fix $a>0$ and $q_{0}\in\Delta_{3}^{\circ}$ with $\eta=aq_{0}(3)>0$, and run ([2.1](#S2.E1)) with $K_{i}(x,\cdot)=\delta_{x}$ when $3\notin\{X_{1},\ldots,X_{i}\}$ and $K_{i}(x,\cdot)=Q_{i}$ when $3\in\{X_{1},\ldots,X_{i}\}$. Under $P^{\infty}$ with $p=(1/2,1/2,0)^{T}$ and $f=(1,-1,0)^{T}$, let $Z\sim N(0,1)$ and $V_{\eta}\sim\operatorname{Beta}(1,\eta)$ be independent. Along $P^{\infty}$-almost every observed history,*

<a id="S4.E4"></a>

$$
\mathcal{L}_{n}^{*}\!\left\{n^{1/2}(Q_{\infty}f-Q_{n}f)\right\}\ \Longrightarrow\ \nu_{\eta}:=\mathcal{L}(V_{\eta}^{1/2}Z)
\tag{4.4}
$$

*in bounded-Lipschitz and quadratic Wasserstein distance, where $\nu_{\eta}$ has distribution function*

<a id="S4.E5"></a>

$$
H_{\eta}(x)=\eta\int_{0}^{1}\Phi_{\mathrm{N}}(xv^{-1/2})(1-v)^{\eta-1}\,dv.
\tag{4.5}
$$

*For each $\alpha\in(0,1)$, let $c_{\eta,\alpha}>0$ solve $H_{\eta}(c_{\eta,\alpha})=1-\alpha/2$. Then*

<a id="S4.E6"></a>

$$
P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\longrightarrow 2\Phi_{\mathrm{N}}(c_{\eta,\alpha})-1<1-\alpha.
\tag{4.6}
$$

Here $\nu_{\eta}$ has variance $(1+\eta)^{-1}$ and kurtosis $6(1+\eta)/(2+\eta)>3$, so limiting coverage in ([4.6](#S4.E6)) is determined by the mixture quantile $c_{\eta,\alpha}$ rather than the variance-matched normal cutoff $(1+\eta)^{-1/2}z_{1-\alpha/2}$; at nominal level $95\%$, ([4.6](#S4.E6)) gives $92.75\%$, $90.39\%$, $85.70\%$, and $77.40\%$ at $\eta=1/4$, $1/2$, $1$, and $2$. Even for $p,q_{0}\in\Delta_{d}^{\circ}$ with $q_{n}\to p$ almost surely, persistent smoothing can keep continuation variance strictly below sampling variance.

<a id="S4.F1"></a>

[![Figure](v1.0.0/reader/figures/occupation-coverage.png)](v1.0.0/reader/figures/occupation-coverage.pdf)

Figure 1 Analytical coverage (A–C) and refining-grid centering error (D), without Monte Carlo. A: Limiting coverage on $1-\alpha\in[70\%,100\%)$ for the $95\%$-stopped urn ([Proposition 3.7](#S3.Thmtheorem7), solid), the normal curve with continuation-to-sampling variance ratio $1/2$ ($c=3/4$ refresh or $N=2n$ truncation, dashed; $83.42\%$ at $95\%$), and the calibrated diagonal (dotted; includes [Proposition 3.6](#S3.Thmtheorem6)). B: Limiting nominal $95\%$ eigenmode coverage on $\beta\in(1/2,1]$ ([Section 5](#S5)), marking $\beta=0.7$ ($78.49\%$) and $0.9$ ($92.04\%$, three-state path) and $\beta=0.75$ ($83.42\%$, $c=3/4$). C: Exact-sum $95\%$ coverage at $n=100,200,500,1{,}000,2{,}000,5{,}000$ ($a=2$): four-point rule at $t=3,h=0$ (circles, matching the full unsmoothed $p=q_{0}=1/2$ urn; $94.31\%$, $94.63\%$ at $n=100,1{,}000$) and the $p=q_{0}=1/2$ urn truncated at $N=2n$ (squares, [Section 6.3](#S6.SS3); $86.68\%$, $84.53\%$). D: Root mean square of $n^{1/2}(Q_{n}-\mathbb{P}_{n})\sin$ by quadrature of the exact mean-square identity under $Q_{0}=N(0,1)$, $P=N(1/2,1)$, $a=2$, and $J_{i}=\lfloor\gamma\log_{2}(i+1)\rfloor$ at powers of two $n=2^{6},\ldots,2^{16}$ ([Proposition 6.1](#S6.Thmtheorem1)): vanishing for $\gamma=3/4,1/3$, and nonvanishing over the plotted range (about $0.18$–$0.28$) for $\gamma=1/5$ (asymptotic order $n^{1/10}$).

<a id="S5"></a>

## 5 Persistent smoothing on a finite simplex

### 5.1 Immediate local failure, covariance order, and spectral collapse

On the interior of a finite simplex, persistent smoothing breaks calibration even without boundary triggers or density-estimation bias. Let $E=\{1,\ldots,d\}$ ($d\geq 2$), fix $a>0$ and $q_{0},p\in\Delta_{d}^{\circ}$, and write $P_{p}^{\infty}$ and $E_{p}$ for independent sampling from $p$. Let $K(q)$ be a measurable row-stochastic matrix on $\Delta_{d}^{\circ}$ with $K(q)^{T}q=q$, continuous at $p$, updating by $q_{n+1}=q_{n}+\{K(q_{n})^{T}e_{X_{n+1}}-q_{n}\}/(a+n+1)$. On the tangent space $T=\{v\in\mathbb{R}^{d}:\mathbf{1}^{T}v=0\}$, equipped with the Euclidean inner product, orthogonal projector $\Pi_{T}=I_{d}-d^{-1}\mathbf{1}\mathbf{1}^{T}$, and identity $I_{T}$, set $A=K(p)^{T}|_{T}$, $A^{*}=\Pi_{T}K(p)|_{T}$, $\Sigma=(\operatorname{diag}(p)-pp^{T})|_{T}$, and $\Gamma=A\Sigma A^{*}$.

[Theorem 4.1](#S4.Thmtheorem1)(b) immediately rules out componentwise local calibration for every nonidentity persistent smoother, with no spectral or consistency assumption.

<a id="S5.Thmtheorem1"></a>

**Corollary 5.1.** — [CL-052](v1.0.0/reader/#lean-CL-052)

*Let $E=\{1,\ldots,d\}$ ($d\geq 2$), fix $a>0$ and $q_{0},p\in\Delta_{d}^{\circ}$, and let $K(q)$ be measurable and row-stochastic on $\Delta_{d}^{\circ}$ with $K(q)^{T}q=q$, continuous at $p$. If $K(p)\neq I_{d}$, then the coordinate intervals $I_{n,\alpha}(e_{j})$ ($1\leq j\leq d$) fail the componentwise local non-undercoverage criterion of [Theorem 4.1](#S4.Thmtheorem1)(b)*(i).

**Proof.**

If [Theorem 4.1](#S4.Thmtheorem1)(b)(i) held, then part (b)(iii) would yield both $n^{1/2}\|q_{n}-p\|_{2}=O_{P_{p}^{\infty}}(1)$ (hence $q_{i}\to p$ in $P_{p}^{\infty}$-probability) and $n^{-1}\sum_{i<n}E_{p}\|K(q_{i})-I_{d}\|_{F}^{2}\to 0$. Because $q\mapsto\|K(q)-I_{d}\|_{F}^{2}$ is continuous at $p$ and bounded by $2d$, bounded convergence gives $n^{-1}\sum_{i<n}E_{p}\|K(q_{i})-I_{d}\|_{F}^{2}\to\|K(p)-I_{d}\|_{F}^{2}>0$, a contradiction. ∎

In particular, [Corollary 5.1](#S5.Thmtheorem1) covers zero-eigenvalue rules such as complete refresh $K(q)=\mathbf{1}q^{T}$ ($A=0$), which covers $p$ pointwise surely when $q_{0}=p$ yet fails along nonzero local shifts. To quantify the resulting undercoverage at $p$ itself, assume next that $q_{n}\to p$ almost surely and every tangent eigenvalue of $A$ has real part exceeding $1/2$: damping each observation slows the decay of earlier errors while shrinking continuation increments, bracketing the multinomial covariance ($V\succeq\Sigma\succeq\Gamma$) and separating $V$ and $\Gamma$ whenever $K(p)\neq I_{d}$.

<a id="S5.Thmtheorem2"></a>

**Theorem 5.2.** — [CL-053](v1.0.0/reader/#lean-CL-053)

*Suppose every eigenvalue of $A$ has real part exceeding $1/2$, and $q_{n}\to p$ $P_{p}^{\infty}$-almost surely. Then*

$$
n^{1/2}(q_{n}-p)\Rightarrow N_{T}(0,V),\qquad\mathsf{W}_{2,T}\!\left[\mathcal{L}_{n}^{*}\bigl{\{}n^{1/2}(q_{\infty}-q_{n})\bigr{\}},N_{T}(0,\Gamma)\right]\longrightarrow 0,
$$

*where the conditional convergence holds $P_{p}^{\infty}$-almost surely, and $V$ is the unique operator on $T$ solving $(A-I_{T}/2)V+V(A^{*}-I_{T}/2)=\Gamma$. Moreover,*

<a id="S5.E1"></a>

$$
V\succeq\Sigma\succeq\Gamma,
\tag{5.1}
$$

*and $V=\Gamma$, $V=\Sigma$, and $K(p)=I_{d}$ are equivalent.*

Invariance transforms the multinomial score $e_{X_{n+1}}-q_{n}$ by the possibly nonsymmetric gain $K(q_{n})^{T}$ (compare Fong and Yiu, [2026a](#bib.bib23), Section 5.3). Under $P_{p}^{\infty}$, the drift $-K(q_{n})^{T}(q_{n}-p)$ yields the sampling limit via Berger ([1986](#bib.bib4), Corollary 2.7) without differentiating $K$, or via Fort ([2015](#bib.bib25), Theorem 2.1) given a local second-moment bound, producing the Lyapunov covariance of Benveniste, Métivier and Priouret ([1990](#bib.bib3), Part II, (4.5.33)); along continuations, martingale increments give $\Gamma$ with $\Sigma\succeq\Gamma$ by stationary contraction of $K(p)$ (Supplement, Sections C.1–C.3). For $V\succeq\Sigma$, the excess Lyapunov equation in Benveniste, Métivier and Priouret ([1990](#bib.bib3), Part I, proof of Proposition 4) gives

<a id="S5.E2"></a>

$$
V-\Sigma=\int_{0}^{\infty}e^{-(A-I_{T}/2)t}(A-I_{T})\Sigma(A^{*}-I_{T})e^{-(A^{*}-I_{T}/2)t}\,dt\succeq 0.
\tag{5.2}
$$

Since $\Sigma\succ 0$ on $T$, $V=\Gamma$ or $V=\Sigma$ forces $(A-I_{T})\Sigma(A^{*}-I_{T})=0$, hence $K(p)=I_{d}$ (Supplement, Section C.4).

For a nonconstant contrast $f\in\mathbb{R}^{d}$, write $V_{f}=\langle\Pi_{T}f,V\Pi_{T}f\rangle$ and $\Gamma_{f}=\langle\Pi_{T}f,\Gamma\Pi_{T}f\rangle$ for the asymptotic variances of $n^{1/2}f^{T}(q_{n}-p)$ and $n^{1/2}f^{T}(q_{\infty}-q_{n})$.

<a id="S5.Thmtheorem3"></a>

**Corollary 5.3.** — [CL-056](v1.0.0/reader/#lean-CL-056)

*Under the hypotheses of [Theorem 5.2](#S5.Thmtheorem2), every nonconstant $f\in\mathbb{R}^{d}$ satisfies*

<a id="S5.E3"></a>

$$
V_{f}=\Gamma_{f}\quad\Longleftrightarrow\quad V_{f}=\operatorname{Var}_{p}(f)\quad\Longleftrightarrow\quad K(p)f=f,
\tag{5.3}
$$

*and for every $\alpha\in(0,1)$, the equal-tailed interval $I_{n,\alpha}(f)$ in ([2.6](#S2.E6)) satisfies*

<a id="S5.E4"></a>

$$
P_{p}^{\infty}\{f^{T}p\in I_{n,\alpha}(f)\}\longrightarrow 2\Phi_{\mathrm{N}}\bigl{\{}z_{1-\alpha/2}(\Gamma_{f}/V_{f})^{1/2}\bigr{\}}-1\leq 1-\alpha,
\tag{5.4}
$$

*with equality if and only if $K(p)f=f$. In particular, if $K(p)$ is irreducible, $I_{n,\alpha}(f)$ strictly undercovers every nonconstant contrast without assuming reversibility.*

Given the two Gaussian limits, ([5.4](#S5.E4)) is the scalar calculation in the proof of Wang, Fong and Frazier ([2026](#bib.bib49), Corollary 1(i)), here supplied with the order $\Gamma_{f}\leq\operatorname{Var}_{p}(f)\leq V_{f}$ and equality criterion $K(p)f=f$. Along any nonconstant real eigenfunction $K(p)f=\beta f$ with $p^{T}f=0$ and $\beta>1/2$, we have $V_{f}=\{\beta^{2}/(2\beta-1)\}\operatorname{Var}_{p}(f)$ and $\Gamma_{f}=\beta^{2}\operatorname{Var}_{p}(f)$, reducing ([5.4](#S5.E4)) to

<a id="S5.E5"></a>

$$
2\Phi_{\mathrm{N}}\bigl{\{}z_{1-\alpha/2}(2\beta-1)^{1/2}\bigr{\}}-1.
\tag{5.5}
$$

For joint credible sets, in addition to the Euclidean ball $B_{n,\alpha}$ in ([2.5](#S2.E5)) for $\Phi(x)=e_{x}$, let $\widehat{\Gamma}_{n}$ be an $\mathcal{F}_{n}$-measurable positive definite operator on $T$ converging in $P_{p}^{\infty}$-probability to $\Gamma$, such as $[K(q_{n})^{T}\{\operatorname{diag}(q_{n})-q_{n}q_{n}^{T}\}K(q_{n})]|_{T}+n^{-1}I_{T}$, let $c_{n,\alpha}$ be the conditional $(1-\alpha)$-quantile of $n\langle q_{\infty}-q_{n},\widehat{\Gamma}_{n}^{-1}(q_{\infty}-q_{n})\rangle$, and set $E_{n,\alpha}=\{q\in\Delta_{d}:n\langle q-q_{n},\widehat{\Gamma}_{n}^{-1}(q-q_{n})\rangle\leq c_{n,\alpha}\}$ (Supplement, Section C.5). Write $\lambda_{1}(M)\geq\cdots\geq\lambda_{d-1}(M)$ for the ordered eigenvalues of a symmetric operator $M$ on $T$.

<a id="S5.Thmtheorem4"></a>

**Corollary 5.4.** — [CL-060](v1.0.0/reader/#lean-CL-060)

*Under the hypotheses of [Theorem 5.2](#S5.Thmtheorem2), for each $\alpha\in(0,1)$, $c_{n,\alpha}$ converges in $P_{p}^{\infty}$-probability to the $(1-\alpha)$-quantile $c_{d-1,\alpha}$ of $\chi_{d-1}^{2}$, $nR_{n,\alpha}^{2}$ converges in $P_{p}^{\infty}$-probability to the $(1-\alpha)$-quantile $r_{\alpha}^{2}$ of $\sum_{j=1}^{d-1}\lambda_{j}(\Gamma)Z_{j}^{2}$, and*

<a id="S5.E6"></a>

$$
\displaystyle P_{p}^{\infty}(p\in E_{n,\alpha})\longrightarrow\Pr\!\left(\sum_{j=1}^{d-1}\nu_{j}Z_{j}^{2}\leq c_{d-1,\alpha}\right)\leq 1-\alpha,
$$

$$
\displaystyle P_{p}^{\infty}(p\in B_{n,\alpha})\longrightarrow\Pr\!\left\{\sum_{j=1}^{d-1}\lambda_{j}(V)Z_{j}^{2}\leq r_{\alpha}^{2}\right\}\leq 1-\alpha,
\tag{5.6}
$$

*where $Z_{1},\ldots,Z_{d-1}$ are independent standard normal variables and $\nu_{j}\geq 1$ are the eigenvalues of $\Gamma^{-1/2}V\Gamma^{-1/2}$; in both lines of ([5.6](#S5.E6)), the inequality is strict if and only if $K(p)\neq I_{d}$.*

A general-space analog for within-cell refresh kernels on a finite Borel partition splits $C_{\Phi}(P)$ into between-cell and within-cell components and produces the same variance wedge on the within-cell part (Proposition C.1 of the Supplement). Returning to $\Delta_{d}^{\circ}$, when $A=K(p)^{T}|_{T}$ has a nonzero eigenvalue with real part at most $1/2$, joint Euclidean-ball coverage collapses completely without requiring global consistency of $q_{n}$ (Supplement, Section C.8).

<a id="S5.Thmtheorem5"></a>

**Theorem 5.5.** — [CL-062](v1.0.0/reader/#lean-CL-062)

*Let $E=\{1,\ldots,d\}$ with $d\geq 2$, fix $a>0$ and $q_{0},p\in\Delta_{d}^{\circ}$, and let $K$ be measurable and row-stochastic on $\Delta_{d}^{\circ}$ with $K(q)^{T}q=q$ and continuous at $p$. If $A=K(p)^{T}|_{T}$ has a nonzero eigenvalue $\lambda$ satisfying $\operatorname{Re}\lambda\leq 1/2$, then under $P_{p}^{\infty}$,*

<a id="S5.E7"></a>

$$
P_{p}^{\infty}\bigl{(}n^{1/2}\|q_{n}-p\|_{2}\leq R\bigr{)}\longrightarrow 0\qquad(R<\infty),
\tag{5.7}
$$

*and for the joint Euclidean credible ball $B_{n,\alpha}$ ($\Phi(x)=e_{x}$), $P_{p}^{\infty}(p\in B_{n,\alpha})\to 0$ for every $\alpha\in(0,1)$.*

The proof (Supplement, Section C.8) fixes a window factor $L>1$, lets $n\to\infty$ first, and only then sends $L\to\infty$. On $\{n^{1/2}\|q_{n}-p\|_{2}\leq R\}$, backward summation over $[\lfloor n/L\rfloor,n)$ keeps $q_{j}$ near $p$ and extracts a linearized weighted sum of categorical innovations that is asymptotically Gaussian as $n\to\infty$ at fixed $L$. Its limiting variance along a left eigenvector $w$ scales as $|\lambda|^{2}(w^{*}\Sigma w)\int_{1/L}^{1}x^{2\operatorname{Re}\lambda-2}\,dx$, growing logarithmically ($\log L$) at the critical threshold $\operatorname{Re}\lambda=1/2$ and algebraically ($L^{1-2\operatorname{Re}\lambda}$) when $\operatorname{Re}\lambda<1/2$, while continuation radii stay $O(n^{-1/2})$. Because $L$ is sent to $\infty$ after $n$, this argument yields zero limiting coverage without supplying a general rate in $n$. Excluding $\lambda=0$ is essential for pointwise collapse at $p$, since complete refresh from $q_{0}=p$ keeps $q_{n}=p$, whereas [Corollary 5.1](#S5.Thmtheorem1) rules it out locally. [Theorem 5.5](#S5.Thmtheorem5) concerns $B_{n,\alpha}$, not contrasts orthogonal to the slow eigenspace.

### 5.2 Global consistency, refresh, Metropolis–Hastings, and weight scope

The next lemma is a special case of Gladyshev ([1965](#bib.bib32), Theorem 1 and its vector extension), proved via Robbins and Siegmund ([1971](#bib.bib43), Theorem 1) without differentiating $K$ or requiring eigenvalues above $1/2$ (Supplement, Section C.6).

<a id="S5.Thmtheorem6"></a>

**Lemma 5.6.** — [CL-064](v1.0.0/reader/#lean-CL-064)

*Let $K$ be measurable and row-stochastic on $\Delta_{d}^{\circ}$ with $K(q)^{T}q=q$, fix $a>0$ and $q_{0},p\in\Delta_{d}^{\circ}$, and iterate $q_{n+1}=q_{n}+\{K(q_{n})^{T}e_{X_{n+1}}-q_{n}\}/(a+n+1)$ under $P_{p}^{\infty}$. If some $\kappa_{0}>0$ satisfies*

<a id="S5.E8"></a>

$$
(q-p)^{T}\frac{K(q)+K(q)^{T}}{2}(q-p)\geq\kappa_{0}\|q-p\|^{2}\quad(q\in\Delta_{d}^{\circ}),
\tag{5.8}
$$

*in particular if $v^{T}\{K(q)+K(q)^{T}\}v\geq 2\kappa_{0}\|v\|^{2}$ for all $v\in T$ and $q\in\Delta_{d}^{\circ}$, then $q_{n}\to p$ $P_{p}^{\infty}$-almost surely.*

Taking step $c/(a+n+1)$ toward the new observation in Berti et al. ([2021](#bib.bib10), (1) and (4)) gives the scalar refresh family

<a id="S5.E9"></a>

$$
K_{c}(q)=cI_{d}+(1-c)\mathbf{1}q^{T},\qquad\frac{1}{2}<c\leq 1,
\tag{5.9}
$$

which updates by $q_{n+1}=q_{n}+c(e_{X_{n+1}}-q_{n})/(a+n+1)$, satisfies ([5.8](#S5.E8)) with $\kappa_{0}=c$, and has

<a id="S5.E10"></a>

$$
V=\frac{c^{2}}{2c-1}\Sigma,\qquad\Gamma=c^{2}\Sigma.
\tag{5.10}
$$

For each nonconstant contrast, the sampling limit follows from Chung ([1954](#bib.bib18), Theorem 9) once we account for $a$ (Supplement, Section D.8), agreeing with Devraj and Meyn ([2017](#bib.bib19), Appendix A.1), while continuation leaves the factor $c^{2}$. Every nonconstant contrast undercovers when $c<1$. At $c=3/4$, nominal $95\%$ equal-tailed intervals have limiting coverage $83.42\%$ by ([5.5](#S5.E5)) ([Figure 1](#S4.F1)A,B). For $\operatorname{Bernoulli}(1/2)$ ($a=2$, $q_{0}=1/2$, $20{,}000$ replicates), Gaussian intervals with exact conditional variance gave $85.27\%$, $83.73\%$, and $83.32\%$ coverage at $n=256$, $4{,}096$, and $65{,}536$ (Supplement, Section D.8). At the critical value $c=1/2$, [Theorem 5.5](#S5.Thmtheorem5) drives joint Euclidean-ball coverage to zero. The continuation and sampling variance factors $v_{n}$ and $s_{n}$ satisfy $v_{n}/s_{n}\sim 1/\log n$. This gives no rate for actual coverage. At $a=2$ and $n=1{,}000$, the Gaussian variance-ratio benchmark $2\Phi_{\mathrm{N}}\{z_{0.975}(v_{n}/s_{n})^{1/2}\}-1$ is $57.29\%$ (Supplement, Section D.8).

Next, let $H$ be a symmetric stochastic proposal matrix on a connected graph over $E=\{1,\ldots,d\}$ ($d\geq 2$) with maximum off-diagonal mass $\rho_{\max}=\max_{i}\sum_{j\neq i}H_{i,j}$, and define the $q$-reversible Metropolis–Hastings kernel

<a id="S5.E11"></a>

$$
K(q)_{i,j}=H_{i,j}\min\{1,q_{j}/q_{i}\}\quad(i\neq j),\qquad K(q)_{i,i}=1-\sum_{j\neq i}K(q)_{i,j}.
\tag{5.11}
$$

If $\rho_{\max}<1/2$ then $q_{n}\to p$ almost surely and the tangent eigenvalues lie in $[1-2\rho_{\max},1)$ (Supplement, Section C.6), so $\rho_{\max}<1/4$ suffices for strict asymptotic undercoverage of $E_{n,\alpha}$, $B_{n,\alpha}$, and $I_{n,\alpha}(f)$ for every nonconstant $f$. On the three-state path $1\leftrightarrow 2\leftrightarrow 3$ with adjacent proposal probability $0.1$ ($\rho_{\max}=0.2$) at $p=(1,1,1)^{T}/3$, $K(p)=H$ has eigenfunctions $f_{1}=(1,0,-1)^{T}$ and $f_{2}=(1,-2,1)^{T}$ with eigenvalues $0.9$ and $0.7$, giving nominal $95\%$ limiting coverages $92.04\%$ and $78.49\%$ ([Figure 1](#S4.F1)B).

On $E=\{0,1\}^{k}$ ($k\geq 1$ fixed), a connected symmetric single-coordinate proposal with total off-diagonal mass $0<\rho_{\max}<1/4$ meets this bound. For independent coordinate flips, we adapt the classification proposal of Agnoletto, Rigon and Dunson ([2026b](#bib.bib2)) to a simplified setting with common flip probability $0<\delta<1/2$, unit harmonic steps, one fixed observation order, and infinite continuation (setting aside the tuned response, power-law steps, and permutation averaging of their experiment). At the uniform law $p=2^{-k}\mathbf{1}$, every proposal is accepted at $q=p$ and the smallest tangent eigenvalue is $(1-2\delta)^{k}$ (Supplement, Section C.8). Whenever $\delta\geq(1-2^{-1/k})/2$ (including $\delta=1/4$, which is critical at $k=1$ with $\lambda=1/2$ and subcritical for $k\geq 2$), [Theorem 5.5](#S5.Thmtheorem5) yields zero limiting coverage for $B_{n,\alpha}$ at every $0<\alpha<1$ and, for $k=1$, for each nonconstant contrast; below this threshold, $B_{n,\alpha}$, $E_{n,\alpha}$, and each nonconstant contrast retain positive limiting coverage strictly below $1-\alpha$.

<a id="S5.Thmtheorem7"></a>

**Remark 5.7.** — [CL-069](v1.0.0/reader/#lean-CL-069)

Our undercoverage results depend essentially on unit harmonic step decay $(a+i+1)^{-1}$. In the identity-update example $K_{i}=I$, replacing unit harmonic weights with slower power-law weights $\omega_{i}=(a+i+1)^{-\zeta}$ ($1/2<\zeta<1$), as in rule MAD-2/3 of Agnoletto, Rigon and Dunson ([2026b](#bib.bib2)), turns nominal coverage into overcoverage. For any bounded scalar feature of positive variance $\sigma^{2}$, set $b_{n}^{2}=\sum_{i\geq n}\omega_{i}^{2}\sim n^{1-2\zeta}/(2\zeta-1)$ and define the variance factor $s_{n}$ by $s_{0}=0$ and $s_{i+1}=(1-\omega_{i})^{2}s_{i}+\omega_{i}^{2}$. Then the conditional continuation variance divided by $b_{n}^{2}$ converges in $P^{\infty}$-probability to $\sigma^{2}$, while the sampling variance is $\sigma^{2}s_{n}\sim\sigma^{2}\omega_{n}/2\ll\sigma^{2}b_{n}^{2}$. Conditional normal quantiles around $Q_{n}f$ therefore outgrow the $o_{P^{\infty}}(b_{n})$ sampling error, and equal-tailed coverage tends to $1$ at every nominal level (Supplement, Section D.8). In simulations of Newton’s recursion, Fortini and Petrone ([2020](#bib.bib26), Section 5.3) observed narrow intervals that miss the data-generating mixing distribution under harmonic weights and wider intervals under slower weights.

At harmonic order $g/(a+i+1)$ with $K_{i}=I_{d}$ and $1/2<g<a+1$, we have $V_{g}=\{g^{2}/(2g-1)\}\Sigma$ (Chung, [1954](#bib.bib18), Theorem 9) and $\Gamma_{g}=g^{2}\Sigma$, so $g=1$ is the unique constant multiplier giving $V_{g}=\Gamma_{g}$ or $V_{g}=\Sigma$. Because one weight governs both stages, this differs from adjusting only the resampling gain at a fixed estimate (Fong and Yiu, [2026a](#bib.bib23), Section 5.3). Absorbing $g>1$ into $\widetilde{K}_{i}=gK_{i}+(1-g)Q_{i}$ inside ([2.1](#S2.E1)) requires the minorization $K_{i}(x,\cdot)\geq(1-g^{-1})Q_{i}$. That condition fails whenever a transition kernel assigns zero mass to a state of positive predictive mass, and fails for binary product proposals at $p=2^{-k}\mathbf{1}$ when $(2\delta)^{k}<1-g^{-1}$. For a continuous distribution function $F_{Q}$, any interior row ($0<F_{Q}(x)<1$), and $0<|\rho|<1$ (at $\rho=0$ the kernel is complete refresh), minorization also eventually fails for the Gaussian-copula update (Hahn, Martin and Walker, [2018](#bib.bib33); Holmes and Walker, [2023](#bib.bib35)) under the larger weight $(2-i^{-1})/(i+1)$ of Fong, Holmes and Walker ([2023](#bib.bib22)) (Supplement, Section D.8).

<a id="S6"></a>

## 6 Spatial refinement, adaptive budgets, and finite simulation

<a id="S6.SS1"></a>

### 6.1 Refining-grid spatial smoothing on the real line

Calibration can be preserved while smoothing every observation if the kernels localize fast enough in space. Take $E=\mathbb{R}$, fix $a>0$, and choose an initial opinion $Q_{0}$ with a strictly positive Lebesgue density $q_{0}$. For nondecreasing integers $0\leq J_{0}\leq J_{1}\leq\cdots$, let $\mathcal{A}_{i}=\{[kw_{i},(k+1)w_{i}):k\in\mathbb{Z}\}$ be nested dyadic partitions with cell width $w_{i}=2^{-J_{i}}\leq 1$, let $A_{i}(x)\in\mathcal{A}_{i}$ be the cell containing $x$, and smooth step $i$ conditionally across $A_{i}(X_{i+1})$ by

<a id="S6.E1"></a>

$$
K_{i}(x,dy)=Q_{0}\{dy\mid A_{i}(x)\}=\frac{1_{A_{i}(x)}(y)}{Q_{0}\{A_{i}(x)\}}\,Q_{0}(dy).
\tag{6.1}
$$

This dyadic family specializes the refining-partition construction of Berti et al. ([2021](#bib.bib10), Example 13) and Berti et al. ([2023a](#bib.bib11), Examples 3–4), generalizing the fixed-partition kernel in Berti et al. ([2023b](#bib.bib12), Example 1). Berti et al. ([2023a](#bib.bib11), Theorem 4) compare one-step predictions and path laws for a nonatomic base and, after Theorem 5, leave the terminal measure $Q_{\infty}$ in Example 4 open. On every finite history $X_{1:n}\in\mathbb{R}^{n}$, $Q_{n}$ has strictly positive Lebesgue density $g_{n}q_{0}$, where

<a id="S6.E2"></a>

$$
g_{n}(y):=\frac{dQ_{n}}{dQ_{0}}(y)=\frac{1}{a+n}\left[a+\sum_{i=0}^{n-1}\frac{1_{A_{i}(X_{i+1})}(y)}{Q_{0}\{A_{i}(X_{i+1})\}}\right].
\tag{6.2}
$$

Whereas the predictive kernel density estimator of Hilbert et al. ([2026](#bib.bib34)) refits every past observation with the current bandwidth $h_{n}$, here each draw $X_{i+1}$ retains its earlier cell $A_{i}(X_{i+1})$ even as later cells narrow. Because $\mathcal{A}_{m}$ refines $\mathcal{A}_{i}$ for every $i<m$, $g_{m}$ is constant on each cell $A\in\mathcal{A}_{m}$, so $Q_{m}(\cdot\mid A)=Q_{0}(\cdot\mid A)$ and $Q_{m}K_{m}=Q_{m}$ hold on every history.

<a id="S6.Thmtheorem1"></a>

**Proposition 6.1.** — [CL-074](v1.0.0/reader/#lean-CL-074)

*Let $E=\mathbb{R}$, let $Q_{0}$ have a strictly positive Lebesgue density, fix $a>0$, and iterate ([2.1](#S2.E1)) with ([6.1](#S6.E1)) at cell widths $w_{i}=2^{-J_{i}}$ ($0\leq J_{0}\leq J_{1}\leq\cdots$ in $\mathbb{N}_{0}$). Let $\Phi:\mathbb{R}\to\mathcal{H}$ satisfy $\sup_{x}\|\Phi(x)\|\leq B<\infty$ and $\|\Phi(x)-\Phi(y)\|\leq L_{\Phi}|x-y|$.*

- (a) *Suppose* $\sum_{i=0}^{n-1}w_{i}=o(n^{1/2})$*, and let* $P$ *be any Borel probability measure on* $\mathbb{R}$*. Then* $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ *and* $\Omega_{n}\leq nL_{\Phi}^{2}w_{n}^{2}/(a+n+1)\to 0$ *on every history, while* $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ *and* $\mathsf{W}_{2,\mathcal{H}}[\mathcal{L}_{n}^{*}(Z_{n}),N_{\mathcal{H}}\{0,C_{\Phi}(P)\}]\to 0$ $P^{\infty}$*-almost surely. Consequently, for every* $\alpha\in(0,1)$, $P^{\infty}(P\Phi\in B_{n,\alpha})\to 1-\alpha$ *when* $C_{\Phi}(P)\neq 0$*, and* $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 1-\alpha$ *when* $\langle\ell,C_{\Phi}(P)\ell\rangle>0$.

- (b) *Suppose* $w_{i}\downarrow 0$ *with* $\sum_{i=0}^{n-1}w_{i}^{2}=o(n^{1/2})$*, and suppose* $r=dP/dQ_{0}$ *admits a strictly positive version with* $\psi=\log r\in C^{1}(\mathbb{R})$ *whose unit-neighborhood envelope* $M(x)=\sup_{|y-x|\leq 1}|\psi^{\prime}(y)|$ *satisfies* $PM<\infty$*. Then* $\Omega_{n}\leq nL_{\Phi}^{2}w_{n}^{2}/(a+n+1)\to 0$ *still holds on every history, while* $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ *in* $L^{2}(P^{\infty})$*; moreover* $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ *and* $\mathsf{W}_{2,\mathcal{H}}[\mathcal{L}_{n}^{*}(Z_{n}),N_{\mathcal{H}}\{0,C_{\Phi}(P)\}]\to 0$ $P^{\infty}$*-almost surely, and the same nondegenerate coverage limits hold for* $B_{n,\alpha}$ *and* $I_{n,\alpha}(\ell)$.

- (c) *Suppose* $J_{i}\to\infty$ *and* $\sum_{i=0}^{\infty}\{w_{i}(a+i+1)^{2}\}^{-1}<\infty$ *(which implies* $nw_{n}\to\infty$*). On every finite history* $x_{1:n}\in\mathbb{R}^{n}$, $Q_{\infty}$ *in (*[2.3](#S2.E3)*) is* $\mathsf{P}_{n,x_{1:n}}^{*}$*-almost surely absolutely continuous with respect to Lebesgue measure with* $\operatorname{TV}(Q_{N},Q_{\infty})\to 0$ $\mathsf{P}_{n,x_{1:n}}^{*}$*-almost surely; under independent sampling from any Lebesgue-absolutely-continuous law* $P$, $\operatorname{TV}(Q_{n},P)\to 0$ $P^{\infty}$*-almost surely.*

Because $K_{i}(x,\cdot)$ is supported on $A_{i}(x)$, $\|R_{i}(x)\|\leq L_{\Phi}w_{i}$ and $\mathfrak{d}_{i}\leq L_{\Phi}^{2}w_{i}^{2}$ hold on every history, yielding part (a) directly from ([3.8](#S3.E8)) without any smoothness or density assumption on $P$. In part (b), the $C^{1}$ log-ratio $\psi=\log(dP/dQ_{0})$ and its $P$-integrable local envelope $M$ improve centering under sampling: on any cell $A$ of width $w\leq 1$, $r/Q_{0}(r\mid A)\geq e^{-\operatorname{osc}_{A}\psi}$, giving $\operatorname{TV}\{P(\cdot\mid A),Q_{0}(\cdot\mid A)\}\leq 1-e^{-\operatorname{osc}_{A}\psi}\leq wM(x)$ for every $x\in A$. Multiplying by the feature diameter $L_{\Phi}w$ yields one-step drift $\|PR_{i}\|\leq L_{\Phi}w_{i}^{2}PM$, while the independent centered residuals have mean squared norm $n^{-1}\sum_{i<n}P\|R_{i}-PR_{i}\|^{2}\leq L_{\Phi}^{2}n^{-1}\sum_{i<n}w_{i}^{2}\to 0$, so [Theorem 3.3](#S3.Thmtheorem3) applies (Supplement, Section A.7).

Among power-law schedules $w_{i}\asymp(i+1)^{-\gamma}$, parts (a) and (c) hold together for $1/2<\gamma<1$, as at $J_{i}=\lfloor\frac{3}{4}\log_{2}(i+1)\rfloor$. For arbitrary Borel laws, such schedules calibrate nondegenerate bounded Lipschitz features, including the feature map $\Phi_{\sigma}$ of the characteristic Gaussian kernel (Sriperumbudur et al., [2010](#bib.bib46), Theorem 9). They yield density-valued continuation limits (Berti, Pratelli and Rigo, [2013](#bib.bib7), Theorems 1 and 4), and part (c) already gives Lebesgue densities and total-variation continuation convergence across all $0<\gamma<1$ (compare Hilbert et al., [2026](#bib.bib34), Theorems 2.7–2.8, for refitted kernel density continuations; Supplement, Section A.7). When $P$ has a Lebesgue density, they also give total-variation consistency under sampling. Under the smooth-ratio and integrable-envelope hypotheses of part (b), parts (b) and (c) hold together across $1/4<\gamma<1$, including the classical histogram rate $\gamma=1/3$. The threshold $\gamma=1/4$ is sharp for this smooth class: when $q_{0}$ is positive and continuous and $f$ is bounded $C^{1}$ with bounded derivative, Supplement, Section A.7 shows $P(K_{w}f-f)=-(w^{2}/12)P(f^{\prime}\psi^{\prime})+o(w^{2})$ as $w\downarrow 0$. For $Q_{0}=N(0,1)$, $P=N(1/2,1)$, and $f(x)=\sin x$, the coefficient is $-e^{-1/2}\cos(1/2)/24\approx-0.02218$. In [Figure 1](#S4.F1)D, the root mean square of $n^{1/2}(Q_{n}-\mathbb{P}_{n})f$ vanishes at $\gamma=3/4$ and $\gamma=1/3$ and stays nonvanishing (about $0.18$–$0.28$) across the plotted range at $\gamma=1/5$. For $0<\gamma\leq 1/4$ the drift is asymptotically negative and of order $n^{1/2-2\gamma}$, hence of order $n^{1/10}$ at $\gamma=1/5$. It drives coverage to zero for $0<\gamma<1/4$ and keeps $\limsup$ coverage strictly below nominal at $\gamma=1/4$.

<a id="S6.SS2"></a>

### 6.2 Sublinear smoothing budgets and adaptive discrete smoothing

Without spatial localization, how often can we smooth? Write $K_{i}=(1-u_{i})I+u_{i}M_{i}$ in ([2.1](#S2.E1)), where $u_{i}\in[0,1]$ and the $Q_{i}$-invariant kernels $M_{i}$ are predictable, under a deterministic nondecreasing budget $m$ satisfying

<a id="S6.E3"></a>

$$
\sum_{i=0}^{n-1}u_{i}\leq m(n),\qquad m(n)=o(n),
\tag{6.3}
$$

on every observed and simulated history without resetting either $i$ or $S_{n}^{\mathrm{int}}=\sum_{i<n}u_{i}$ at continuation (any predictable $u_{n}^{\mathrm{raw}}\in[0,1]$ satisfies ([6.3](#S6.E3)) once clipped to $\min\{u_{n}^{\mathrm{raw}},[m(n+1)-S_{n}^{\mathrm{int}}]_{+}\}$). Telescoping the update immediately gives

$$
(a+n)(Q_{n}-\mathbb{P}_{n})=a(Q_{0}-\mathbb{P}_{n})+\sum_{i<n}u_{i}\{M_{i}(X_{i+1},\cdot)-\delta_{X_{i+1}}\},
$$

so $\operatorname{TV}(Q_{n},\mathbb{P}_{n})\leq\{a+m(n)\}/(a+n)\to 0$ on every history. Sublinear budgets therefore serve finite-sample discrete stabilization rather than producing asymptotically smooth continuous densities.

<a id="S6.Thmtheorem2"></a>

**Proposition 6.2.** — [CL-077](v1.0.0/reader/#lean-CL-077)

*In this budgeted mixture setting with $\sum_{i<n}u_{i}\leq m(n)=o(n)$ on every observed and continuation history, let $\Phi:E\to\mathcal{H}$ satisfy $\sup_{x}\|\Phi(x)\|\leq B<\infty$, and let $X_{1},X_{2},\ldots$ be independent draws from $P$. Then $\Omega_{n}\to 0$ uniformly over starting histories, and $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ and $\mathsf{W}_{2,\mathcal{H}}[\mathcal{L}_{n}^{*}(Z_{n}),N_{\mathcal{H}}\{0,C_{\Phi}(P)\}]\to 0$ $P^{\infty}$-almost surely. If $m(n)=o(n^{1/2})$, then $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ on every history, and $B_{n,\alpha}$ and $I_{n,\alpha}(\ell)$ achieve limiting coverage $1-\alpha$ under $P^{\infty}$ whenever $C_{\Phi}(P)\neq 0$ and $\langle\ell,C_{\Phi}(P)\ell\rangle>0$, respectively.*

Here $\mathfrak{d}_{i}\leq 4B^{2}u_{i}$ and summation by parts give

<a id="S6.E4"></a>

$$
\sup_{x_{1:n}\in E^{n}}n\sum_{i=n}^{\infty}\frac{\mathsf{E}_{n,x_{1:n}}^{*}u_{i}}{(a+i+1)^{2}}\longrightarrow 0
\tag{6.4}
$$

(Supplement, Section D.5). Without further structure on $M_{i}$, the rate $m(n)=o(n^{1/2})$ is sharp: on $E=[0,1]$ with $Q_{0}=\operatorname{Unif}[0,1]$, letting $M_{i}$ fix $\{X_{1},\ldots,X_{i}\}$ and redraw from $Q_{0}$ elsewhere preserves $Q_{i}$ on every history, yet under $P=\operatorname{Beta}(2,1)$ with $f(x)=x$ and deterministic weights spending the full budget $\sum_{i<n}u_{i}=n^{1/2}$, nominal $95\%$ equal-tailed coverage drops to $89.10\%$ (Proposition D.2 of the Supplement).

Calibration extends to every $m(n)=o(n)$ once drift scales with current estimation error: suppose a bounded Borel feature $\Psi:E\to\mathcal{H}_{0}$ ($\sup_{x}\|\Psi(x)\|_{\mathcal{H}_{0}}\leq B<\infty$) admits $L<\infty$ and predictable linear operators $L_{i}(x_{1:i}):\mathcal{H}_{0}\to\mathcal{H}_{0}$ such that, for every $x_{1:i}\in E^{i}$ and zero-mass finite signed Borel measure $\nu$,

<a id="S6.E5"></a>

$$
(\nu M_{i})\Psi=L_{i}(\nu\Psi),\qquad\sup_{i\geq 0,\,x_{1:i}\in E^{i}}\|L_{i}(x_{1:i})\|_{\mathcal{H}_{0}\to\mathcal{H}_{0}}\leq L.
\tag{6.5}
$$

In this *bounded-operator budget regime*, let $\Phi(x)=c_{0}+T\Psi(x)$ for $c_{0}\in\mathcal{H}$ and bounded linear $T:\mathcal{H}_{0}\to\mathcal{H}$.

<a id="S6.Thmtheorem3"></a>

**Theorem 6.3.** — [CL-080](v1.0.0/reader/#lean-CL-080)

*In the bounded-operator budget regime, under independent sampling $P^{\infty}$ from any distribution $P$ on $E$,*

<a id="S6.E6"></a>

$$
\Bigl{\{}E_{P}\bigl{\|}n^{1/2}(Q_{n}\Phi-\mathbb{P}_{n}\Phi)\bigr{\|}^{2}\Bigr{\}}^{1/2}\leq C\bigl{[}n^{-1/2}+\{m(n)/n\}^{1/2}\bigr{]}\longrightarrow 0,
\tag{6.6}
$$

*where $C<\infty$ depends only on $(a,m,B,L,\|T\|)$ and is uniform over $Q_{0}$, $P$, and all admissible predictable policies, and the $\{m(n)/n\}^{1/2}$ rate is sharp even in $L^{1}(P^{\infty})$. Consequently, $n^{1/2}(Q_{n}\Phi-P\Phi)$ under $P^{\infty}$ and $\mathcal{L}_{n}^{*}(Z_{n})$ (in $\mathsf{W}_{2,\mathcal{H}}$, $P^{\infty}$-almost surely) both converge to $N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$, and for every $\alpha\in(0,1)$, $P^{\infty}(P\Phi\in B_{n,\alpha})\to 1-\alpha$ when $C_{\Phi}(P)\neq 0$ and $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 1-\alpha$ when $\langle\ell,C_{\Phi}(P)\ell\rangle>0$.*

Three families satisfy ([6.5](#S6.E5)) (Supplement, Section D.1): (i) refresh kernels $M_{i}(x,\cdot)=Q_{i}$ on any standard Borel space ($\Psi=\Phi$, $L_{i}=0$); (ii) arbitrary predictable $q_{i}$-invariant stochastic matrices on finite $E=\{1,\ldots,d\}$ ($\Psi(x)=e_{x}\in\mathbb{R}^{d}$, $L_{i}=M_{i}^{T}$, $L=d^{1/2}$); and (iii) Metropolis–Hastings kernels on finite or countable discrete $E$ from predictable symmetric stochastic proposals ($L=2^{1/2}$ by Schur’s test). Closing the drift as $P(M_{i}-I)\Psi=(I-L_{i})(Q_{i}\Psi-P\Psi)$ yields ([6.6](#S6.E6)) via an exponential-potential bound, with fourth-moment exceedance and layer-cake bounds (Supplement, Sections D.3–D.4); for bounded scalar features $f=c_{0}+T\Psi$ with a variance floor $\operatorname{Var}_{P}(f)\geq v>0$, a uniform finite-sample coverage-error bound of order $[\{1+m(n)\}/n]^{1/3}+\{\sup_{k\geq n}m(k)/k\}^{1/3}$ appears in Proposition D.3 of the Supplement, and Supplement, Section D.8 evaluates the variance-ratio benchmark for $n/\log n$ freeze schedules.

In particular, on $E=\{1,\ldots,d\}$ or $E=\mathbb{N}_{0}$, any discrete Metropolis–Hastings kernel $K_{i}$ with predictable stochastic proposal $H^{(i)}$ and maximum off-diagonal mass $\rho_{i}=\sup_{x\in E}\sum_{y\neq x}H^{(i)}_{x,y}$ decomposes as $K_{i}=(1-\rho_{i})I+\rho_{i}M_{i}$. Whenever $\sum_{i<n}\rho_{i}\leq m(n)=o(n)$ on every observed and continuation history without reset (for instance under cooling $\rho_{i}\leq\min\{1,C(i+1)^{-\beta}\}$, $\beta\in(0,1]$, or clipping at unit harmonic weight), [Theorem 6.3](#S6.Thmtheorem3) restores asymptotic calibration for unit-harmonic discrete Metropolis–Hastings updates (modifying the fixed-proposal construction of Agnoletto, Rigon and Dunson ([2026b](#bib.bib2))). This holds on finite $E$ for arbitrary proposals and on $\mathbb{N}_{0}$ for symmetric proposals, covering joint $\ell^{2}(\mathbb{N}_{0})$ balls, contrasts $\ell\in\ell^{2}(\mathbb{N}_{0})$, and finite-set tails.

<a id="S6.SS3"></a>

### 6.3 Finite simulation horizons and Dirichlet completion

Suppose the observer simulates $N-n$ extra draws and uses $Q_{N}$ in place of $Q_{\infty}$. On every history with $Q_{n}\|\Phi\|^{2}<\infty$,

$$
\mathsf{W}_{2,\mathcal{H}}^{2}\bigl{[}\mathcal{L}_{n}^{*}\bigl{\{}n^{1/2}(Q_{N}\Phi-Q_{n}\Phi)\bigr{\}},\mathcal{L}_{n}^{*}(Z_{n})\bigr{]}\leq\frac{n\operatorname{tr}C_{\Phi}(Q_{n})}{a+N+1}
$$

(Supplement, Section A.6), at most $nB^{2}/(a+N+1)$ when $\sup_{x}\|\Phi(x)\|\leq B<\infty$. For such bounded $\Phi$, if $N/n\to r\in(1,\infty)$, $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$, and $\Omega_{n}\to 0$ in $P^{\infty}$-probability, then $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{N}\Phi-Q_{n}\Phi)\}\to N_{\mathcal{H}}\{0,(1-r^{-1})C_{\Phi}(P)\}$ in $\mathsf{W}_{2,\mathcal{H}}$ in probability.

The same $(1-r^{-1})$ factor arises by truncating the Gaussian location series (Holmes and Walker, [2023](#bib.bib35), Example 5.1), differencing fixed-design regression covariances (Agnoletto, Rigon and Dunson, [2026a](#bib.bib1), Propositions 2–3 and Section 3.4) (with a Gaussian tail correction as in Fong and Yiu ([2026a](#bib.bib23), Section 3.4)), or splitting raw quantile increments (Fong and Yiu, [2026b](#bib.bib24), Theorem 2). Under $N/n\to r\in(1,\infty)$, for bounded positive-variance scalar $f$ with $\operatorname{Var}_{Q_{n}}(f)\to\operatorname{Var}_{P}(f)$, $\Omega_{n}(f)\to 0$, and $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\to 0$ in $P^{\infty}$-probability, $Q_{N}f$ quantiles give limiting equal-tailed coverage $2\Phi_{\mathrm{N}}\{z_{1-\alpha/2}(1-r^{-1})^{1/2}\}-1$. Stopping an unsmoothed Pólya urn at $N=2n$ yields $83.42\%$ nominal-$95\%$ limiting coverage, matching the $c=3/4$ refresh curve at all levels ($86.68\%$ at $n=100$, $84.53\%$ at $n=1{,}000$ by exact sums, $p=q_{0}=1/2$, $a=2$; [Figure 1](#S4.F1)A,C). Rescaling via $Q_{n}+(1-n/N)^{-1/2}(Q_{N}-Q_{n})$ stays a probability measure on $E$ for $N>n$ (Supplement, Section A.6) and restores first-order scalar coverage. Completing with one draw $D_{N}\sim\operatorname{DP}\{(a+N)Q_{N}\}$ (one Dirichlet vector on finite $E$) has centered $n^{1/2}$-scaled squared $\mathsf{W}_{2,\mathcal{H}}$ error at most $n\sum_{i=N}^{\infty}\mathsf{E}_{n}^{*}\mathfrak{d}_{i}/\{(a+i+1)(a+i+2)\}$ when $Q_{n}\|\Phi\|^{2}<\infty$, exact for unsmoothed tails ($K_{i}=I$, $i\geq N$). When post-$N$ invariant kernels are unknown at a fixed history with $Q_{N}\|\Phi\|^{2}<\infty$, $(Q_{N}+D_{N})/2$ gives the unique minimax square-integrable feature law for $\Theta_{\infty}$ in $\mathsf{W}_{2,\mathcal{H}}$ over invariant continuations, with exact radius $\frac{1}{2}\{\operatorname{tr}C_{\Phi}(Q_{N})/(a+N+1)\}^{1/2}$ (Supplement, Section A.6); this fixed-history guarantee is separate from frequentist coverage, pooled histories, and exact identity-tail completion.

<a id="S7"></a>

## 7 Discussion

Smoothing presents a dilemma for predictive inference. A forecaster may have good reasons to smooth the empirical distribution, such as maintaining a positive density or assigning probability to observations that have never occurred. Yet the same smoothing that spreads mass beyond the observed sample can distort the uncertainty reported by predictive resampling.

Our results place a limit on how much freedom this leaves. Within the unit-harmonic invariant class ([2.1](#S2.E1)), fix a bounded nondegenerate scalar feature, and evaluate its equal-tailed intervals along the fixed local tilts ([3.9](#S3.E9)). A martingale posterior that achieves at least nominal asymptotic coverage across confidence levels while keeping its level-averaged squared half-width asymptotically at most the efficient Gaussian value must agree, to first order, with the Bayesian bootstrap ([Theorem 3.5](#S3.Thmtheorem5)(a)). The predictive distributions themselves may look quite different. Their uncertainty about the feature of interest must eventually look the same.

This boundary separates what calibration allows and rules out. Continuous smoothers on the interior of a finite simplex with $K(p)\neq I_{d}$ break coordinatewise local calibration ([Corollary 5.1](#S5.Thmtheorem1)); dropping the width bound permits exact all-level calibration with arbitrarily inefficient intervals ([Proposition 3.6](#S3.Thmtheorem6)), yet contrasts fixed by $K(p)$ can stay calibrated ([Corollary 5.3](#S5.Thmtheorem3)). Nor does feature agreement identify covariance loss: under the width bound alone, inflated predictive variance can offset positive $\Omega_{n}(f)$ by ([3.13](#S3.E13)) (Supplement, Section A.9), whereas under the predictive-variance ceiling ([3.12](#S3.E12)), agreement also forces variance consistency, empirical centering, and $\Omega_{n}(f)\to 0$ ([Theorem 3.5](#S3.Thmtheorem5)(b)).

Standard nominal levels fall short. Even under the ceiling, equal-tailed intervals through $95\%$ probe only central quantiles and miss tail truncation, hiding positive loss behind exact $95\%$ local coverage ([Proposition 3.7](#S3.Thmtheorem7)) or exact coverage at every level through $95\%$ with strict undercoverage above it; [Theorem 3.5](#S3.Thmtheorem5)(b) uses levels dense in an interval up to one and every fixed tilt $h\in\mathbb{R}$, while no bounded tilt range suffices (Supplement, Section A.9).

The two $83.42\%$ examples give a practical diagnostic. Persistent refresh ($c=3/4$) and an unsmoothed Pólya urn stopped at $N=2n$ both yield $83.42\%$ limiting coverage at nominal $95\%$, and extra Monte Carlo draws only estimate the same conditional law. Extending $N$ separates them. At $N=2n$, the unsmoothed urn misses half the limiting continuation variance; under the proportional-horizon hypotheses of [Section 6.3](#S6.SS3) ($N/n\to r>1$), stopping at $N\sim rn$ omits fraction $1/r$ of a nondegenerate limiting covariance, whereas $O(i^{-2})$ conditional step variances alone give only an upper bound on the omitted tail. Longer simulation ($N/n\to\infty$) cures early stopping but leaves persistent refresh at $83.42\%$; one $\operatorname{DP}\{(a+N)Q_{N}\}$ draw completes the unsmoothed urn exactly, and $({1-n/N})^{-1/2}$ rescaling restores first-order scalar coverage ([Section 6.3](#S6.SS3)). The accompanying code (Suarez, [2026a](#bib.suarez-archive)) computes finite-sample coverage for the stopped urn by summing binomial probabilities.

Nor does calibration force a forecaster back to empirical point masses. On $\mathbb{R}$ from a positive initial density, refining dyadic grids keep a strictly positive Lebesgue density at every finite sample size and calibrate bounded nondegenerate Lipschitz features once cells narrow fast enough ([Proposition 6.1](#S6.Thmtheorem1)), including widths of order $n^{-1/3}$ under part (b) and density-valued limits with total-variation consistency for sampling densities under part (c). Sublinear budgets can calibrate without localization, but then $Q_{n}$ approaches $\mathbb{P}_{n}$ in total variation ([Section 6.2](#S6.SS2)).

Two open questions stand out. First, [Theorem 3.5](#S3.Thmtheorem5) treats scalar intervals; whether exact Hilbert-ball coverage at every fixed level and local tilt, under a predictive-covariance bound, forces vanishing $n$-scaled loss is open. Second, unit harmonic weights ([2.1](#S2.E1)) govern undercoverage (slower power-law weights drive identity-update coverage to $100\%$, [Remark 5.7](#S5.Thmtheorem7)), leaving non-minorized schedules outside ([2.1](#S2.E1)) open.

## Acknowledgments

*Statement on AI use.* The author built and directed a virtual research lab using AI models from OpenAI, Anthropic, Google, Z.ai, and Moonshot AI. The agents contributed throughout the project. They explored ideas, reviewed the literature, developed and critiqued proofs and counterexamples, wrote code, checked calculations and figures, and formalized results in Lean. They also helped draft, edit, and typeset the paper. The author set the research direction, reviewed the full paper, and takes full responsibility for its integrity, originality, and correctness, including its results, arguments, references, and disclosures.

*Formal verification.* The formalization compiled with Lean 4.37.1. The standard Lean kernel and Nanoda independently checked the exported proofs. An axiom audit found no reliance on proof placeholders in the audited results.

The author received no funding for this work.

## Supplementary material

**Supplementary proofs and counterexamples**

The PDF gives proofs, finite-sample bounds, the four-point and single-level counterexamples, the refining-grid drift expansion, and the power-law step-weight analysis.

**Code, data, and formal proofs**

The reproducibility archive (Suarez, [2026a](#bib.suarez-archive)) contains the Lean proofs, verification records, and the code, data, and locked Pixi environment for reproducing the coverage calculations and [Figure 1](#S4.F1). The interactive Lean reader (Suarez, [2026b](#bib.suarez-reader)) uses the numbering of either edition to link each formalized result to its Lean statement.

## References

<a id="bib.bib1"></a>

Agnoletto, D., Rigon, T. and Dunson, D. B. (2026a). Martingale posteriors for flexible regression via recursive least squares. Preprint, arXiv:2611.14719v1. [doi:10.48550/arXiv.2611.14719](https://doi.org/10.48550/arXiv.2611.14719)

<a id="bib.bib2"></a>

Agnoletto, D., Rigon, T. and Dunson, D. B. (2026b). Nonparametric predictive inference for discrete data via Metropolis-adjusted Dirichlet sequences. *J. Amer. Statist. Assoc.* 1–14. Advance online publication. [doi:10.1080/01621459.2026.2662438](https://doi.org/10.1080/01621459.2026.2662438)

<a id="bib.bib3"></a>

Benveniste, A., Métivier, M. and Priouret, P. (1990). *Adaptive Algorithms and Stochastic Approximations*. *Applications of Mathematics* 22. Berlin, Heidelberg: Springer. [doi:10.1007/978-3-642-75894-2](https://doi.org/10.1007/978-3-642-75894-2)

<a id="bib.bib4"></a>

Berger, E. (1986). Asymptotic behaviour of a class of stochastic approximation procedures. *Probab. Theory Related Fields* **71** 517–552. [doi:10.1007/BF00699040](https://doi.org/10.1007/BF00699040)

<a id="bib.bib5"></a>

Berti, P., Pratelli, L. and Rigo, P. (2004). Limit theorems for a class of identically distributed random variables. *Ann. Probab.* **32** 2029–2052. [doi:10.1214/009117904000000676](https://doi.org/10.1214/009117904000000676)

<a id="bib.bib6"></a>

Berti, P., Pratelli, L. and Rigo, P. (2012). Limit theorems for empirical processes based on dependent data. *Electron. J. Probab.* **17** 1–18. [doi:10.1214/EJP.v17-1765](https://doi.org/10.1214/EJP.v17-1765)

<a id="bib.bib7"></a>

Berti, P., Pratelli, L. and Rigo, P. (2013). Exchangeable sequences driven by an absolutely continuous random measure. *Ann. Probab.* **41** 2090–2102. [doi:10.1214/12-AOP786](https://doi.org/10.1214/12-AOP786)

<a id="bib.bib8"></a>

Berti, P., Pratelli, L. and Rigo, P. (2021). A central limit theorem for predictive distributions. *Mathematics* **9** 3211. [doi:10.3390/math9243211](https://doi.org/10.3390/math9243211)

<a id="bib.bib9"></a>

Berti, P., Crimaldi, I., Pratelli, L. and Rigo, P. (2009). Rate of convergence of predictive distributions for dependent data. *Bernoulli* **15** 1351–1367. [doi:10.3150/09-BEJ191](https://doi.org/10.3150/09-BEJ191)

<a id="bib.bib10"></a>

Berti, P., Dreassi, E., Pratelli, L. and Rigo, P. (2021). A class of models for Bayesian predictive inference. *Bernoulli* **27** 702–726. [doi:10.3150/20-BEJ1255](https://doi.org/10.3150/20-BEJ1255)

<a id="bib.bib11"></a>

Berti, P., Dreassi, E., Leisen, F., Pratelli, L. and Rigo, P. (2023a). Bayesian predictive inference without a prior. *Statist. Sinica* **33** 2405–2429. [doi:10.5705/ss.202021.0238](https://doi.org/10.5705/ss.202021.0238)

<a id="bib.bib12"></a>

Berti, P., Dreassi, E., Leisen, F., Pratelli, L. and Rigo, P. (2023b). Kernel based Dirichlet sequences. *Bernoulli* **29** 1321–1342. [doi:10.3150/22-BEJ1500](https://doi.org/10.3150/22-BEJ1500)

<a id="bib.bib13"></a>

Bissiri, P. G. and Walker, S. G. (2025). Bayesian analysis with conditionally identically distributed sequences. *Electron. J. Stat.* **19** 1609–1632. [doi:10.1214/25-EJS2369](https://doi.org/10.1214/25-EJS2369)

<a id="bib.bib14"></a>

Blackwell, D. and MacQueen, J. B. (1973). Ferguson distributions via Pólya urn schemes. *Ann. Statist.* **1** 353–355. [doi:10.1214/aos/1176342372](https://doi.org/10.1214/aos/1176342372)

<a id="bib.bib15"></a>

Blyth, C. R. (1951). On minimax statistical decision procedures and their admissibility. *Ann. Math. Statist.* **22** 22–42. [doi:10.1214/aoms/1177729690](https://doi.org/10.1214/aoms/1177729690)

<a id="bib.bib16"></a>

Brown, L. D. (1966). On the admissibility of invariant estimators of one or more location parameters. *Ann. Math. Statist.* **37** 1087–1136. [doi:10.1214/aoms/1177699259](https://doi.org/10.1214/aoms/1177699259)

<a id="bib.bib17"></a>

Brown, L. D. and Fox, M. (1974). Admissibility in statistical problems involving a location or scale parameter. *Ann. Statist.* **2** 807–814. [doi:10.1214/aos/1176342768](https://doi.org/10.1214/aos/1176342768)

<a id="bib.bib18"></a>

Chung, K. L. (1954). On a stochastic approximation method. *Ann. Math. Statist.* **25** 463–483. [doi:10.1214/aoms/1177728716](https://doi.org/10.1214/aoms/1177728716)

<a id="bib.bib19"></a>

Devraj, A. M. and Meyn, S. P. (2017). Fastest convergence for Q-learning. Preprint, arXiv:1707.03770v2. [doi:10.48550/arXiv.1707.03770](https://doi.org/10.48550/arXiv.1707.03770)

<a id="bib.bib20"></a>

Dreassi, E., Leisen, F., Pratelli, L. and Rigo, P. (2027). Some cautionary tales about Bayesian predictive inference. *Statist. Probab. Lett.* **243** 111049. [doi:10.1016/j.spl.2026.111049](https://doi.org/10.1016/j.spl.2026.111049)

<a id="bib.bib21"></a>

Ferguson, T. S. (1973). A Bayesian analysis of some nonparametric problems. *Ann. Statist.* **1** 209–230. [doi:10.1214/aos/1176342360](https://doi.org/10.1214/aos/1176342360)

<a id="bib.bib22"></a>

Fong, E., Holmes, C. and Walker, S. G. (2023). Martingale posterior distributions. *J. R. Stat. Soc. Ser. B. Stat. Methodol.* **85** 1357–1391. [doi:10.1093/jrsssb/qkad005](https://doi.org/10.1093/jrsssb/qkad005)

<a id="bib.bib23"></a>

Fong, E. and Yiu, A. (2026a). Asymptotics for a class of parametric martingale posteriors. *Biometrika* **113**. Article asag007. [doi:10.1093/biomet/asag007](https://doi.org/10.1093/biomet/asag007)

<a id="bib.bib24"></a>

Fong, E. and Yiu, A. (2026b). Bayesian quantile estimation and regression with martingale posteriors. *J. R. Stat. Soc. Ser. B. Stat. Methodol.* **88** 1130–1159. [doi:10.1093/jrsssb/qkaf080](https://doi.org/10.1093/jrsssb/qkaf080)

<a id="bib.bib25"></a>

Fort, G. (2015). Central limit theorems for stochastic approximation with controlled Markov chain dynamics. *ESAIM Probab. Stat.* **19** 60–80. [doi:10.1051/ps/2014013](https://doi.org/10.1051/ps/2014013)

<a id="bib.bib26"></a>

Fortini, S. and Petrone, S. (2020). Quasi-Bayes properties of a procedure for sequential learning in mixture models. *J. R. Stat. Soc. Ser. B. Stat. Methodol.* **82** 1087–1114. [doi:10.1111/rssb.12385](https://doi.org/10.1111/rssb.12385)

<a id="bib.bib27"></a>

Fortini, S., Petrone, S. and Sariev, H. (2021). Predictive constructions based on measure-valued Pólya urn processes. *Mathematics* **9** 2845. [doi:10.3390/math9222845](https://doi.org/10.3390/math9222845)

<a id="bib.bib28"></a>

Fortini, S. and Petrone, S. (2023). Prediction-based uncertainty quantification for exchangeable sequences. *Philos. Trans. Roy. Soc. A* **381** 20220142. [doi:10.1098/rsta.2022.0142](https://doi.org/10.1098/rsta.2022.0142)

<a id="bib.bib29"></a>

Fortini, S. and Petrone, S. (2025). Exchangeability, prediction and predictive modeling in Bayesian statistics. *Statist. Sci.* **40** 40–67. [doi:10.1214/24-STS965](https://doi.org/10.1214/24-STS965)

<a id="bib.bib30"></a>

Fortini, S., Ng, K., Petrone, S., Rousseau, J. and Wei, S. (2026a). Uncertainty decomposition for Bayes-filtered transformers via Bayesian predictive inference. Preprint, arXiv:2602.04596v2. [doi:10.48550/arXiv.2602.04596](https://doi.org/10.48550/arXiv.2602.04596)

<a id="bib.bib31"></a>

Fortini, S., Petrone, S., Battiston, M. and Cappello, L. (2026b). Doob and Bernstein–von Mises theorems in predictive inference. Conference presentation, Fifth Italian Meeting on Probability and Mathematical Statistics, Palermo, 12 June. [https://easychair.org/smart-slide/slide/H5ps](https://easychair.org/smart-slide/slide/H5ps)

<a id="bib.bib32"></a>

Gladyshev, E. G. (1965). On stochastic approximation. *Teor. Veroyatn. Primen.* **10** 297–300. In Russian. [https://www.mathnet.ru/eng/tvp523](https://www.mathnet.ru/eng/tvp523)

<a id="bib.bib33"></a>

Hahn, P. R., Martin, R. and Walker, S. G. (2018). On recursive Bayesian predictive distributions. *J. Amer. Statist. Assoc.* **113** 1085–1093. [doi:10.1080/01621459.2017.1304219](https://doi.org/10.1080/01621459.2017.1304219)

<a id="bib.bib34"></a>

Hilbert, T., Christensen, D., Svardal, T., Rønneberg, L. and Stoltenberg, E. A. (2026). Posterior uncertainty for kernel density estimates via predictive inference. Preprint, arXiv:2607.03927v2. [doi:10.48550/arXiv.2607.03927](https://doi.org/10.48550/arXiv.2607.03927)

<a id="bib.bib35"></a>

Holmes, C. C. and Walker, S. G. (2023). Statistical inference with exchangeability and martingales. *Philos. Trans. Roy. Soc. A* **381** 20220143. [doi:10.1098/rsta.2022.0143](https://doi.org/10.1098/rsta.2022.0143)

<a id="bib.bib36"></a>

Joshi, V. M. (1969). Admissibility of the usual confidence sets for the mean of a univariate or bivariate normal population. *Ann. Math. Statist.* **40** 1042–1067. [doi:10.1214/aoms/1177697608](https://doi.org/10.1214/aoms/1177697608)

<a id="bib.bib37"></a>

Kallenberg, O. (1988). Spreading and predictable sampling in exchangeable sequences and processes. *Ann. Probab.* **16** 508–534. [doi:10.1214/aop/1176991771](https://doi.org/10.1214/aop/1176991771)

<a id="bib.bib38"></a>

Letac, G. and Piccioni, M. (2018). Dirichlet curves, convex order and Cauchy distribution. *Bernoulli* **24** 1–29. [doi:10.3150/15-BEJ765](https://doi.org/10.3150/15-BEJ765)

<a id="bib.bib39"></a>

Lo, A. Y. (1983). Weak convergence for Dirichlet processes. *Sankhyā Ser. A* **45** 105–111. [https://www.jstor.org/stable/25050418](https://www.jstor.org/stable/25050418)

<a id="bib.bib40"></a>

Lo, A. Y. (1987). A large sample study of the Bayesian bootstrap. *Ann. Statist.* **15** 360–375. [doi:10.1214/aos/1176350271](https://doi.org/10.1214/aos/1176350271)

<a id="bib.bib41"></a>

Pemantle, R. (1990). A time-dependent version of Pólya’s urn. *J. Theoret. Probab.* **3** 627–637. [doi:10.1007/BF01046101](https://doi.org/10.1007/BF01046101)

<a id="bib.bib42"></a>

Ray, K. and van der Vaart, A. (2021). On the Bernstein–von Mises theorem for the Dirichlet process. *Electron. J. Stat.* **15** 2224–2246. [doi:10.1214/21-EJS1821](https://doi.org/10.1214/21-EJS1821)

<a id="bib.bib43"></a>

Robbins, H. and Siegmund, D. (1971). A convergence theorem for non negative almost supermartingales and some applications. In *Optimizing Methods in Statistics* (J. S. Rustagi, ed.) 233–257. Academic Press. [doi:10.1016/B978-0-12-604550-5.50015-8](https://doi.org/10.1016/B978-0-12-604550-5.50015-8)

<a id="bib.bib44"></a>

Rubin, D. B. (1981). The Bayesian bootstrap. *Ann. Statist.* **9** 130–134. [doi:10.1214/aos/1176345338](https://doi.org/10.1214/aos/1176345338)

<a id="bib.bib45"></a>

Sethuraman, J. (1994). A constructive definition of Dirichlet priors. *Statist. Sinica* **4** 639–650. [https://www.jstor.org/stable/24305538](https://www.jstor.org/stable/24305538)

<a id="bib.bib46"></a>

Sriperumbudur, B. K., Gretton, A., Fukumizu, K., Schölkopf, B. and Lanckriet, G. R. G. (2010). Hilbert space embeddings and metrics on probability measures. *J. Mach. Learn. Res.* **11** 1517–1561. [https://www.jmlr.org/papers/v11/sriperumbudur10a.html](https://www.jmlr.org/papers/v11/sriperumbudur10a.html)

<a id="bib.suarez-archive"></a>

Suarez, A. J. (2026a). Reproducibility archive for “Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing”. GitHub release v1.0.0. [https://github.com/ajsuarez-research/covariance-loss/releases/tag/v1.0.0](https://github.com/ajsuarez-research/covariance-loss/releases/tag/v1.0.0)

<a id="bib.suarez-reader"></a>

Suarez, A. J. (2026b). Interactive Lean reader for “Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing”. Version 1.0.0. [https://research.ajsuarez.com/covariance-loss/v1.0.0/reader/](https://research.ajsuarez.com/covariance-loss/v1.0.0/reader/)

<a id="bib.bib47"></a>

Suarez, A. J. (2026c). Supplement to “Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing”.

<a id="bib.bib48"></a>

van der Vaart, A. W. (1998). *Asymptotic Statistics*. *Cambridge Series in Statistical and Probabilistic Mathematics* 3. Cambridge: Cambridge University Press. [doi:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

<a id="bib.bib49"></a>

Wang, H., Fong, E. and Frazier, D. T. (2026). Bagged martingale posteriors: calibrated uncertainty quantification for predictive resampling. Preprint, arXiv:2609.30622. [doi:10.48550/arXiv.2609.30622](https://doi.org/10.48550/arXiv.2609.30622)

## Statement and Edition Cross-Reference Index

Permanent statement IDs link directly to the versioned interactive Lean reader; edition cells link directly to the corresponding neutral PDF page.

| ID | Status | Complete preprint | Main paper | Supplement |
| --- | --- | --- | --- | --- |
| [CL-001](v1.0.0/reader/#lean-CL-001) | Verified | [— (p. 1)](reading.pdf#page=1) | [— (p. 1)](article.pdf#page=1) | — |
| [CL-002](v1.0.0/reader/#lean-CL-002) | Verified | [Section 1 (p. 3)](reading.pdf#page=3) | [Section 1 (p. 1)](article.pdf#page=1) | — |
| [CL-003](v1.0.0/reader/#lean-CL-003) | Assumption | [Section 2 (p. 4)](reading.pdf#page=4) | [Section 2 (p. 3)](article.pdf#page=3) | — |
| [CL-004](v1.0.0/reader/#lean-CL-004) | Verified | [display (2.1) (p. 4)](reading.pdf#page=4) | [display (2.1) (p. 3)](article.pdf#page=3) | — |
| [CL-005](v1.0.0/reader/#lean-CL-005) | Verified | [display (2.2) (p. 5)](reading.pdf#page=5) | [display (2.2) (p. 3)](article.pdf#page=3) | — |
| [CL-006](v1.0.0/reader/#lean-CL-006) | Verified | [display (2.3) (p. 5)](reading.pdf#page=5) | [display (2.3) (p. 4)](article.pdf#page=4) | — |
| [CL-007](v1.0.0/reader/#lean-CL-007) | Verified | [Section 2.2 (p. 5)](reading.pdf#page=5) | [Section 2.2 (p. 4)](article.pdf#page=4) | — |
| [CL-008](v1.0.0/reader/#lean-CL-008) | Verified | [display (2.4) (p. 5)](reading.pdf#page=5) | [display (2.4) (p. 4)](article.pdf#page=4) | — |
| [CL-009](v1.0.0/reader/#lean-CL-009) | Verified | [display (2.5) (p. 5)](reading.pdf#page=5) | [display (2.5) (p. 4)](article.pdf#page=4) | — |
| [CL-010](v1.0.0/reader/#lean-CL-010) | Verified | [display (2.6) (p. 5)](reading.pdf#page=5) | [display (2.6) (p. 4)](article.pdf#page=4) | — |
| [CL-011](v1.0.0/reader/#lean-CL-011) | Verified | [display (2.7) (p. 6)](reading.pdf#page=6) | [display (2.7) (p. 4)](article.pdf#page=4) | — |
| [CL-012](v1.0.0/reader/#lean-CL-012) | Verified | [Section 3 (p. 6)](reading.pdf#page=6) | [Section 3 (p. 5)](article.pdf#page=5) | — |
| [CL-013](v1.0.0/reader/#lean-CL-013) | Verified | [Section 3.1 (p. 6)](reading.pdf#page=6) | [Section 3.1 (p. 5)](article.pdf#page=5) | — |
| [CL-014](v1.0.0/reader/#lean-CL-014) | Verified | [display (3.1) (p. 6)](reading.pdf#page=6) | [display (3.1) (p. 5)](article.pdf#page=5) | — |
| [CL-015](v1.0.0/reader/#lean-CL-015) | Verified | [display (3.2) (p. 6)](reading.pdf#page=6) | [display (3.2) (p. 5)](article.pdf#page=5) | — |
| [CL-016](v1.0.0/reader/#lean-CL-016) | Verified | [Theorem 3.1 (p. 6)](reading.pdf#page=6) | [Theorem 3.1 (p. 5)](article.pdf#page=5) | — |
| [CL-017](v1.0.0/reader/#lean-CL-017) | Verified | [display (3.3) (p. 7)](reading.pdf#page=7) | [display (3.3) (p. 5)](article.pdf#page=5) | — |
| [CL-018](v1.0.0/reader/#lean-CL-018) | Verified | [display (3.4) (p. 7)](reading.pdf#page=7) | [display (3.4) (p. 5)](article.pdf#page=5) | — |
| [CL-019](v1.0.0/reader/#lean-CL-019) | Verified | [display (3.5) (p. 7)](reading.pdf#page=7) | [display (3.5) (p. 5)](article.pdf#page=5) | — |
| [CL-020](v1.0.0/reader/#lean-CL-020) | Verified | [Section 3.2 (p. 7)](reading.pdf#page=7) | [Section 3.2 (p. 6)](article.pdf#page=6) | — |
| [CL-021](v1.0.0/reader/#lean-CL-021) | Verified | [Lemma 3.2 (p. 7)](reading.pdf#page=7) | [Lemma 3.2 (p. 6)](article.pdf#page=6) | — |
| [CL-022](v1.0.0/reader/#lean-CL-022) | Verified | [display (3.6) (p. 8)](reading.pdf#page=8) | [display (3.6) (p. 6)](article.pdf#page=6) | — |
| [CL-023](v1.0.0/reader/#lean-CL-023) | Verified | [Theorem 3.3 (p. 8)](reading.pdf#page=8) | [Theorem 3.3 (p. 6)](article.pdf#page=6) | — |
| [CL-023-a](v1.0.0/reader/#lean-CL-023-a) | Covered | [Theorem 3.3(a) (p. 8)](reading.pdf#page=8) | [Theorem 3.3(a) (p. 6)](article.pdf#page=6) | — |
| [CL-023-b](v1.0.0/reader/#lean-CL-023-b) | Covered | [Theorem 3.3(b) (p. 8)](reading.pdf#page=8) | [Theorem 3.3(b) (p. 7)](article.pdf#page=7) | — |
| [CL-024](v1.0.0/reader/#lean-CL-024) | Assumption | [display (3.7) (p. 8)](reading.pdf#page=8) | [display (3.7) (p. 6)](article.pdf#page=6) | — |
| [CL-025](v1.0.0/reader/#lean-CL-025) | Verified | [display (3.8) (p. 8)](reading.pdf#page=8) | [display (3.8) (p. 7)](article.pdf#page=7) | — |
| [CL-026](v1.0.0/reader/#lean-CL-026) | Verified | [Section 3.3 (p. 8)](reading.pdf#page=8) | [Section 3.3 (p. 7)](article.pdf#page=7) | — |
| [CL-027](v1.0.0/reader/#lean-CL-027) | Verified | [display (3.9) (p. 8)](reading.pdf#page=8) | [display (3.9) (p. 7)](article.pdf#page=7) | — |
| [CL-028](v1.0.0/reader/#lean-CL-028) | Verified | [display (3.10) (p. 9)](reading.pdf#page=9) | [display (3.10) (p. 7)](article.pdf#page=7) | — |
| [CL-029](v1.0.0/reader/#lean-CL-029) | Verified | [Lemma 3.4 (p. 9)](reading.pdf#page=9) | [Lemma 3.4 (p. 7)](article.pdf#page=7) | — |
| [CL-030](v1.0.0/reader/#lean-CL-030) | Verified | [Theorem 3.5 (p. 10)](reading.pdf#page=10) | [Theorem 3.5 (p. 8)](article.pdf#page=8) | — |
| [CL-030-a](v1.0.0/reader/#lean-CL-030-a) | Covered | [Theorem 3.5(a) (p. 10)](reading.pdf#page=10) | [Theorem 3.5(a) (p. 8)](article.pdf#page=8) | — |
| [CL-030-ai](v1.0.0/reader/#lean-CL-030-ai) | Covered | [Theorem 3.5(a)(i) (p. 10)](reading.pdf#page=10) | [Theorem 3.5(a)(i) (p. 8)](article.pdf#page=8) | — |
| [CL-030-aii](v1.0.0/reader/#lean-CL-030-aii) | Covered | [Theorem 3.5(a)(ii) (p. 10)](reading.pdf#page=10) | [Theorem 3.5(a)(ii) (p. 8)](article.pdf#page=8) | — |
| [CL-030-aiii](v1.0.0/reader/#lean-CL-030-aiii) | Covered | [Theorem 3.5(a)(iii) (p. 10)](reading.pdf#page=10) | [Theorem 3.5(a)(iii) (p. 8)](article.pdf#page=8) | — |
| [CL-030-b](v1.0.0/reader/#lean-CL-030-b) | Covered | [Theorem 3.5(b) (p. 10)](reading.pdf#page=10) | [Theorem 3.5(b) (p. 9)](article.pdf#page=9) | — |
| [CL-030-biv](v1.0.0/reader/#lean-CL-030-biv) | Covered | [Theorem 3.5(b)(iv) (p. 10)](reading.pdf#page=10) | [Theorem 3.5(b)(iv) (p. 8)](article.pdf#page=8) | — |
| [CL-031](v1.0.0/reader/#lean-CL-031) | Assumption | [display (3.11) (p. 10)](reading.pdf#page=10) | [display (3.11) (p. 8)](article.pdf#page=8) | — |
| [CL-032](v1.0.0/reader/#lean-CL-032) | Assumption | [display (3.12) (p. 10)](reading.pdf#page=10) | [display (3.12) (p. 9)](article.pdf#page=9) | — |
| [CL-033](v1.0.0/reader/#lean-CL-033) | Verified | [display (3.13) (p. 10)](reading.pdf#page=10) | [display (3.13) (p. 9)](article.pdf#page=9) | — |
| [CL-034](v1.0.0/reader/#lean-CL-034) | Verified | [Section 3.4 (p. 11)](reading.pdf#page=11) | [Section 3.4 (p. 9)](article.pdf#page=9) | — |
| [CL-035](v1.0.0/reader/#lean-CL-035) | Verified | [Proposition 3.6 (p. 11)](reading.pdf#page=11) | [Proposition 3.6 (p. 9)](article.pdf#page=9) | — |
| [CL-036](v1.0.0/reader/#lean-CL-036) | Verified | [Proposition 3.7 (p. 11)](reading.pdf#page=11) | [Proposition 3.7 (p. 10)](article.pdf#page=10) | — |
| [CL-037](v1.0.0/reader/#lean-CL-037) | Verified | [display (3.14) (p. 11)](reading.pdf#page=11) | [display (3.14) (p. 10)](article.pdf#page=10) | — |
| [CL-038](v1.0.0/reader/#lean-CL-038) | Verified | [Section 4 (p. 12)](reading.pdf#page=12) | [Section 4 (p. 10)](article.pdf#page=10) | — |
| [CL-039](v1.0.0/reader/#lean-CL-039) | Verified | [Section 4.1 (p. 12)](reading.pdf#page=12) | [Section 4.1 (p. 10)](article.pdf#page=10) | — |
| [CL-040](v1.0.0/reader/#lean-CL-040) | Verified | [Theorem 4.1 (p. 12)](reading.pdf#page=12) | [Theorem 4.1 (p. 11)](article.pdf#page=11) | — |
| [CL-040-a](v1.0.0/reader/#lean-CL-040-a) | Covered | [Theorem 4.1(a) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(a) (p. 11)](article.pdf#page=11) | — |
| [CL-040-ai](v1.0.0/reader/#lean-CL-040-ai) | Covered | [Theorem 4.1(a)(i) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(a)(i) (p. 11)](article.pdf#page=11) | — |
| [CL-040-aii](v1.0.0/reader/#lean-CL-040-aii) | Covered | [Theorem 4.1(a)(ii) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(a)(ii) (p. 11)](article.pdf#page=11) | — |
| [CL-040-aiii](v1.0.0/reader/#lean-CL-040-aiii) | Covered | [Theorem 4.1(a)(iii) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(a)(iii) (p. 11)](article.pdf#page=11) | — |
| [CL-040-aiv](v1.0.0/reader/#lean-CL-040-aiv) | Covered | [Theorem 4.1(a)(iv) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(a)(iv) (p. 11)](article.pdf#page=11) | — |
| [CL-040-b](v1.0.0/reader/#lean-CL-040-b) | Covered | [Theorem 4.1(b) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(b) (p. 11)](article.pdf#page=11) | — |
| [CL-040-bi](v1.0.0/reader/#lean-CL-040-bi) | Covered | [Theorem 4.1(b)(i) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(b)(i) (p. 11)](article.pdf#page=11) | — |
| [CL-040-bii](v1.0.0/reader/#lean-CL-040-bii) | Covered | [Theorem 4.1(b)(ii) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(b)(ii) (p. 11)](article.pdf#page=11) | — |
| [CL-040-biii](v1.0.0/reader/#lean-CL-040-biii) | Covered | [Theorem 4.1(b)(iii) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(b)(iii) (p. 12)](article.pdf#page=12) | — |
| [CL-040-biv](v1.0.0/reader/#lean-CL-040-biv) | Covered | [Theorem 4.1(b)(iv) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(b)(iv) (p. 12)](article.pdf#page=12) | — |
| [CL-040-c](v1.0.0/reader/#lean-CL-040-c) | Covered | [Theorem 4.1(c) (p. 12)](reading.pdf#page=12) | [Theorem 4.1(c) (p. 11)](article.pdf#page=11) | — |
| [CL-041](v1.0.0/reader/#lean-CL-041) | Verified | [Remark 4.2 (p. 13)](reading.pdf#page=13) | [Remark 4.2 (p. 12)](article.pdf#page=12) | — |
| [CL-042](v1.0.0/reader/#lean-CL-042) | Verified | [Section 4.2 (p. 13)](reading.pdf#page=13) | [Section 4.2 (p. 12)](article.pdf#page=12) | — |
| [CL-043](v1.0.0/reader/#lean-CL-043) | Verified | [display (4.1) (p. 13)](reading.pdf#page=13) | [display (4.1) (p. 12)](article.pdf#page=12) | — |
| [CL-044](v1.0.0/reader/#lean-CL-044) | Verified | [display (4.2) (p. 13)](reading.pdf#page=13) | [display (4.2) (p. 12)](article.pdf#page=12) | — |
| [CL-045](v1.0.0/reader/#lean-CL-045) | Verified | [display (4.3) (p. 14)](reading.pdf#page=14) | [display (4.3) (p. 12)](article.pdf#page=12) | — |
| [CL-046](v1.0.0/reader/#lean-CL-046) | Verified | [Proposition 4.3 (p. 14)](reading.pdf#page=14) | [Proposition 4.3 (p. 12)](article.pdf#page=12) | — |
| [CL-047](v1.0.0/reader/#lean-CL-047) | Verified | [display (4.4) (p. 14)](reading.pdf#page=14) | [display (4.4) (p. 12)](article.pdf#page=12) | — |
| [CL-048](v1.0.0/reader/#lean-CL-048) | Verified | [display (4.5) (p. 14)](reading.pdf#page=14) | [display (4.5) (p. 13)](article.pdf#page=13) | — |
| [CL-049](v1.0.0/reader/#lean-CL-049) | Verified | [display (4.6) (p. 14)](reading.pdf#page=14) | [display (4.6) (p. 13)](article.pdf#page=13) | — |
| [CL-050](v1.0.0/reader/#lean-CL-050) | Verified | [Figure 1 (p. 15)](reading.pdf#page=15) | [Figure 1 (p. 14)](article.pdf#page=14) | — |
| [CL-051](v1.0.0/reader/#lean-CL-051) | Verified | [Section 5 (p. 16)](reading.pdf#page=16) | [Section 5 (p. 13)](article.pdf#page=13) | — |
| [CL-052](v1.0.0/reader/#lean-CL-052) | Verified | [Corollary 5.1 (p. 16)](reading.pdf#page=16) | [Corollary 5.1 (p. 13)](article.pdf#page=13) | — |
| [CL-053](v1.0.0/reader/#lean-CL-053) | Verified | [Theorem 5.2 (p. 16)](reading.pdf#page=16) | [Theorem 5.2 (p. 13)](article.pdf#page=13) | — |
| [CL-054](v1.0.0/reader/#lean-CL-054) | Verified | [display (5.1) (p. 16)](reading.pdf#page=16) | [display (5.1) (p. 13)](article.pdf#page=13) | — |
| [CL-055](v1.0.0/reader/#lean-CL-055) | Verified | [display (5.2) (p. 16)](reading.pdf#page=16) | [display (5.2) (p. 15)](article.pdf#page=15) | — |
| [CL-056](v1.0.0/reader/#lean-CL-056) | Verified | [Corollary 5.3 (p. 17)](reading.pdf#page=17) | [Corollary 5.3 (p. 15)](article.pdf#page=15) | — |
| [CL-057](v1.0.0/reader/#lean-CL-057) | Verified | [display (5.3) (p. 17)](reading.pdf#page=17) | [display (5.3) (p. 15)](article.pdf#page=15) | — |
| [CL-058](v1.0.0/reader/#lean-CL-058) | Verified | [display (5.4) (p. 17)](reading.pdf#page=17) | [display (5.4) (p. 15)](article.pdf#page=15) | — |
| [CL-059](v1.0.0/reader/#lean-CL-059) | Verified | [display (5.5) (p. 17)](reading.pdf#page=17) | [display (5.5) (p. 15)](article.pdf#page=15) | — |
| [CL-060](v1.0.0/reader/#lean-CL-060) | Verified | [Corollary 5.4 (p. 17)](reading.pdf#page=17) | [Corollary 5.4 (p. 15)](article.pdf#page=15) | — |
| [CL-061](v1.0.0/reader/#lean-CL-061) | Verified | [display (5.6) (p. 17)](reading.pdf#page=17) | [display (5.6) (p. 15)](article.pdf#page=15) | — |
| [CL-062](v1.0.0/reader/#lean-CL-062) | Verified | [Theorem 5.5 (p. 17)](reading.pdf#page=17) | [Theorem 5.5 (p. 16)](article.pdf#page=16) | — |
| [CL-063](v1.0.0/reader/#lean-CL-063) | Verified | [display (5.7) (p. 17)](reading.pdf#page=17) | [display (5.7) (p. 16)](article.pdf#page=16) | — |
| [CL-064](v1.0.0/reader/#lean-CL-064) | Verified | [Lemma 5.6 (p. 18)](reading.pdf#page=18) | [Lemma 5.6 (p. 16)](article.pdf#page=16) | — |
| [CL-065](v1.0.0/reader/#lean-CL-065) | Assumption | [display (5.8) (p. 18)](reading.pdf#page=18) | [display (5.8) (p. 16)](article.pdf#page=16) | — |
| [CL-066](v1.0.0/reader/#lean-CL-066) | Verified | [display (5.9) (p. 18)](reading.pdf#page=18) | [display (5.9) (p. 16)](article.pdf#page=16) | — |
| [CL-067](v1.0.0/reader/#lean-CL-067) | Verified | [display (5.10) (p. 18)](reading.pdf#page=18) | [display (5.10) (p. 16)](article.pdf#page=16) | — |
| [CL-068](v1.0.0/reader/#lean-CL-068) | Verified | [display (5.11) (p. 18)](reading.pdf#page=18) | [display (5.11) (p. 17)](article.pdf#page=17) | — |
| [CL-069](v1.0.0/reader/#lean-CL-069) | Verified | [Remark 5.7 (p. 19)](reading.pdf#page=19) | [Remark 5.7 (p. 17)](article.pdf#page=17) | — |
| [CL-070](v1.0.0/reader/#lean-CL-070) | Verified | [Section 6 (p. 19)](reading.pdf#page=19) | [Section 6 (p. 18)](article.pdf#page=18) | — |
| [CL-071](v1.0.0/reader/#lean-CL-071) | Verified | [Section 6.1 (p. 19)](reading.pdf#page=19) | [Section 6.1 (p. 18)](article.pdf#page=18) | — |
| [CL-072](v1.0.0/reader/#lean-CL-072) | Verified | [display (6.1) (p. 19)](reading.pdf#page=19) | [display (6.1) (p. 18)](article.pdf#page=18) | — |
| [CL-073](v1.0.0/reader/#lean-CL-073) | Verified | [display (6.2) (p. 20)](reading.pdf#page=20) | [display (6.2) (p. 18)](article.pdf#page=18) | — |
| [CL-074](v1.0.0/reader/#lean-CL-074) | Verified | [Proposition 6.1 (p. 20)](reading.pdf#page=20) | [Proposition 6.1 (p. 18)](article.pdf#page=18) | — |
| [CL-074-a](v1.0.0/reader/#lean-CL-074-a) | Covered | [Proposition 6.1(a) (p. 20)](reading.pdf#page=20) | [Proposition 6.1(a) (p. 18)](article.pdf#page=18) | — |
| [CL-074-b](v1.0.0/reader/#lean-CL-074-b) | Covered | [Proposition 6.1(b) (p. 20)](reading.pdf#page=20) | [Proposition 6.1(b) (p. 18)](article.pdf#page=18) | — |
| [CL-074-c](v1.0.0/reader/#lean-CL-074-c) | Covered | [Proposition 6.1(c) (p. 20)](reading.pdf#page=20) | [Proposition 6.1(c) (p. 18)](article.pdf#page=18) | — |
| [CL-075](v1.0.0/reader/#lean-CL-075) | Verified | [Section 6.2 (p. 21)](reading.pdf#page=21) | [Section 6.2 (p. 19)](article.pdf#page=19) | — |
| [CL-076](v1.0.0/reader/#lean-CL-076) | Assumption | [display (6.3) (p. 21)](reading.pdf#page=21) | [display (6.3) (p. 19)](article.pdf#page=19) | — |
| [CL-077](v1.0.0/reader/#lean-CL-077) | Verified | [Proposition 6.2 (p. 21)](reading.pdf#page=21) | [Proposition 6.2 (p. 19)](article.pdf#page=19) | — |
| [CL-078](v1.0.0/reader/#lean-CL-078) | Verified | [display (6.4) (p. 21)](reading.pdf#page=21) | [display (6.4) (p. 19)](article.pdf#page=19) | — |
| [CL-079](v1.0.0/reader/#lean-CL-079) | Assumption | [display (6.5) (p. 21)](reading.pdf#page=21) | [display (6.5) (p. 20)](article.pdf#page=20) | — |
| [CL-080](v1.0.0/reader/#lean-CL-080) | Verified | [Theorem 6.3 (p. 21)](reading.pdf#page=21) | [Theorem 6.3 (p. 20)](article.pdf#page=20) | — |
| [CL-081](v1.0.0/reader/#lean-CL-081) | Verified | [display (6.6) (p. 21)](reading.pdf#page=21) | [display (6.6) (p. 20)](article.pdf#page=20) | — |
| [CL-082](v1.0.0/reader/#lean-CL-082) | Verified | [Section 6.3 (p. 22)](reading.pdf#page=22) | [Section 6.3 (p. 20)](article.pdf#page=20) | — |
| [CL-083](v1.0.0/reader/#lean-CL-083) | Verified | [Section 7 (p. 23)](reading.pdf#page=23) | [Section 7 (p. 21)](article.pdf#page=21) | — |
| [CL-P001](v1.0.0/reader/#lean-CL-P001) | Excluded | [Section 7 (p. 23)](reading.pdf#page=23) | [Section 7 (p. 22)](article.pdf#page=22) | — |
