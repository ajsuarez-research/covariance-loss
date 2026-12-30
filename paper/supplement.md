# Supplement to “Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing”

- **Author:** Adam J. Suarez
- **Date:** December 2026
- **Version:** `v1.0.0`
- **Edition:** Supplement (87 pp.) — [Supplement PDF](supplement.pdf) · [Main + supplement TeX](main-supplement-tex.zip) · [Interactive Lean reader](v1.0.0/reader/) · [Lean verification](verification/) · [Paper overview](./)
- **Other editions:** [Complete preprint PDF](reading.pdf) (108 pp.) · [Complete preprint Markdown](paper.md) · [Preprint TeX](preprint-tex.zip) · [Main paper PDF](article.pdf) (25 pp.) · [Main paper Markdown](main.md)
- **Terms:** Manuscript © 2026 Adam J. Suarez (Supplement, v1.0.0) ([Paper terms](LICENSE-PAPER.txt) — personal study/research read & download; excluded from software license) · Lean formalization & reader software: [Apache 2.0](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md) · [Licenses overview](LICENSES.md)

> Full-text UTF-8 Markdown edition with LaTeX mathematics (`$...$` / `$$...$$`). Formalized statements carry permanent IDs linked to the versioned Lean reader.

This supplement supplies the proofs, counterexample constructions, and auxiliary results for *Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing*, using the model and credible-set definitions (main paper, Section 2). Throughout, we separate simulated continuation from observed sampling. First, for each fixed history $x_{1:n}$, we couple the continuation from $Q_{n}(x_{1:n})$ with a single draw $\widetilde{Q}_{\infty,n}\sim\operatorname{DP}\{(a+n)Q_{n}\}$ satisfying $n\,\mathsf{E}_{n}^{*}\|\Theta_{\infty}-\widetilde{Q}_{\infty,n}\Phi\|^{2}=\Omega_{n}$, characterize when $\mathcal{L}_{n}^{*}\{n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)\}$ converges to $N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ in probability, prove the refining-grid smooth-density centering theorem and sharp $\gamma=1/4$ bias expansion, and complete the local coverage converse alongside the four-point partition criterion and single-level stopped-urn counterexample. Second, under independent sampling $P^{\infty}$, we establish the finite-interior window-contiguity characterization and countable counterexamples, track tangent covariances, within-cell smoothing, and critical spectral collapse under persistent smoothing, and derive calibration, power-law step-weight overcoverage, copula minorization, and finite-sample coverage bounds under waning smoothing budgets and finite simulation horizons.

## Supplement reading guide

In the appendices, we call any probability law, $\mathsf{S}$, on the observed sequence $(X_{1},X_{2},\ldots)$ an *external law*; when the observations are independent draws from a probability distribution $P$ on $E$, the external law is $P^{\infty}$, with expectation $E_{P}$ and empirical distribution $\mathbb{P}_{n}$. Under the continuation law $\mathsf{P}_{n,x_{1:n}}^{*}$, with expectation $\mathsf{E}_{n}^{*}$ and conditional law $\mathcal{L}_{n}^{*}$, the prefix is fixed at $X_{1:n}=x_{1:n}$, and for each $i\geq n$ we draw $X_{i+1}\sim Q_{i}$ and update $Q_{i+1}$ by Equation (2.1) of the main paper. Quantities such as $\Omega_{n}$ and $\mathcal{L}_{n}^{*}\{n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)\}$ are evaluated under $\mathsf{P}_{n,x_{1:n}}^{*}$ at a fixed history $x_{1:n}$ before substituting the random sample $X_{1:n}$ ([Table 1](#Sx1.T1)).

[Sections A.1](#A1.SS1) to [A.9](#A1.SS9) construct the Polish posterior limit $Q_{\infty}=\mathcal{T}$, prove the fixed-history covariance identity and $\operatorname{DP}\{(a+n)Q_{n}\}$ path coupling (Theorem 3.1 of the main paper), establish the relative-horizon occupation and conditional Gaussian equivalences (Lemma 3.2 of the main paper), prove empirical centering, auxiliary Hellinger bounds, and quantile transfer (Theorem 3.3 of the main paper), analyze finite-horizon truncation and $\operatorname{DP}\{(a+N)Q_{N}\}$ completion, prove refining-grid calibration and sharp $\gamma=1/4$ drift expansion (Proposition 6.1 of the main paper), and prove the scalar local coverage converse (Theorem 3.5 of the main paper) alongside the four-point and stopped-urn counterexamples (Proposition 3.6 of the main paper and Proposition 3.7 of the main paper). Given those results, [Appendices B](#A2), [C](#A3) and [D](#A4) can be read in any order. The first table below lists where each formal statement of the main paper is proved.

| Main-paper reference | Where proved |
| --- | --- |
| Polish posterior limit $Q_{\infty}=\mathcal{T}$ and barycenter $\mathsf{E}_{n}^{*}Q_{\infty}=Q_{n}$ (Equation (2.3) of the main paper) | Measurability of $\mathcal{T}$, Polish tightness, and square-integrable feature identification in [Section A.1](#A1.SS1) ([Lemma A.1](#A1.Thmtheorem1)). |
| Exact covariance identity (Equation (3.4) of the main paper), Theorem 3.1 of the main paper, and transport bounds (Equation (3.5) of the main paper) | Telescoping covariance identity, reverse-martingale path coupling, and transport bounds in [Section A.2](#A1.SS2); finite horizon $N\geq n$, panel C sums for Figure 1 of the main paper, and $\operatorname{DP}\{(a+N)Q_{N}\}$ completion in [Section A.6](#A1.SS6). |
| Lemma 3.2 of the main paper and Theorem 3.3 of the main paper | Occupation and $\mathsf{W}_{2,\mathcal{H}}$ Gaussian equivalences in [Section A.4](#A1.SS4); telescoping drift, Hellinger test, and quantile transfer in [Section A.5](#A1.SS5). |
| Lemma 3.4 of the main paper, Theorem 3.5 of the main paper, Proposition 3.6 of the main paper, and Proposition 3.7 of the main paper | Tangent inequality proved in the main text; local transfer, Bayesian-bootstrap $\mathsf{W}_{2}$ equivalence, and variance ceiling in [Section A.8](#A1.SS8); four-point family, fixed-partition criterion, and repeat-started Brownian exit rule in [Section A.9](#A1.SS9). |
| Theorem 4.1 of the main paper, Remark 4.2 of the main paper, and Proposition 4.3 of the main paper | Window contiguity, four-way equivalence, and binary tightness check ([Proposition B.3](#A2.Thmtheorem3)) in [Section B.1](#A2.SS1); general null-trigger factorization ([Proposition B.4](#A2.Thmtheorem4)) in [Section B.2](#A2.SS2); Polish repeat trigger, $\mathbb{N}_{0}$ noncontiguity, and countable collapse ([Propositions B.5](#A2.Thmtheorem5) to [B.7](#A2.Thmtheorem7)) in [Section B.3](#A2.SS3). |
| Corollary 5.1 of the main paper, Theorem 5.2 of the main paper, Corollaries 5.3–5.4 of the main paper, and Theorem 5.5 of the main paper | Corollary 5.1 of the main paper proved in the main text; tangent recursions, Lyapunov comparison, ellipsoid and Euclidean-ball limits in [Sections C.1](#A3.SS1) to [C.5](#A3.SS5); general-space within-cell wedge ([Proposition C.1](#A3.Thmtheorem1)) in [Section C.7](#A3.SS7); spectral collapse and binary product proposals in [Section C.8](#A3.SS8). |
| Lemma 5.6 of the main paper and Remark 5.7 of the main paper | Robbins–Siegmund consistency in [Section C.6](#A3.SS6); outer-gain variances, power-law step-weight overcoverage, and Gaussian-copula minorization in [Section D.8](#A4.SS8). |
| Proposition 6.1 of the main paper, Proposition 6.2 of the main paper, and Theorem 6.3 of the main paper | Refining-grid calibration, smooth-ratio $\sum w_{i}^{2}=o(n^{1/2})$, sharp $\gamma=1/4$ drift, and density limits in [Section A.7](#A1.SS7); dyadic $L^{2}$ centering, sharpness, exceedances, redraw boundary ([Proposition D.2](#A4.Thmtheorem2)), $n/\log n$ freezes, and uniform finite-sample scalar coverage ([Proposition D.3](#A4.Thmtheorem3)) in [Sections D.1](#A4.SS1) to [D.9](#A4.SS9). |

<a id="Sx1.T1"></a>

Table 1 Notation for one-step opinions, simulated continuation, and external laws.

<table>
<tr><td>Symbol</td><td>Meaning</td></tr>
<tr><td>$Q_{n},\ K_{n},\ \gamma_{n+1}$</td><td>One-step opinion $Q_{n}$, Markov kernel $K_{n}$ satisfying $Q_{n}K_{n}=Q_{n}$ on every finite history $x_{1:n}$, and unit harmonic step weight $(a+n+1)^{-1}$.</td></tr>
<tr><td>$\mathsf{R};\ \mathsf{P}_{n,x_{1:n}}^{*},\ \mathsf{E}_{n}^{*},\ \mathcal{L}_{n}^{*}$</td><td>Working path law $\mathsf{R}$ on $E^{\mathbb{N}}$, together with the continuation law, expectation, and conditional distribution starting from history $x_{1:n}$.</td></tr>
<tr><td>$\Theta_{\infty},\ Q_{\infty};\ B_{n,\alpha},\ I_{n,\alpha}(\ell)$</td><td>Terminal feature limit $\Theta_{\infty}=\lim_{i}Q_{i}\Phi$ in $\mathcal{H}$, Polish random measure $Q_{\infty}$, credible ball $B_{n,\alpha}$, and equal-tailed interval $I_{n,\alpha}(\ell)$ (main paper, Section 2).</td></tr>
<tr><td>$\mathsf{S};\ P^{\infty},\ P_{p}^{\infty},\ P_{n,h}^{\otimes n},\ \mathbb{P}_{n}$</td><td>External law $\mathsf{S}$ on observed histories, product law $P^{\infty}$ ($P_{p}^{\infty}$ for $p\in\Delta_{d}$), local tilted product law $P_{n,h}^{\otimes n}$ ($h\in\mathbb{R}$, Equation (3.9) of the main paper), and empirical distribution $\mathbb{P}_{n}=n^{-1}\sum_{j=1}^{n}\delta_{X_{j}}$.</td></tr>
<tr><td>$\Phi,\ C_{\Phi}(Q),\ \mathcal{D}_{i},\ \mathfrak{d}_{i},\ \Omega_{n},\ W_{n}$</td><td>Borel feature $\Phi:E\to\mathcal{H}$, covariance operator $C_{\Phi}(Q)$, one-step deficit $\mathcal{D}_{i}$ with trace $\mathfrak{d}_{i}=\operatorname{tr}\mathcal{D}_{i}$, weighted future covariance deficit $\Omega_{n}$ (main paper, Section 3.1), and reported squared half-width $W_{n}$ (Equation (3.10) of the main paper); $\Phi_{\mathrm{N}}$ and $\phi=\Phi_{\mathrm{N}}^{\prime}$ are the standard normal distribution function and density.</td></tr>
<tr><td>$R_{i},\ \operatorname{TV},\ d_{\mathrm{H},i},\ w_{i}$</td><td>Kernel residual $R_{i}=(K_{i}-I)\Phi$, normalized total variation $\operatorname{TV}(P,Q)$ (Equation (2.4) of the main paper), Hellinger distance $d_{\mathrm{H},i}=h(P,Q_{i})$ ([Section A.5](#A1.SS5)), and dyadic cell width $w_{i}=2^{-J_{i}}$ (main paper, Section 6.1).</td></tr>
<tr><td>$\kappa,\ r,\ \eta,\ \lambda,\ \zeta,\ \rho_{\max}$</td><td>Proportional window ratio $\kappa>1$ (main paper, Section 4.1), finite-horizon ratio $r=\lim N/n$ (main paper, Section 6.3), trigger concentration $\eta$ (main paper, Section 4.2), tangent eigenvalue $\lambda$, power-law step exponent $\zeta\in(1/2,1)$, and maximum off-diagonal proposal mass $\rho_{\max}$ (main paper, Section 5).</td></tr>
<tr><td>$u_{i},\ m(n);\ L_{i},\ L;\ N_{\varepsilon}(e)$</td><td>Predictable weight $u_{i}\in[0,1]$ obeying $\sum_{i<n}u_{i}\leq m(n)=o(n)$ on every history, linear operator $(\nu M_{i})\Psi=L_{i}(\nu\Psi)$ with $\|L_{i}(x_{1:i})\|\leq L$, and error exceedance count $\sum_{n=0}^{\infty}1\{e_{n}>\varepsilon\}$ for $e_{n}=\|Q_{n}\Psi-P\Psi\|_{\mathcal{H}_{0}}$ under $P^{\infty}$ (main paper, Section 6).</td></tr>
</table>

<a id="A1"></a>

## Appendix A Covariance loss, occupation, and general feature posteriors

<a id="A1.SS1"></a>

### A.1 Path targets, conditional laws, and bounded features

Throughout this appendix, we let $E$ be a standard Borel space, $\mathcal{H}$ be a separable real Hilbert space, and $\Phi:E\to\mathcal{H}$ be a Borel map; statements requiring bounded features impose $\sup_{x}\|\Phi(x)\|\leq B<\infty$, whereas the fixed-history terminal identification below and the Dirichlet coupling of [Section A.2](#A1.SS2) require only $Q_{n}(h)\|\Phi\|^{2}<\infty$. For each probability measure $Q$ on $E$ with $Q\|\Phi\|^{2}<\infty$, we write

<a id="A1.E1"></a>

$$
m(Q)=\mu_{\Phi}(Q)=Q\Phi,\qquad C(Q)=C_{\Phi}(Q)=Q(\Phi\otimes\Phi)-m(Q)\otimes m(Q),
\tag{A.1}
$$

where $u\otimes v$ denotes the rank-one operator $w\mapsto\langle v,w\rangle u$, and operator expectations are taken in the Bochner sense under the trace-class norm. Each covariance operator $C(Q)$ is positive and self-adjoint with $\operatorname{tr}C(Q)\leq Q\|\Phi\|^{2}$ ($\leq B^{2}$ when $\sup_{x}\|\Phi(x)\|\leq B$).

At step $i\geq 0$, after every finite history $h\in E^{i}$, we update the opinion $Q_{i}$ along a measurable Markov kernel $K_{i}$ satisfying $Q_{i}K_{i}=Q_{i}$ by

<a id="A1.E2"></a>

$$
Q_{i+1}=Q_{i}+\gamma_{i+1}\{K_{i}(X_{i+1},\cdot)-Q_{i}\},\qquad\gamma_{i+1}=\frac{1}{a+i+1},\qquad Q_{i}K_{i}=Q_{i},\quad a>0.
\tag{A.2}
$$

Fix a history $h\in E^{n}$ with $Q_{n}(h)\|\Phi\|^{2}<\infty$. Under $\mathsf{P}_{n,h}^{*}$, invariance makes $(m(Q_{i}))_{i\geq n}$ a Hilbert martingale, and Jensen’s inequality gives

$$
\mathsf{E}_{n,h}^{*}\|m(Q_{i})\|^{2}\leq\mathsf{E}_{n,h}^{*}\{Q_{i}\|\Phi\|^{2}\}=Q_{n}(h)\|\Phi\|^{2}\qquad(i\geq n).
$$

This $L^{2}$-bounded martingale converges almost surely and in $L^{2}$ to a limit $\Theta_{\infty}$. If $\sup_{x}\|\Phi(x)\|\leq B<\infty$, then $\|m(Q_{i})\|\leq B$ for every $i\geq n$, so convergence also holds in $L^{p}$ for every $1\leq p<\infty$. For such bounded features we also have

<a id="A1.E3"></a>

$$
\frac{1}{N}\sum_{i=0}^{N-1}\Phi(X_{i+1})\longrightarrow\Theta_{\infty}\quad\text{almost surely under continuation}.
\tag{A.3}
$$

The next lemma constructs the Polish posterior limit and verifies that its feature expectation agrees almost surely with $\Theta_{\infty}$.

<a id="A1.Thmtheorem1"></a>

**Lemma A.1 .**

*Suppose $(Q_{i},K_{i})_{i\geq 0}$ satisfies ([A.2](#A1.E2)) on every finite history under the joint measurability convention (main paper, Section 2). Equip the standard Borel space $E$ with a compatible Polish metric, and for each path $\omega=(x_{1},x_{2},\ldots)\in E^{\mathbb{N}}$, set $\mathcal{T}(\omega)=\lim_{N\to\infty}N^{-1}\sum_{j=1}^{N}\delta_{x_{j}}$ in the weak topology on $\mathcal{P}(E)$ whenever that limit exists, and set $\mathcal{T}(\omega)=Q_{0}$ otherwise. Then $\mathcal{T}$ is Borel measurable, and for every finite history $h$, continuation gives*

$$
\mathbb{P}_{N}\Rightarrow\mathcal{T},\qquad Q_{N}\Rightarrow\mathcal{T}\quad\mathsf{P}_{n,h}^{*}\text{-almost surely},
$$

*with $\operatorname{TV}(\mathbb{P}_{N},\mathcal{T})\to 0$ and $\operatorname{TV}(Q_{N},\mathcal{T})\to 0$ $\mathsf{P}_{n,h}^{*}$-almost surely when $E$ is countable discrete. The kernels $\Pi_{n}(h,\cdot)=\mathsf{P}_{n,h}^{*}(\mathcal{T}\in\cdot)$ are measurable, satisfy $\mathsf{E}_{n,h}^{*}\{\mathcal{T}(A)\}=Q_{n}(h,A)$ for every Borel $A\subseteq E$, and are versions of $\mathcal{L}_{\mathsf{R}}(\mathcal{T}\mid\mathcal{F}_{n})$. Under the law $P^{\infty}$ of independent and identically distributed (i.i.d.) observations from $P$, $\mathcal{T}=P$ almost surely. For each fixed Borel map $\Phi:E\to\mathcal{H}$ into a separable Hilbert space, whenever $Q_{n}(h)\|\Phi\|^{2}<\infty$ at the starting history $h$, we have $\mathcal{T}\|\Phi\|^{2}<\infty$ and $\Theta_{\infty}=\lim_{N\to\infty}Q_{N}\Phi=\mathcal{T}\Phi$ $\mathsf{P}_{n,h}^{*}$-almost surely; when $\sup_{x}\|\Phi(x)\|\leq B<\infty$, the measurable functional*

$$
\mathcal{T}_{\Phi}(\omega)=\lim_{N\to\infty}\frac{1}{N}\sum_{j=1}^{N}\Phi(x_{j})
$$

*(with value zero if the norm limit does not exist) also satisfies $\mathcal{T}_{\Phi}=\lim_{N\to\infty}Q_{N}\Phi=\mathcal{T}\Phi$ $\mathsf{P}_{n,h}^{*}$-almost surely on every finite history $h$ (with probability-one sets that may depend on $h$ and the fixed feature $\Phi$), and $\mathcal{T}_{\Phi}=P\Phi$ $P^{\infty}$-almost surely.*

**Proof.**

When $E$ is Polish, $\mathcal{P}(E)$ is Polish under the weak topology and admits a complete separable compatible metric, such as the bounded-Lipschitz metric. Since each empirical map $\omega\mapsto\mathbb{P}_{N}(\omega)$ is Borel measurable, the set of paths on which $(\mathbb{P}_{N}(\omega))_{N\geq 1}$ is Cauchy is Borel measurable, and the pointwise limit on that set is Borel measurable as well. Setting $\mathcal{T}(\omega)=Q_{0}$ outside the convergence set therefore gives a Borel measurable map $\mathcal{T}:E^{\mathbb{N}}\to\mathcal{P}(E)$, and the same Cauchy-criterion argument in the complete separable space $\mathcal{H}$ shows that $\mathcal{T}_{\Phi}$ is Borel measurable.

Next, from each finite history $h\in E^{n}$, we construct $\mathsf{P}_{n,h}^{*}$ on $E^{\mathbb{N}}$ via the Ionescu–Tulcea theorem (Kallenberg, [2021](#bib.bib44), Theorem 8.24) by fixing the prefix $X_{1:n}=h$ and iterating the one-step opinions $Q_{i}(X_{1:i},\cdot)$ ($i\geq n$), where $Q_{i+1}$ is updated from $Q_{i}$ and $K_{i}(X_{1:i},X_{i+1},\cdot)$ through ([A.2](#A1.E2)). Because finite-dimensional cylinder probabilities under $\mathsf{P}_{n,h}^{*}$ are Borel functions of $h$, a monotone-class argument shows that $h\mapsto\mathsf{P}_{n,h}^{*}(B)$ is Borel measurable for every path event $B\in\mathcal{B}(E^{\mathbb{N}})$. On finite-dimensional cylinders, $\mathsf{P}_{n,h}^{*}$ also agrees with the conditional distribution of the path given $X_{1:n}=h$ under $\mathsf{R}$ for $\mathsf{R}_{n}$-almost every $h$, so the same monotone-class extension identifies $\mathsf{P}_{n,h}^{*}$ as a regular conditional continuation under $\mathsf{R}$. Composing $\mathsf{P}_{n,h}^{*}$ with $\mathcal{T}$ then yields a measurable kernel $\Pi_{n}(h,\cdot)=\mathsf{P}_{n,h}^{*}(\mathcal{T}\in\cdot)$ that serves as a version of $\mathcal{L}_{\mathsf{R}}(\mathcal{T}\mid\mathcal{F}_{n})$.

Fix any starting history $h=x_{1:n}$. Tightness of the single probability measure $Q_{n}(h)$ on Polish $E$ supplies increasing compact sets $D_{1}\subseteq D_{2}\subseteq\cdots\subseteq E$, chosen to contain $\{x_{1},\ldots,x_{n}\}$, such that $Q_{n}(h,D_{j}^{c})\leq 2^{-3j}$ for every $j\geq 1$. Under $\mathsf{P}_{n,h}^{*}$, invariance makes each $(Q_{i}(D_{j}^{c}))_{i\geq n}$ a nonnegative bounded martingale with initial expectation $Q_{n}(h,D_{j}^{c})$, so Doob’s maximal inequality yields $\mathsf{P}_{n,h}^{*}\{\sup_{i\geq n}Q_{i}(D_{j}^{c})>2^{-j}\}\leq 2^{-2j}$, and the Borel–Cantelli lemma makes $(Q_{i})_{i\geq n}$ uniformly tight $\mathsf{P}_{n,h}^{*}$-almost surely. Let $\mathcal{G}\subset C_{b}(E)$ be a countable convergence-determining family of bounded continuous functions on Polish $E$ (compare Berti, Pratelli and Rigo, [2004](#bib.bib7), proof of Theorem 2.5). Invariance makes the continuation tail $(X_{i})_{i>n}$ conditionally identically distributed (c.i.d.) under $\mathsf{P}_{n,h}^{*}$, so applying the bounded martingale convergence and c.i.d. strong law of Berti, Pratelli and Rigo ([2004](#bib.bib7), Lemma 2.1 and Theorem 2.2) to each $g\in\mathcal{G}$ and to each indicator $1_{D_{j}^{c}}$ shows that, $\mathsf{P}_{n,h}^{*}$-almost surely, $(\mathbb{P}_{N})_{N\geq 1}$ is also tight (its fixed $n$-point prefix lying in $D_{1}$ and contributing $O(N^{-1})$ to bounded integrals) and both $Q_{N}$ and $\mathbb{P}_{N}$ converge weakly to the same random probability measure $Q_{\infty}=\mathcal{T}$. When $E$ is countable with the discrete metric, convergence on each singleton together with tightness implies $\ell^{1}$ and hence total-variation convergence.

Conditional bounded convergence gives $\mathsf{E}_{n,h}^{*}(\mathcal{T}g\mid\mathcal{F}_{N})=Q_{N}g$ for every $g\in\mathcal{G}$ and $N\geq n$; because $\mathcal{G}$ determines probability measures on $E$, equality of regular conditional expectations extends to all Borel indicators, giving $\mathsf{E}_{n,h}^{*}\{\mathcal{T}(A)\mid\mathcal{F}_{N}\}=Q_{N}(A)$ for every Borel $A\subseteq E$ and in particular the barycenter identity at $N=n$. Extending from indicators to bounded Borel maps and Bochner integrals yields $Q_{N}\Phi=\mathsf{E}_{n,h}^{*}(\mathcal{T}\Phi\mid\mathcal{F}_{N})$ for $N\geq n$ when $\Phi$ is bounded. More generally, when $Q_{n}(h)\|\Phi\|^{2}<\infty$, setting $\Phi_{M}=\Phi 1_{\{\|\Phi\|\leq M\}}$ gives $\mathsf{E}_{n,h}^{*}(\mathcal{T}\|\Phi_{M}\|^{2})=Q_{n}(h)\|\Phi_{M}\|^{2}\leq
Q_{n}(h)\|\Phi\|^{2}$ for every $M\geq 1$, so monotone convergence yields $\mathsf{E}_{n,h}^{*}(\mathcal{T}\|\Phi\|^{2})=Q_{n}(h)\|\Phi\|^{2}<\infty$ and Jensen’s inequality gives $\mathsf{E}_{n,h}^{*}(\|\mathcal{T}\Phi\|^{2})\leq Q_{n}(h)\|\Phi\|^{2}<\infty$; letting $M\to\infty$ in $Q_{N}\Phi_{M}=\mathsf{E}_{n,h}^{*}(\mathcal{T}\Phi_{M}\mid\mathcal{F}_{N})$ extends the identity $Q_{N}\Phi=\mathsf{E}_{n,h}^{*}(\mathcal{T}\Phi\mid\mathcal{F}_{N})$ to all $N\geq n$, and $L^{2}(\mathsf{P}_{n,h}^{*};\mathcal{H})$ martingale convergence together with $\mathcal{F}_{\infty}$-measurability of $\mathcal{T}$ identifies $\Theta_{\infty}=\lim_{N\to\infty}Q_{N}\Phi=\mathcal{T}\Phi$ $\mathsf{P}_{n,h}^{*}$-almost surely. For a bounded Hilbert feature, the martingale differences $\{\Phi(X_{i+1})-Q_{i}\Phi\}/(i+1)$ have square-summable second moments, so martingale-series convergence and Kronecker’s lemma also give $\mathcal{T}_{\Phi}=\lim_{N\to\infty}Q_{N}\Phi=\mathcal{T}\Phi$ $\mathsf{P}_{n,h}^{*}$-almost surely. Under $P^{\infty}$, the ordinary scalar strong law on the convergence-determining family $\mathcal{G}$ gives $\mathcal{T}=P$ almost surely, and the bounded Hilbert strong law gives $\mathcal{T}_{\Phi}=P\Phi$ almost surely. All continuation arguments hold separately from each specified history $h$, with probability-one sets for $\Theta_{\infty}=\mathcal{T}\Phi$ that may depend on $h$ and the fixed feature $\Phi$. ∎

In the general theory, continuation values on working-law null histories are part of the specified strategy and cannot be recovered from the working path law alone. For a fixed kernel the update is the balanced measure-valued urn recursion of Mailler and Marckert ([2017](#bib.bib50), Section 1.3) and Fortini, Petrone and Sariev ([2021](#bib.bib31), Theorem 1). When $K_{n}=K$ depends on neither $n$ nor the history, applying $Q_{n}K=Q_{n}$ at $n=0$ gives $Q_{0}K=Q_{0}$, and applying it at $n=1$ after history $x_{1}\in E$, where $Q_{1}=\{aQ_{0}+K(x_{1},\cdot)\}/(a+1)$, forces $K(x_{1},\cdot)K=K(x_{1},\cdot)$ for every $x_{1}\in E$; conversely, $Q_{0}K=Q_{0}$ and $K(x,\cdot)K=K(x,\cdot)$ ($x\in E$) give $Q_{n}=\{aQ_{0}+\sum_{i=1}^{n}K(X_{i},\cdot)\}/(a+n)$ and $Q_{n}K=Q_{n}$ on every finite history.

<a id="A1.SS2"></a>

### A.2 Dirichlet domination on every history

We now prove Theorem 3.1 of the main paper by constructing a single probability space on each starting history that couples the infinite continuation path with one same-start Dirichlet draw. The Dirichlet law $\operatorname{DP}(sq)$ ($s>0$, $q\in\mathcal{P}(E)$) is a measurable probability kernel in its base measure: its finite-partition laws are Dirichlet distributions, and their measurable dependence extends to the evaluation $\sigma$-field on the standard Borel space $\mathcal{P}(E)$.

Suppose first that the same kernel $K$ is used from step $n$ onward. Write $q=Q_{n}$. Invariance at this step and after each possible next observation gives $qK=q$ and $K^{2}=K$ pointwise. Conversely these two conditions propagate invariance. For the equivalence of conditional identical distribution and exchangeability under the working law in this balanced fixed-kernel case see Chorbadzhiyska, Sariev and Savov ([2026](#bib.bib19), Corollary 2.4 and Proposition 4.15). We require invariance at every prescribed start, including histories of probability zero under $\mathsf{R}$. If $X\sim q$ and $Y\mid X\sim K(X,\cdot)$, then $E\{Kg(Y)\mid X\}=Kg(X)$ for bounded Borel $g$. The variables $Kg(X)$ and $Kg(Y)$ have the same second moment, so $Kg(Y)=Kg(X)$ almost surely. A countable determining class now gives $K(Y,\cdot)=K(X,\cdot)$ almost surely, as in the proof of their Theorem 2.1 (Supplementary Material, Section C.1). Hence the conditional law of $Y$ given $K(Y,\cdot)$ is $K(Y,\cdot)$.

We can therefore start a kernel-based Dirichlet sequence at $q$ on this particular history. By Berti et al. ([2023b](#bib.bib15), Theorem 9), the directing measure has the representation $M=\sum_{j}V_{j}K(Z_{j},\cdot)$ with stick-breaking weights of concentration $a+n$ and i.i.d. locations $Z_{j}\sim q$ independent of the weights. Their Theorem 13 gives the corresponding posterior representation almost surely. Draw $Y_{j}$ independently given the locations, with laws $K(Z_{j},\cdot)$, independently of the weights. Then $\widetilde{M}=\sum_{j}V_{j}\delta_{Y_{j}}$ has law $\operatorname{DP}\{(a+n)q\}$ by invariance and the identity-kernel case of the same representation. Generate the continuation independently of the $Y_{j}$ given the weights and locations, with common conditional law $M$ and conditional independence across draws. Thus the conditional mean of $\widetilde{M}\Phi$ given the weights, locations and entire continuation is $M\Phi$. This is also its conditional mean given the continuation alone, since $M\Phi$ is the limiting empirical average. Conditioning up to $N$ gives $Q_{N}\Phi$. Conditional independence thus gives $E\|\widetilde{M}\Phi-M\Phi\|^{2}=\mathfrak{d}_{n}E\sum_{j}V_{j}^{2}=\mathfrak{d}_{n}/(a+n+1)$, where the last equality follows by summing the geometric series for the second moments of the stick-breaking weights. With changing kernels the continuation need not be exchangeable. We construct the coupling one step at a time.

##### One-step coupling

At continuation step $N\geq n$ following a finite history $H_{N}=(x_{1},\ldots,x_{N})$, write $s=a+N$, $q=Q_{N}(H_{N})$, and $K_{N}(x,\cdot)=K_{N}(H_{N},x,\cdot)$. We take independent random elements $X\sim q$, $W\sim\operatorname{Beta}(s,1)$, and $M\sim\operatorname{DP}(sq)$. Conditional on $X$, we draw $R\sim\operatorname{DP}\{K_{N}(X,\cdot)\}$ independently of $(W,M)$, draw $Y\mid R\sim R$, and set

<a id="A1.E4"></a>

$$
M^{-}=WM+(1-W)\delta_{Y},\qquad M^{+}=WM+(1-W)R.
\tag{A.4}
$$

On any finite Borel partition of $E$, we can represent independent Dirichlet vectors by normalizing independent gamma variables of total shapes $s$ and $1$ (Ferguson, [1973](#bib.bib25), Section 2), and summing those gamma variables before normalizing yields the aggregated Dirichlet distribution, including on cells of zero base mass. The first two assertions below are the mixing identities of Sethuraman ([1994](#bib.bib60), Lemmas 3.1–3.2). The choice of $Y$ given $R$ ties the two mixtures together in the third.

- 1. Given $X$, finite-partition gamma aggregation gives $M^{+}\mid X\sim\operatorname{DP}\{sq+K_{N}(X,\cdot)\}=\operatorname{DP}\{(s+1)Q_{N+1}(H_{N},X)\}$.

- 2. Since $E\{R(A)\mid X\}=K_{N}(X,A)$ and $qK_{N}=q$, the marginal law of $Y$ is $q$, and $Y$ is independent of $(W,M)$. By Dirichlet conjugacy (Ferguson, [1973](#bib.bib25), Proposition 4 and Theorem 1), if $\widetilde{M}\sim\operatorname{DP}(sq)$ and $\widetilde{Y}\mid\widetilde{M}\sim\widetilde{M}$, then $\widetilde{Y}\sim q$ and $\widetilde{M}\mid\widetilde{Y}=y\sim\operatorname{DP}(sq+\delta_{y})$, which has the same law as $WM+(1-W)\delta_{y}$, so averaging over $Y\sim q$ gives $M^{-}\sim\operatorname{DP}(sq)$.

- 3. Conditional on $(X,W,M,R)$, the draw $Y$ has distribution $R$, so for every Borel set $A\subseteq E$,

  <a id="A1.E5"></a>

  $$
  E\{M^{-}(A)\mid X,W,M,R\}=WM(A)+(1-W)R(A)=M^{+}(A),
  \tag{A.5}
  $$

  and taking conditional expectations given $(X,M^{+})$ yields $E\{M^{-}(A)\mid X,M^{+}\}=M^{+}(A)$.

##### Chaining across horizons and measurable dependence on the starting history

For each $N\geq n$, the joint law of $(M^{-},X,M^{+})$ in ([A.4](#A1.E4)) defines a measurable probability kernel $h\mapsto\rho_{N,h}$ from $E^{N}$ to the standard Borel product space $\mathcal{P}(E)\times E\times\mathcal{P}(E)$, with first marginal $\nu_{N,h}=\operatorname{DP}\{(a+N)Q_{N}(h)\}$. By parameterized disintegration of kernels on standard Borel spaces (Kallenberg, [2021](#bib.bib44), Theorem 9.27), there exists a probability kernel $\mu_{N}(h,m^{-};dx,dm^{+})$, jointly measurable in $(h,m^{-})\in E^{N}\times\mathcal{P}(E)$, such that

$$
\rho_{N,h}(dm^{-},dx,dm^{+})=\nu_{N,h}(dm^{-})\,\mu_{N}(h,m^{-};dx,dm^{+})\quad\text{for every }h\in E^{N},
$$

where any exceptional set is $\nu_{N,h}$-null separately for each $h$ and is assigned a fixed probability law without affecting the disintegration.

Fix any starting history $h=x_{1:n}\in E^{n}$. Draw $M_{n}\sim\operatorname{DP}\{(a+n)Q_{n}(h)\}$ at step $n$ and, inductively for each $N\geq n$, given $(H_{N},M_{n},\ldots,M_{N})$ with $H_{N}=(h,X_{n+1:N})$, draw $(X_{N+1},M_{N+1})$ from $\mu_{N}(H_{N},M_{N};\cdot)$. By induction on $N\geq n$, the joint law of $(X_{n+1:N},M_{n},\ldots,M_{N})$ satisfies: (I1) $X_{n+1:N}$ has its continuation distribution under $\mathsf{P}_{n,h}^{*}$; (I2) $M_{N}\mid\mathcal{F}_{N}\sim\operatorname{DP}\{(a+N)Q_{N}\}$; and (I3) $E\{M_{n}(A)\mid\mathcal{F}_{N},M_{N}\}=M_{N}(A)$ for every Borel set $A\subseteq E$. Indeed, all three properties hold at $N=n$. Given (I1)–(I3) at step $N$, property (I2) implies that conditional on $\mathcal{F}_{N}$, the triple $(M_{N},X_{N+1},M_{N+1})$ has law $\rho_{N,H_{N}}$; property 1 of the one-step coupling then gives $X_{N+1}\mid\mathcal{F}_{N}\sim Q_{N}$ and $M_{N+1}\mid\mathcal{F}_{N+1}\sim\operatorname{DP}\{(a+N+1)Q_{N+1}\}$, establishing (I1) and (I2) at $N+1$. Because $(X_{N+1},M_{N+1})$ is drawn from a kernel depending only on $(H_{N},M_{N})$, it is conditionally independent of $M_{n}$ given $(\mathcal{F}_{N},M_{N})$. The induction hypothesis (I3), the tower property, and ([A.5](#A1.E5)) therefore give

$$
\displaystyle E\{M_{n}(A)\mid\mathcal{F}_{N+1},M_{N+1}\}=E\bigl{[}E\{M_{n}(A)\mid\mathcal{F}_{N},M_{N},X_{N+1},M_{N+1}\}\bigm{|}\mathcal{F}_{N+1},M_{N+1}\bigr{]}
$$

$$
\displaystyle=E\{M_{N}(A)\mid\mathcal{F}_{N},X_{N+1},M_{N+1}\}=M_{N+1}(A),
$$

establishing (I3) at $N+1$.

Again by the Ionescu–Tulcea theorem, iterating the measurable kernels $\mu_{N}$ yields a measurable coupling kernel on every starting history $h\in E^{n}$ carrying the infinite continuation sequence $(X_{i})_{i>n}$ under $\mathsf{P}_{n,h}^{*}$ together with $\widetilde{Q}_{\infty,n}:=M_{n}\sim\operatorname{DP}\{(a+n)Q_{n}(h)\}$. Taking conditional expectations given $\mathcal{F}_{N}$ in (I3) and using $E\{M_{N}(A)\mid\mathcal{F}_{N}\}=Q_{N}(A)$ from (I2) gives, on every starting history,

<a id="A1.E6"></a>

$$
E\{\widetilde{Q}_{\infty,n}(A)\mid\mathcal{F}_{N}\}=Q_{N}(A)\qquad\text{for every }N\geq n\text{ and Borel }A\subseteq E.
\tag{A.6}
$$

For any Borel feature map $\Phi:E\to\mathcal{H}$ with $Q_{n}\|\Phi\|<\infty$ at the fixed starting history, the set $\mathcal{I}_{\Phi}=\{m\in\mathcal{P}(E):m\|\Phi\|<\infty\}$ is measurable in the evaluation $\sigma$-field, and $E(\widetilde{Q}_{\infty,n}\|\Phi\|)=Q_{n}\|\Phi\|<\infty$ implies $\widetilde{Q}_{\infty,n}\in\mathcal{I}_{\Phi}$ almost surely. We set $\widetilde{Q}_{\infty,n}\Phi=0$ on the null complement $\mathcal{I}_{\Phi}^{c}$. On $\mathcal{I}_{\Phi}$, for each vector $u$ in a countable dense subset of the separable space $\mathcal{H}$, the scalar integral $m\mapsto m\langle u,\Phi\rangle=\langle u,m\Phi\rangle$ is Borel measurable, so $m\mapsto m\Phi$ is Pettis and hence strongly Borel measurable in $\mathcal{H}$. By Jensen’s inequality, we have $E\|\widetilde{Q}_{\infty,n}\Phi\|\leq E(\widetilde{Q}_{\infty,n}\|\Phi\|)=Q_{n}\|\Phi\|<\infty$, which shows that $\widetilde{Q}_{\infty,n}\Phi$ is Bochner integrable. Approximating bounded Borel maps from indicators by linearity and a monotone-class argument, and then truncating $\Phi 1_{\{\|\Phi\|\leq M\}}$ as $M\to\infty$, extends ([A.6](#A1.E6)) to $E(\widetilde{Q}_{\infty,n}\Phi\mid\mathcal{F}_{N})=Q_{N}\Phi$ for every $N\geq n$. Because $\widetilde{Q}_{\infty,n}\Phi$ is Bochner integrable, $(Q_{N}\Phi)_{N\geq n}$ is a uniformly integrable $\mathcal{H}$-valued martingale and converges almost surely and in $L^{1}(\mathcal{H})$ to $E(\widetilde{Q}_{\infty,n}\Phi\mid\mathcal{F}_{\infty})$ as $N\to\infty$, where $\mathcal{F}_{\infty}=\sigma(\bigcup_{N\geq n}\mathcal{F}_{N})$. Since $Q_{N}\Phi\to\Theta_{\infty}$ almost surely under continuation, we obtain the exact terminal representation

<a id="A1.E7"></a>

$$
\Theta_{\infty}=E(\widetilde{Q}_{\infty,n}\Phi\mid\mathcal{F}_{\infty})\qquad\text{almost surely,}
\tag{A.7}
$$

where the probability-one set may depend on the fixed integrable feature $\Phi$.

##### Square-integrable covariance identity, reverse-martingale decomposition, and exact coupling cost

Fix a starting history with $q=Q_{n}$ and $q\|\Phi\|^{2}<\infty$ (which holds on every history when $\sup_{x}\|\Phi(x)\|\leq B<\infty$). Invariance and monotone convergence give $\mathsf{E}_{n}^{*}Q_{i}\|\Phi\|^{2}=q\|\Phi\|^{2}$ for every $i\geq n$. Consequently, $m_{i}=Q_{i}\Phi$ is an $L^{2}$-bounded Hilbert martingale with conditional $L^{2}$ limit $\Theta_{\infty}$, and $Q_{i}(\Phi\otimes\Phi)$ is an integrable trace-class-valued martingale. Under continuation, $m_{i+1}-m_{i}=\gamma_{i+1}\{K_{i}\Phi(X_{i+1})-m_{i}\}$ has conditional covariance $\gamma_{i+1}^{2}(C_{i}-\mathcal{D}_{i})$ where $C_{i}=C_{\Phi}(Q_{i})$, so expanding $C_{i+1}=Q_{i+1}(\Phi\otimes\Phi)-m_{i+1}\otimes m_{i+1}$ establishes Equation (3.3) of the main paper, $\mathsf{E}_{i}^{*}C_{i+1}=(1-\gamma_{i+1}^{2})C_{i}+\gamma_{i+1}^{2}\mathcal{D}_{i}$. Since $0\preceq\mathcal{D}_{i}\preceq C_{i}$, this recursion implies $\mathsf{E}_{i}^{*}C_{i+1}\preceq C_{i}$, so iterating expectations from time $n$ yields $0\preceq\mathsf{E}_{n}^{*}\mathcal{D}_{i}\preceq\mathsf{E}_{n}^{*}C_{i}\preceq
C_{n}$ for every $i\geq n$. Setting $s_{i}=a+i$ and

<a id="A1.E8"></a>

$$
L_{i}=(m_{i}-m_{n})\otimes(m_{i}-m_{n})+\frac{C_{i}}{s_{i}+1}\qquad(i\geq n),
\tag{A.8}
$$

combining $\mathsf{E}_{i}^{*}\{(m_{i+1}-m_{n})\otimes(m_{i+1}-m_{n})\}=(m_{i}-m_{n})\otimes(m_{i}-m_{n})+(C_{i}-\mathcal{D}_{i})/(s_{i}+1)^{2}$ with Equation (3.3) of the main paper divided by $s_{i}+2$ cancels the $C_{i}$ terms and gives

$$
\mathsf{E}_{i}^{*}L_{i+1}-L_{i}=-\frac{\mathcal{D}_{i}}{(s_{i}+1)(s_{i}+2)}.
$$

Summing over $n\leq i<N$ yields $\mathsf{E}_{n}^{*}L_{N}=C_{n}/(a+n+1)-\sum_{i=n}^{N-1}\mathsf{E}_{n}^{*}\mathcal{D}_{i}/\{(a+i+1)(a+i+2)\}$. Because $\operatorname{tr}\mathsf{E}_{n}^{*}C_{N}\leq\operatorname{tr}C_{n}<\infty$, the second term of $\mathsf{E}_{n}^{*}L_{N}$ has trace norm at most $\operatorname{tr}C_{n}/(a+N+1)\to 0$, while $m_{N}\to\Theta_{\infty}$ in $L^{2}(\mathsf{P}_{n}^{*};\mathcal{H})$ implies $(m_{N}-m_{n})\otimes(m_{N}-m_{n})\to(\Theta_{\infty}-m_{n})\otimes(\Theta_{\infty}-m_{n})$ in $L^{1}$ trace norm by Cauchy–Schwarz. Sending $N\to\infty$ yields Equation (3.4) of the main paper and $\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}=\sigma_{n}^{2}-\Omega_{n}$ whenever $Q_{n}\|\Phi\|^{2}<\infty$. Moreover, because each summand $\mathsf{E}_{n}^{*}\mathcal{D}_{i}/\{(s_{i}+1)(s_{i}+2)\}$ is positive and trace-class with trace at most $\operatorname{tr}C_{n}/\{(s_{i}+1)(s_{i}+2)\}$, telescoping from any horizon $N\geq n$ bounds the unscaled operator remainder in trace norm by

$$
\left\|\sum_{i=N}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathcal{D}_{i}}{(a+i+1)(a+i+2)}\right\|_{1}=\sum_{i=N}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathfrak{d}_{i}}{(a+i+1)(a+i+2)}\leq\frac{\operatorname{tr}C_{\Phi}(Q_{n})}{a+N+1}.
$$

This remainder bound is translation-invariant in $\Phi$, vanishes when $\Phi$ is $Q_{n}$-almost constant, and holds with equality when continuation freezes via $K_{i}(x,\cdot)=Q_{i}$ for all $i\geq n$.

The weights $\{(a+i+1)(a+i+2)\}^{-1}$ also follow directly from the reverse martingale $(M_{i}\Phi)_{i\geq n}$. Put $\mathcal{G}_{i}=\sigma(\mathcal{F}_{\infty},M_{i},M_{i+1},\ldots)$ for $i\geq n$, so $(\mathcal{G}_{i})_{i\geq n}$ decreases. Because the forward construction draws $(X_{j+1},M_{j+1})$ for $j\geq i+1$ conditionally from $(H_{j},M_{j})$ alone, cylinder events of $(X_{j+1},M_{j+1})_{j\geq i+1}$ are conditionally independent of $M_{i}$ given $(\mathcal{F}_{i+1},M_{i+1})$, and a monotone-class extension gives $E(M_{i}\Phi\mid\mathcal{G}_{i+1})=E(M_{i}\Phi\mid\mathcal{F}_{i+1},M_{i+1})=M_{i+1}\Phi$ almost surely, while $E\|M_{i}\Phi-m_{i}\|^{2}=(a+i+1)^{-1}\mathsf{E}_{n}^{*}\operatorname{tr}C_{i}\to
0$ gives $M_{i}\Phi\to\Theta_{\infty}$ in $L^{2}$. In ([A.4](#A1.E4)), $M_{i}-M_{i+1}$ has the conditional law given $\mathcal{F}_{i}$ of $(1-W)(\delta_{Y}-R)$ with $W\sim\operatorname{Beta}(s_{i},1)$, $X\sim Q_{i}$, $R\mid X\sim\operatorname{DP}\{K_{i}(X,\cdot)\}$, and $Y\mid(X,R)\sim R$; since $E\{(1-W)^{2}\}=2/\{(s_{i}+1)(s_{i}+2)\}$ and a mass-one Dirichlet draw satisfies $E\{C_{\Phi}(R)\mid X\}=\frac{1}{2}C_{\Phi}\{K_{i}(X,\cdot)\}$, we have $E\{(M_{i}\Phi-M_{i+1}\Phi)\otimes(M_{i}\Phi-M_{i+1}\Phi)\mid\mathcal{F}_{i}\}=\mathcal{D}_{i}/\{(s_{i}+1)(s_{i}+2)\}$. The reverse-martingale differences have zero cross-covariances. Taking expectations from the fixed starting history and summing thus gives

$$
\operatorname{Cov}(M_{n}\Phi-\Theta_{\infty})=\sum_{i=n}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathcal{D}_{i}}{(s_{i}+1)(s_{i}+2)}.
$$

Under the path coupling above, let $U=\Theta_{\infty}$ and $V=\widetilde{Q}_{\infty,n}\Phi$, so that $U=E(V\mid\mathcal{F}_{\infty})$ almost surely by ([A.7](#A1.E7)). Then for every convex Lipschitz function $\psi:\mathcal{H}\to\mathbb{R}$, conditional Jensen’s inequality gives $E\psi(U)\leq E\psi(V)$, and applying this inequality to $u\mapsto\psi\{n^{1/2}(u-Q_{n}\Phi)\}$ yields $\mathsf{E}_{n}^{*}\psi(Z_{n})\leq\mathsf{E}_{n}^{*}\psi(\widetilde{Z}_{n})$ below Theorem 3.1 of the main paper. Because $E(V\mid\mathcal{F}_{\infty})=U$ and $EU=EV=m(Q_{n})$, Hilbert orthogonality gives

<a id="A1.E9"></a>

$$
E\|V-U\|^{2}=E\|V-m(Q_{n})\|^{2}-E\|U-m(Q_{n})\|^{2}=\frac{\Omega_{n}}{n},\qquad n\geq 1,
\tag{A.9}
$$

where the second equality uses the Dirichlet variance formula (Ferguson, [1973](#bib.bib25), Theorems 3–4) summed over an orthonormal basis, $E\|V-m(Q_{n})\|^{2}=\operatorname{tr}C(Q_{n})/(a+n+1)$ and $\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}=\sigma_{n}^{2}-\Omega_{n}$. Multiplying ([A.9](#A1.E9)) by $n$ yields the left-hand inequality in Equation (3.5) of the main paper at every fixed history with $Q_{n}\|\Phi\|^{2}<\infty$. Equivalently, $\Omega_{n}=n\,E\operatorname{tr}\operatorname{Cov}(\widetilde{Q}_{\infty,n}\Phi\mid\mathcal{F}_{\infty})$, so $\Omega_{n}$ equals $n$ times the expected conditional trace variance of $\widetilde{Q}_{\infty,n}\Phi$ given $\mathcal{F}_{\infty}$. In particular, if the continuation freezes at $Q_{n}$ via $K_{i}(x,\cdot)=Q_{i}$ for all $i\geq n$, then $U=m(Q_{n})$ almost surely and $\Omega_{n}=n\operatorname{tr}C(Q_{n})/(a+n+1)$, which equals the squared quadratic Wasserstein distance from the point mass at $0$ and shows that the unit coefficient on $\Omega_{n}$ in Equation (3.5) of the main paper cannot be improved.

Conversely, write $\mathcal{W}_{n}=\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})\}$, $\varsigma_{n}=(\mathsf{E}_{n}^{*}\|Z_{n}\|^{2})^{1/2}$, and $\sigma_{n}=(\mathsf{E}_{n}^{*}\|\widetilde{Z}_{n}\|^{2})^{1/2}$. The covariance identity gives $\varsigma_{n}\leq\sigma_{n}$ and $\Omega_{n}=\sigma_{n}^{2}-\varsigma_{n}^{2}$, so the left-hand inequality $\mathcal{W}_{n}^{2}\leq\Omega_{n}$ implies $0\leq\mathcal{W}_{n}\leq\sigma_{n}$. Under any coupling of $\mathcal{L}_{n}^{*}(Z_{n})$ and $\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})$, the reverse $L^{2}$ triangle inequality yields $\sigma_{n}-\varsigma_{n}\leq\mathcal{W}_{n}$, hence $0\leq\sigma_{n}-\mathcal{W}_{n}\leq\varsigma_{n}$. Squaring nonnegative sides retains the quadratic term and gives

$$
\Omega_{n}=\sigma_{n}^{2}-\varsigma_{n}^{2}\leq\sigma_{n}^{2}-(\sigma_{n}-\mathcal{W}_{n})^{2}=2\sigma_{n}\mathcal{W}_{n}-\mathcal{W}_{n}^{2},
$$

proving the right-hand inequality in Equation (3.5) of the main paper. When $\sigma_{n}=0$ (including $n=0$ or $Q_{n}$-almost constant $\Phi$), $\mathcal{W}_{n}=\Omega_{n}=0$ and both scaled laws are point masses at zero. For bounded features $\sup_{x}\|\Phi(x)\|\leq B<\infty$, $\sigma_{n}\leq B$ on every history, giving $\Omega_{n}\leq 2B\mathcal{W}_{n}-\mathcal{W}_{n}^{2}\leq 2B\mathcal{W}_{n}$ for $B>0$ (while $B=0$ or $n=0$ falls under $\sigma_{n}=0$). Along sequences of histories, a bounded $\sigma_{n}$, or a $\sigma_{n}$ bounded in external probability, gives the converse implication $\mathcal{W}_{n}\to 0\Rightarrow\Omega_{n}\to 0$; separate finite second moments at each fixed history do not supply a uniform tail bound as $n$ varies.

For every fixed $a>0$ and $n\geq 1$, the normalized region implied by Equation (3.5) of the main paper for $\sigma_{n}>0$, namely

$$
\mathcal{R}:=\bigl{\{}(w,z)\in[0,1]^{2}:w^{2}\leq z\leq 2w-w^{2}\bigr{\}},\qquad w:=\frac{\mathcal{W}_{n}}{\sigma_{n}},\quad z:=\frac{\Omega_{n}}{\sigma_{n}^{2}},
$$

is exact across invariant harmonic rules and bounded features. The degenerate slices $z=0$ ($w=0$) and $z=1$ ($w=1$) are attained for any nondegenerate $Q_{n}$ by identity continuation $K_{i}=I$ and complete freeze $K_{i}(x,\cdot)=Q_{i}$ ($i\geq n$), respectively. Fix $z\in(0,1)$ and take $E=\{-1,1\}^{2}$ with coordinate signs $(X,Y)$. For each $\rho\in[0,(1-z)^{1/2}]\subset[0,1)$, set $q_{\rho}(x,y)=(1+\rho xy)/4$ on $E$, so $q_{\rho}$ has uniform marginals on $\{-1,1\}$ and conditional rows $q_{\rho}(x\mid y)=(1+\rho xy)/2$ with $E_{q_{\rho}}(X\mid Y)=\rho Y$. Start at $Q_{0}=q_{\rho}$, apply complete refresh $K_{i}(\cdot)=Q_{i}$ for $0\leq i<n$ (giving $Q_{n}=q_{\rho}$ on every history), and for $i\geq n$ use the fixed kernel $K_{\rho}\{(x,y),(dx^{\prime},dy^{\prime})\}=q_{\rho}(dx^{\prime}\mid y)\delta_{y}(dy^{\prime})$. Each continuation update replaces only a convex fraction of the $Y$-marginal by $\delta_{Y_{i+1}}$ while keeping both conditional rows $Q_{i}(\cdot\mid y)=q_{\rho}(\cdot\mid y)$ unchanged for every observation, so $Q_{i}K_{\rho}=Q_{i}$ holds on every history. Under $\mathsf{P}_{n}^{*}$, the $Y$-marginals follow a symmetric two-color Pólya urn of initial mass $s_{n}=a+n$, giving $Q_{\infty}Y=T:=2\xi-1$ with a common variable $\xi\sim\operatorname{Beta}(s_{n}/2,s_{n}/2)$ ($E(T^{2})=(s_{n}+1)^{-1}$) and $Q_{\infty}X=\rho T$. For $\widetilde{Q}_{\infty,n}\sim\operatorname{DP}(s_{n}q_{\rho})$, write $T_{X}=\widetilde{Q}_{\infty,n}X$ and $T_{Y}=\widetilde{Q}_{\infty,n}Y$; by Dirichlet aggregation, both marginals $T_{X}$ and $T_{Y}$ have the same law as $T$ (no independence between $T_{X}$ and $T_{Y}$ is needed). Setting $\alpha(\rho)=\{z/(1-\rho^{2})\}^{1/2}\in[z^{1/2},1]$, $\beta(\rho)=\{1-\alpha(\rho)^{2}\}^{1/2}$, and $\Phi_{\rho}(x,y)=(\alpha(\rho)x,\beta(\rho)y)\in\mathbb{R}^{2}$ gives $Q_{n}\Phi_{\rho}=0$, $\operatorname{tr}C_{\Phi_{\rho}}(q_{\rho})=1$, $\sigma_{n}^{2}=n/(a+n+1)>0$, $Z_{n}(\rho)=n^{1/2}(\alpha(\rho)\rho T,\beta(\rho)T)$, $\widetilde{Z}_{n}(\rho)=n^{1/2}(\alpha(\rho)T_{X},\beta(\rho)T_{Y})$, and $\Omega_{n}/\sigma_{n}^{2}=\alpha(\rho)^{2}(1-\rho^{2})=z$ identically across $\rho$.

At the endpoint $\rho=0$, $Z_{n}(0)=n^{1/2}(0,\beta(0)T)$, so every coupling pays at least $n\alpha(0)^{2}E(T_{X}^{2})=z\sigma_{n}^{2}$ in the first coordinate, while coupling $T=T_{Y}$ eliminates the second-coordinate cost and attains $w(0)=z^{1/2}$. At the opposite endpoint $\rho=(1-z)^{1/2}$, $\beta(\rho)=0$ and $\alpha(\rho)=1$, so pairing $T=T_{X}$ gives $\mathcal{W}_{n}\leq(1-\rho)\sigma_{n}$ and hence $w\{(1-z)^{1/2}\}=1-(1-z)^{1/2}$ by Equation (3.5) of the main paper. Along this scalar upper boundary $z=1-\rho^{2}$, $\Omega_{n}/(\sigma_{n}\mathcal{W}_{n})=1+\rho\to 2$ as $\rho\uparrow 1$, and letting $n\to\infty$ sends $\sigma_{n}\uparrow 1=\sup_{(x,y)\in E}\|\Phi_{\rho}(x,y)\|$, showing that the uniform $2B$ coefficient is likewise sharp.

For continuity on the compact interval $[0,(1-z)^{1/2}]$, realizing $Z_{n}(\rho)=n^{1/2}(\alpha(\rho)\rho T,\beta(\rho)T)$ with the same Beta variable $\xi$ across all $\rho$ yields continuity of $\rho\mapsto\mathcal{L}_{n}^{*}\{Z_{n}(\rho)\}$ in $\mathsf{W}_{2}$ directly from $L^{2}$ convergence. For $\widetilde{Z}_{n}(\rho)$, all four Dirichlet parameters $s_{n}q_{\rho}(x,y)$ lie in $[c_{-},s_{n}]$ with $c_{-}=s_{n}\{1-(1-z)^{1/2}\}/4>0$, so the simplex densities are dominated by a constant multiple of the integrable $\operatorname{Dirichlet}(c_{-},c_{-},c_{-},c_{-})$ density. Dominated convergence gives total-variation continuity of $\mathcal{L}(\widetilde{Q}_{\infty,n})$ in $\rho$; because $(\mu,\rho)\mapsto n^{1/2}(\alpha(\rho)\mu X,\beta(\rho)\mu Y)$ is continuous and uniformly bounded on $\mathcal{P}(E)\times[0,(1-z)^{1/2}]$, $\rho\mapsto\mathcal{L}_{n}^{*}\{\widetilde{Z}_{n}(\rho)\}$ is also $\mathsf{W}_{2}$-continuous. By the triangle inequality, $\rho\mapsto w(\rho)$ is continuous on $[0,(1-z)^{1/2}]$, so the intermediate value theorem fills $[1-(1-z)^{1/2},z^{1/2}]$ and realizes every $(w,z)\in\mathcal{R}$ as both the rule and feature vary.

##### Equality criterion on the lower transport boundary

Fix a starting history $x_{1:n}\in E^{n}$ ($n\geq 1$), subtract $Q_{n}\Phi$ so that $Q_{n}\Phi=0$, and work in unscaled coordinates with $V_{i}=M_{i}\Phi$, $V=V_{n}$, $U=\Theta_{\infty}$, $A=\operatorname{Cov}_{n}^{*}(U)$, and $D=\operatorname{Cov}_{n}^{*}(V-U)=\operatorname{Cov}_{n}^{*}(V)-A$, so $\operatorname{tr}D=\Omega_{n}/n$. Assuming only $Q_{n}\|\Phi\|^{2}<\infty$, $AD=0$ is equivalent to $U=PV$ almost surely for a deterministic orthogonal projection $P$ on $\mathcal{H}$ (take $P$ onto $\overline{\operatorname{ran}(A)}$, which gives $(I-P)A(I-P)=0$ and $PDP=0$, hence $(I-P)U=0$ and $P(V-U)=0$ almost surely; conversely $U=PV$ places $\operatorname{ran}(A)\subseteq\operatorname{ran}(P)$ and $\operatorname{ran}(D)\subseteq\operatorname{ran}(P)^{\perp}$, giving $AD=0$). Whenever $U=PV$ almost surely, every coupling $(\tilde{V},\tilde{U})$ of $(\mathcal{L}V,\mathcal{L}U)$ satisfies $(I-P)\tilde{U}=0$ almost surely, so $E\|\tilde{V}-\tilde{U}\|^{2}\geq E\|(I-P)\tilde{V}\|^{2}=\operatorname{tr}D$ is matched by $(V,U)$, proving that $AD=0$ suffices for $\mathcal{W}_{n}^{2}=\Omega_{n}$ (including when $A=0$, $D=0$, or $\operatorname{Cov}_{n}^{*}(V)=0$).

Conversely, assume only $Q_{n}\|\Phi\|^{2}<\infty$ (the same fitted second-moment hypothesis as sufficiency) and $\mathcal{W}_{n}^{2}=\Omega_{n}$. Then $(V,U)$ is an optimal coupling with $E\|V\|^{2}<\infty$ and $E\|U\|^{2}<\infty$, so $\operatorname{supp}\mathcal{L}_{n}^{*}(V,U)$ is monotone ($\langle v-v^{\prime},u-u^{\prime}\rangle\geq 0$ for every pair in the support; otherwise swapping $U$-marginals of equal positive mass across small disjoint open neighborhoods via independent cross-pairings strictly reduces $E\|V-U\|^{2}$). Across two independent copies, $\langle V^{(1)}-V^{(2)},U^{(1)}-U^{(2)}\rangle\geq 0$ is integrable by Cauchy–Schwarz; conditioning on $\mathcal{G}_{i}^{(1)}\otimes\mathcal{G}_{i}^{(2)}$ using $E(V\mid\mathcal{G}_{i})=V_{i}$ and $\mathcal{G}_{i}$-measurability of $U$ shows that for each $i\geq n$ the strong support $\Gamma_{i}:=\operatorname{supp}\mathcal{L}_{n}^{*}(V_{i},U)$ is strongly closed and monotone in $\mathcal{H}\times\mathcal{H}$ (requiring no bounded range or weak compactness).

Fix a reachable step $i\geq n$. By invariance, $\mathsf{E}_{n}^{*}Q_{i}\|\Phi\|^{2}=Q_{n}\|\Phi\|^{2}<\infty$, so for $\mathsf{P}_{n}^{*}$-almost every history $H_{i}$, $q:=Q_{i}$ satisfies $q\|\Phi\|^{2}<\infty$; put $s=a+i$ and $S:=\operatorname{supp}(\Phi_{*}q)$, noting that minorization $Q_{i}\geq\{(a+n)/(a+i)\}Q_{n}$ and $\mathsf{E}_{n}^{*}(\Phi_{*}Q_{i})(\operatorname{supp}(\Phi_{*}Q_{n})^{c})=0$ give $S=\operatorname{supp}(\Phi_{*}Q_{n})$ $\mathsf{P}_{n}^{*}$-almost surely. Reconstruct the one-step coupling conditionally given $H_{i}$ via ([A.4](#A1.E4)) with $c=M\Phi$, $y=\Phi(Y)$, and $v=M^{-}\Phi=Wc+(1-W)y$, and draw two fresh copies $u,u^{\prime}$ conditionally independently from the regular conditional law of $U$ given $(H_{i},V_{i}=v)$, using only $(H_{i},v)$ and independent randomization. Then $(v,u),(v,u^{\prime})\in\Gamma_{i}$ almost surely, and since $U=E(V_{i}\mid\mathcal{F}_{\infty})$ while $V_{i}=M^{-}\Phi$ lies in the closed affine span of $S$ almost surely (from $q\|\Phi\|<\infty$), both $u,u^{\prime}$ lie in that closed affine span and $u-u^{\prime}$ belongs to the closed linear span of $S-S$ almost surely.

Fixing $(c,y)$, monotonicity along the affine line $v(w)=y+w(c-y)$ ($w\in(0,1)$) makes the possible values of $\langle c-y,\cdot\rangle$ on sections of $\Gamma_{i}$ nondecreasing in $w$, so sections with more than one value correspond to pairwise disjoint nonempty open intervals and occur at most countably often. Because $W\sim\operatorname{Beta}(s,1)$ has a continuous law independent of $(c,y)$ given $H_{i}$, Fubini applied to the measurable event $\{\langle c-y,u-u^{\prime}\rangle\neq 0\}$ gives $\langle c-y,u-u^{\prime}\rangle=0$ almost surely, hence $\langle v-y,u-u^{\prime}\rangle=0$ almost surely.

By Dirichlet conjugacy (Ferguson, [1973](#bib.bib25), Proposition 4 and Theorem 1), $Y\mid(H_{i},M^{-})\sim M^{-}$; because $(u,u^{\prime})$ uses only $(H_{i},M^{-}\Phi)$ and independent randomization, conditioning solely on $(H_{i},M^{-},u,u^{\prime})$ (without conditioning on $W$ or $M$) preserves $Y\mid(H_{i},M^{-},u,u^{\prime})\sim M^{-}$. Disintegrating $\langle v-\Phi(Y),u-u^{\prime}\rangle=0$ over $(H_{i},M^{-},u,u^{\prime})$ places full $(\Phi_{*}M^{-})$-mass on the strongly closed set $\{y\in\mathcal{H}:\langle v-y,u-u^{\prime}\rangle=0\}$, which therefore contains $\operatorname{supp}(\Phi_{*}M^{-})=S$ (almost surely by the two-cell Beta law (Ferguson, [1973](#bib.bib25), proof of Proposition 1) on a countable open basis $\mathcal{O}$ of $\mathcal{H}$). Hence $\langle y_{1}-y_{0},u-u^{\prime}\rangle=0$ for all $y_{0},y_{1}\in S$, forcing $u=u^{\prime}$ almost surely. Thus $U$ is almost surely a Borel function of $(H_{i},V_{i})$ (e.g., $E(U\mid H_{i},V_{i})$) and hence of $(H_{i},M^{-})$.

Next, in ([A.4](#A1.E4)), independence of $(W,M)$ from $(X,Y)$ given $H_{i}$ yields $M^{-}\perp X\mid(H_{i},Y)$. For any Borel $B\subseteq E$ with $q(B)>0$, put $k_{B}(y):=\Pr(X\in B\mid H_{i},Y=y)$, so $qk_{B}=q(B)>0$ (as $Y\sim q$ given $H_{i}$) and $q(\{k_{B}>1/m\})>0$ for some integer $m\geq 1$; the two-cell Beta law (Ferguson, [1973](#bib.bib25), proof of Proposition 1) then gives $\Pr(X\in B\mid H_{i},M^{-})=M^{-}k_{B}\geq m^{-1}M^{-}(\{k_{B}>1/m\})>0$ almost surely. Because $U$ is almost surely a function of $(H_{i},M^{-})$, every event $E_{U}$ with $\Pr(U\in E_{U}\mid H_{i})>0$ satisfies rectangular positivity $\Pr(U\in E_{U},\,X\in B\mid H_{i})=E[1_{\{U\in E_{U}\}}M^{-}k_{B}\mid H_{i}]>0$ (without assuming mutual absolute continuity). Let $S_{U}:=\operatorname{supp}\mathcal{L}_{n}^{*}(U)$ denote the fixed restart support. By induction on $i\geq n$, assume $\operatorname{supp}\mathcal{L}(U\mid H_{i})=S_{U}$ $\mathsf{P}_{n}^{*}$-almost surely (immediate at $i=n$). For each $O\in\mathcal{O}$ meeting $S_{U}$, rectangular positivity forces $q(\{x:\Pr(U\in O\mid H_{i},X=x)=0\})=0$; for each $O\in\mathcal{O}$ disjoint from $S_{U}$, $\Pr(U\in O\mid H_{i})=0$ gives $\Pr(U\in O\mid H_{i},X=x)=0$ for $q$-almost every $x$. Intersecting over the countable basis $\mathcal{O}$ yields $\operatorname{supp}\mathcal{L}(U\mid H_{i+1})=S_{U}$ $\mathsf{P}_{n}^{*}$-almost surely, and induction over $i\geq n$ gives $\operatorname{supp}\mathcal{L}(U\mid H_{i},X)=S_{U}$ simultaneously at $\mathsf{P}_{n}^{*}$-almost every reachable row $(H_{i},X)$ (making no assertion on unreachable rows).

For each step $i\geq n$, reconstruct the chain by drawing $H_{i}$ under $\mathsf{P}_{n}^{*}$, forming $(X,W,M,R,Y,M^{-},M^{+})$ conditionally via ([A.4](#A1.E4)), and generating the suffix $(X_{j+1},M_{j+1})_{j\geq i+1}$ from $(H_{i+1},M^{+})$ via the Markov kernels $\mu_{j}$, conditionally independently of $(W,M,R,Y)$ given $(H_{i+1},M^{+})$, so $Y\mid(H_{i},X,W,M,R,U)\sim R$. Conditioning on $\mathsf{P}_{n}^{*}$-almost every reachable row $(H_{i},X=x)$, we have $q\|\Phi\|^{2}<\infty$, $K_{i}(H_{i},x,\cdot)\|\Phi\|^{2}<\infty$, $\operatorname{supp}\mathcal{L}(U\mid H_{i},X=x)=S_{U}$, and $\operatorname{supp}(\Phi_{*}R)=S_{x}:=\operatorname{supp}\{\Phi_{*}K_{i}(H_{i},x,\cdot)\}$ almost surely (again by the two-cell Beta law on $\mathcal{O}$). Because $\Gamma_{i}$ is strongly closed and $(WM\Phi+(1-W)\Phi(Y),U)\in\Gamma_{i}$ almost surely, disintegrating over $(W,M,R,U)$ given $(H_{i},X=x)$ yields a single probability-one event on which $(wc+(1-w)y,u)\in\Gamma_{i}$ simultaneously for every $y\in S_{x}$ (with $w=W$, $c=M\Phi$, $u=U$).

Fix any $y_{0},y_{1}\in S_{x}$ and put $d=y_{1}-y_{0}$ and $b=wc+(1-w)y_{0}$. Comparing opposite endpoints for any two realizing triples $(w,c,u)$ and $(w^{\prime},c^{\prime},u^{\prime})$ on this full-measure event yields

$$
\min(1-w,\,1-w^{\prime})\,\bigl{|}\langle d,u-u^{\prime}\rangle\bigr{|}\leq\langle b-b^{\prime},\,u-u^{\prime}\rangle.
$$

Taking $(w^{\prime},c^{\prime})=(w,c)$ with $w\in(0,1)$ shows $\langle d,u\rangle=\langle d,u^{\prime}\rangle$, so disintegration gives a Borel function $F(w,c)$ such that $\langle d,U\rangle=F(W,M\Phi)$ almost surely given $(H_{i},X=x)$. Under this conditioning $(W,M\Phi)$ has law $\operatorname{Beta}(s,1)\otimes\nu$, where $\nu:=\mathcal{L}(M\Phi\mid H_{i})$. Call $(w,c)$ good if the regular conditional law of $U$ given $(W,M\Phi)=(w,c)$ in this row assigns probability one to the set of $u$ with $\langle d,u\rangle=F(w,c)$ and $(b+(1-w)(y-y_{0}),u)\in\Gamma_{i}$ for both $y\in\{y_{0},y_{1}\}$. These pairs form a Borel set of full product measure.

Along any affine segment $t\mapsto(w(t),c(t))$ ($t\in[t_{0},t_{m}]$) with $b(t)=b_{*}+te$, $1-w(t)\geq\eta>0$, good endpoints $t_{0}<t_{m}$, and dense good parameters in $[t_{0},t_{m}]$, pick good partitions $t_{0}<t_{1}<\cdots<t_{m}$ of mesh $\delta\downarrow 0$ with realizing $u_{j}$ at $t_{j}$ (holding the finite endpoint values $u_{0},u_{m}$ fixed): monotonicity makes $\langle e,u_{j}\rangle$ nondecreasing, so summing the comparison bound gives $\eta|F(w(t_{m}),c(t_{m}))-F(w(t_{0}),c(t_{0}))|\leq\delta\langle e,u_{m}-u_{0}\rangle\to 0$, forcing $F$ to agree at both endpoints. By Fubini on $(0,1)$, applying this segment argument in $w$ removes $w$ and gives $F(W,M\Phi)=f(M\Phi)$ almost surely for a Borel $f$.

Choose one good $w\in(0,1)$ for which $(w,c)$ is good and $F(w,c)=f(c)$ for $\nu$-almost every $c$. By the stick-breaking representation of $\operatorname{DP}(sq)$ (Sethuraman, [1994](#bib.bib60), (2.1), (3.1)–(3.2), and Theorem 3.4), a draw $C\sim\nu$ satisfies $C=(1-r)C^{\prime}+rZ$ with independent $C^{\prime}\sim\nu$, $Z\sim\Phi_{*}q$, and $r\sim\operatorname{Beta}(1,s)$, and the full stick series $C=\sum_{j=1}^{\infty}p_{j}Z_{j}$ converges absolutely in $\mathcal{H}$ almost surely because $q\|\Phi\|<\infty$. Along $r\mapsto c(r)=(1-r)C^{\prime}+rZ$, $b(r)=wc(r)+(1-w)y_{0}$ is affine with $1-w>0$ fixed; by Fubini, for almost every $(C^{\prime},Z)$ the pair $(w,c(r))$ is good with $F(w,c(r))=f(c(r))$ for Lebesgue-almost every $r\in(0,1)$ and at $r=0$ (since $c(0)=C^{\prime}\sim\nu$). The affine-segment argument between $0$ and each good $r\in(0,1)$ yields $f(C)=f(C^{\prime})$ almost surely. Iterating in the i.i.d. stick sequence $((r_{j},Z_{j}))_{j\geq 1}$ deletes every finite initial block, so $f(C)$ agrees almost surely with a function of the residual stick mean from indices $j>k$ for every $k\geq 1$; Kolmogorov’s zero–one law therefore forces $f(C)=\kappa$ almost surely for a deterministic constant $\kappa\in\mathbb{R}$.

Thus $\langle d,U\rangle=\kappa$ almost surely given $(H_{i},X=x)$, so the strongly closed hyperplane $\{u\in\mathcal{H}:\langle d,u\rangle=\kappa\}$ contains $\operatorname{supp}\mathcal{L}(U\mid H_{i},X=x)=S_{U}$. Hence $\langle d,U\rangle=\kappa$ unconditionally $\mathsf{P}_{n}^{*}$-almost surely, and centering $EU=0$ gives $\kappa=0$ and $Ad=0$. Because the reachable row $(H_{i},x)$ and its simultaneous support event were fixed before choosing $y_{0},y_{1}\in S_{x}$, this holds for all $y_{0},y_{1}\in S_{x}$ (equivalently on a countable dense subset of $S_{x}$ and by continuity of $A$). Writing $\nu_{x}=\Phi_{*}K_{i}(H_{i},x,\cdot)$ and $\operatorname{Cov}_{Y\sim K_{i}(H_{i},x,\cdot)}\{\Phi(Y)\}=\frac{1}{2}\iint_{S_{x}\times S_{x}}(y_{1}-y_{0})\otimes(y_{1}-y_{0})\,\nu_{x}(dy_{0})\nu_{x}(dy_{1})$ yields $A\mathcal{D}_{i}=0$ $\mathsf{P}_{n}^{*}$-almost surely; for every $h\in\mathcal{H}$, the nonnegative series $\langle Ah,DAh\rangle=\sum_{i=n}^{\infty}\langle Ah,\mathsf{E}_{n}^{*}\mathcal{D}_{i}Ah\rangle/\{(a+i+1)(a+i+2)\}$ therefore vanishes, giving $DAh=0$ and (taking adjoints) $AD=0$. This establishes necessity under $Q_{n}\|\Phi\|^{2}<\infty$ alone at each fixed restart $n\geq 1$.

Necessity uses the chained Dirichlet coupling. A generic martingale projection need not suffice. For $V\sim\operatorname{Unif}[-1,1]$ and threshold $c=0$, the conditional expectation $U=E(V\mid 1_{\{V>0\}})=\frac{1}{2}\operatorname{sgn}(V)$ has $A=\operatorname{Var}(U)=1/4>0$ and $D=\operatorname{Var}(V-U)=1/12>0$, yet $U$ is nondecreasing in $V$, so $(V,U)$ is comonotone and achieves $\mathsf{W}_{2}^{2}(\mathcal{L}V,\mathcal{L}U)=E(V-U)^{2}$ with $AD>0$. In particular, for any scalar feature ($\mathcal{H}=\mathbb{R}$) with $Q_{n}f^{2}<\infty$, $\mathcal{W}_{n}^{2}=\Omega_{n}$ holds if and only if either $\Omega_{n}(f)=0$ (zero loss) or $\operatorname{Var}_{n}^{*}(\Theta_{\infty})=0$ (frozen terminal feature), so attaining interior lower-edge points $0<w^{2}=z<1$ in $\mathcal{R}$ requires $\dim\mathcal{H}\geq 2$.

<a id="A1.SS3"></a>

### A.3 A bounded-increment Hilbert martingale limit

We record the classical martingale limit used below. Consider finite rows of real martingale differences $(\xi_{nj})_{j}$. Suppose that $\max_{j}|\xi_{nj}|\leq b_{n}\to 0$, that their predictable variance sum $A_{n}$ is bounded above by a deterministic constant $M$, and that $A_{n}\to\sigma^{2}$ in probability. Then

<a id="A1.E10"></a>

$$
\sum_{j}\xi_{nj}\Rightarrow N(0,\sigma^{2}).
\tag{A.10}
$$

For $\sigma^{2}>0$, this is the martingale-array central limit theorem of Billingsley ([1995](#bib.bib16), Theorem 35.12): the bound $b_{n}\to 0$ makes its Lindeberg sum zero eventually for each positive threshold, and $A_{n}\to\sigma^{2}$ is its predictable-variance condition. The theorem permits the probability space to vary with $n$, and we extend each finite row by zeros. If $\sigma^{2}=0$, boundedness of $A_{n}$ gives $EA_{n}\to 0$, so martingale orthogonality proves convergence in $L^{2}$. Cramér–Wold gives the finite-dimensional assertion.

For random elements $V_{n}$ of a separable Hilbert space $\mathcal{H}$, convergence in law of every finite-dimensional projection to the corresponding projection of a centered Gaussian element extends to weak convergence in $\mathcal{H}$ if, for increasing finite-rank orthogonal projections $P_{m}$ with dense union,

<a id="A1.E11"></a>

$$
\lim_{m\to\infty}\limsup_{n\to\infty}E\left\|(I-P_{m})V_{n}\right\|^{2}=0.
\tag{A.11}
$$

Indeed, Markov’s inequality and a diagonal choice of projections give sets with uniformly small projection tails; intersecting these with a norm bound gives relatively compact subsets of the Hilbert space. Finite-dimensional convergence and tightness identify the Gaussian limit.

##### Continuation estimates

For the invariant recursion ([A.2](#A1.E2)) and every bounded measurable $g$, martingale orthogonality and Doob’s inequality give

<a id="A1.E12"></a>

$$
\mathsf{E}_{n}^{*}\sup_{k\geq n}|Q_{k}g-Q_{n}g|^{2}\leq 4\|g\|_{\infty}^{2}\sum_{k\geq n}\gamma_{k+1}^{2}\leq\frac{4\|g\|_{\infty}^{2}}{a+n}.
\tag{A.12}
$$

<a id="A1.SS4"></a>

### A.4 The conditional Gaussian limit and future occupation

We now prove Lemma 3.2 of the main paper. Let $\mathsf{S}$ be an external law on observed histories, and assume, for a fixed probability measure $P$ on $E$,

<a id="A1.E13"></a>

$$
\|C(Q_{n})-C(P)\|_{1}\longrightarrow 0\quad\text{in }\mathsf{S}\text{-probability}.
\tag{A.13}
$$

This follows from total-variation consistency of $Q_{n}$ when $\Phi$ is bounded Borel. It also follows from weak consistency $Q_{n}\Rightarrow P$ under any compatible Polish metric on $E$ when $\Phi$ is bounded and $P$-almost everywhere continuous: along any deterministic weakly convergent sequence $q_{n}\Rightarrow P$, Skorokhod’s representation theorem (Kallenberg, [2021](#bib.bib44), Theorem 5.31) places $Y_{n}\sim q_{n}$ and $Y\sim P$ on a common probability space with $Y_{n}\to Y$ almost surely, so $\Phi(Y_{n})\to\Phi(Y)$ in $\mathcal{H}$ and $\Phi(Y_{n})\otimes\Phi(Y_{n})\to\Phi(Y)\otimes\Phi(Y)$ in trace norm almost surely, and dominated convergence ($\|\Phi\|\leq B$, $\|\Phi\otimes\Phi\|_{1}\leq B^{2}$) yields $\|C(q_{n})-C(P)\|_{1}\to 0$.

Let $G_{P}$ be the centered Hilbert Gaussian with covariance $C(P)$, and write $Z_{n}=n^{1/2}\{\Theta_{\infty}-m(Q_{n})\}$. Under ([A.13](#A1.E13)), the following conditions are equivalent, with all convergences in $\mathsf{S}$-probability:

<a id="A1.E14"></a>

$$
\begin{split}&d_{\mathrm{BL},\mathcal{H}}\!\left\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}(G_{P})\right\}\to 0;\\
&\mathsf{W}_{2,\mathcal{H}}\!\left\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}(G_{P})\right\}\to 0;\\
&\Omega_{n}\to 0;\\
&\frac{1}{n}\mathsf{E}_{n}^{*}\sum_{i=n}^{\lfloor\kappa n\rfloor}1\{\mathfrak{d}_{i}>t\}\to 0\quad\text{for every fixed }\kappa>1,\ t>0.\end{split}
\tag{A.14}
$$

Here $\mathsf{W}_{2,\mathcal{H}}$ is quadratic Wasserstein distance between laws on $\mathcal{H}$. Testing integer $\kappa\geq 2$ and positive rational $t$ suffices in the last condition. These are conditional terminal-law assertions; the sampling law of the center requires a separate argument.

For a fixed regular conditional kernel $K$, Berti, Pratelli and Rigo ([2021](#bib.bib10), Theorem 1 and Example 1) obtain a conditional Gaussian limit in probability for bounded scalar features under the working law. Our weights have $1-q_{i}=(a+i+1)^{-1}$ in their notation, so their condition (10) holds with both constants one. Their variance is $\operatorname{Var}_{Q_{\infty}}(Kf)$, leaving only the variation among partition means in their Example 2.

At these weights the almost sure conditional limit follows for each fixed bounded Borel $f:E\to\mathbb{R}$ from Berti et al. ([2011](#bib.bib12)). Work under the exchangeable law $\mathsf{R}$ and write $M=Q_{\infty}$. For any fixed bounded Borel $g$, $Q_{k}g=E_{\mathsf{R}}(Mg\mid\mathcal{F}_{k})\to Mg$ almost surely. Since $Q_{k}K=Q_{k}$, the increments $d_{k}=Q_{k}f-Q_{k-1}f=\{Kf(X_{k})-Q_{k-1}f\}/(a+k)$ satisfy $|kd_{k}|\leq 2\|f\|_{\infty}$ and

$$
E_{\mathsf{R}}(k^{2}d_{k}^{2}\mid\mathcal{F}_{k-1})=\{k/(a+k)\}^{2}\operatorname{Var}_{Q_{k-1}}(Kf)\to V=\operatorname{Var}_{M}(Kf)\quad\text{almost surely}.
$$

Their Lemma 2 applied to $k^{2}d_{k}^{2}$ gives $n\sum_{k\geq n}d_{k}^{2}\to V$ almost surely. Their Proposition 1 now applies to the bounded predictors $Q_{k}f$ of $f(X_{k+1})$. The conditional law of $n^{1/2}(Mf-Q_{n}f)$ given $\mathcal{F}_{n}$ converges weakly to $N(0,V)$ almost surely, including when $V=0$.

For the empirical error, the summand in their Theorem 1(b) is the square of

$$
f(X_{k})-Q_{k-1}f-kd_{k}=f(X_{k})-Kf(X_{k})+ad_{k}.
$$

Given $M$, the observations are independent with law $M$. Since $d_{k}=O(k^{-1})$, the average of these squares tends almost surely to $M\{(f-Kf)^{2}\}=\operatorname{Var}_{M}(f)-V$. Indeed, $M$ mixes rows of $K$ on each of which $Kf$ is almost surely constant ([Section A.2](#A1.SS2)), so $M(fKf)=M\{(Kf)^{2}\}$ and $M(Kf)=Mf$. The bound on $kd_{k}$ gives condition (a), and the martingale property gives their (3). Thus $n^{1/2}(\mathbb{P}_{n}-Q_{n})f$ converges stably under $\mathsf{R}$ to $N\{0,\operatorname{Var}_{M}(f)-V\}$. For $f=1_{A}$ both limits are stated in Chorbadzhiyska, Sariev and Savov ([2026](#bib.bib19), Supplementary Material, Theorem B.1). These scalar weak limits alone do not address sampling under $P^{\infty}$ or continuation from arbitrary prescribed histories.

A reduction in variance also occurs with adaptive kernels. Consider Newton’s recursion in Fortini and Petrone ([2020](#bib.bib30), Section 3 and Theorems 5 and 7). For a mixing law $H$ and sampling distributions $F_{\theta}$, draw $\theta\sim H$ and then two observations independently from $F_{\theta}$. Symmetry makes $HF=\int F_{\theta}\,H(d\theta)$ invariant for the conditional law $K_{H}$ of the second given the first. Under their assumptions with harmonic gains and limiting mixing law $G$, the conditional limit has variance $\operatorname{Var}_{GF}(K_{G}f)$ for a bounded feature $f$. Indeed, approximate $\theta\mapsto F_{\theta}f$ uniformly by simple functions in their finite-dimensional result. By orthogonality the error in the scaled martingale tail has second moment bounded by the squared approximation error times $n\sum_{i\geq n}(a+i+1)^{-2}$.

On a single working path, Crimaldi ([2009](#bib.bib21), Theorem 2.2 and Corollary 2.4) obtains a scalar conditional Gaussian limit by controlling the realized tail sum of squared martingale differences. For exchangeable sequences and continuity sets, Fortini and Petrone ([2023](#bib.bib32), Theorem 3.1) use an integrable envelope on scaled predictive increments and a positive limiting sum of scaled squared increments; their Section 4 notes that this result also holds for c.i.d. sequences. On a finite grid, Fortini and Petrone ([2025](#bib.bib33), arXiv:2402.10126v2, Proposition 2.6) assume convergence of the scaled conditional covariance of each new predictive increment to a positive definite matrix for c.i.d. data. Recurrent full freezes make this covariance zero along a subsequence even when the normalized tail sum has a positive limit. The martingale array method of Crimaldi ([2009](#bib.bib21), Theorem A.1) suggests another approach to restarted continuations. One can condition each row on the whole observed sequence and simulate it using only its prefix. The realized variation and the Hilbert-space tails then need separate control. Here the observed histories can follow a different law. We ask when the limiting covariance is the full sampling covariance, including in directions of zero variance.

Sufficiency rests on the Dirichlet comparison of [Section A.2](#A1.SS2): once $\Omega_{n}\to 0$, the continuation law is close in quadratic Wasserstein distance to the same-start Dirichlet law, whose Gaussian limit we record first.

For the ordinary Dirichlet posterior and a fixed bounded scalar feature, Ray and van der Vaart ([2021](#bib.bib56), Theorem 1) give convergence of conditional Laplace transforms uniformly over individual projections in a suitable class. A singleton is Glivenko–Cantelli and a constant envelope satisfies their moment conditions for a finite base measure. Here the bases may vary with $n$ without arising from an empirical measure. Even so, the scalar limit follows from the fixed-base bridge theorem of James ([2008](#bib.bib43), Theorem 4.2). Indeed, for $D_{s}\sim\operatorname{DP}\{s\,\mathrm{Unif}[0,1]\}$ the process $Z_{s}(t)=s^{1/2}\{D_{s}([0,t])-t\}$ converges to a Brownian bridge on the class of initial intervals. For noninteger $s$, adding to the gamma measure of integer mass parameter $\lfloor s\rfloor$ an independent one of mass parameter $r=s-\lfloor s\rfloor$ before normalization gives it a weight of second moment $r(r+1)/\{s(s+1)\}$, negligible even after scaling the weight by $s^{1/2}$.

For $|f|\leq b$, write $F$ for the distribution function of $f$ under $q$. Pushing $D_{s}$ forward by the generalized quantile of $F$ and integrating over levels give, for $M\sim\operatorname{DP}(sq)$,

$$
s^{1/2}(Mf-qf)\ \stackrel{{\scriptstyle d}}{{=}}\ -\int_{-b}^{b}Z_{s}\{F(y)\}\,dy.
$$

This identity allows atoms. Right-endpoint Riemann sums are $2b$-Lipschitz in the uniform norm independently of $F$ and converge to the integral for each of the two time-changed paths, which are right continuous with left limits. Thus the bounded Lipschitz approximation by the corresponding Brownian bridge integral holds uniformly as $F$ varies with $s$. Integration of the bridge covariance gives the law $N\{0,\operatorname{Var}_{q}(f)\}$ for this integral.

More directly, Torrisi ([2023](#bib.bib63), Theorem 4.1(ii)) gives all fixed finite-dimensional projections, including singular limits. Push the base forward to the chosen coordinates and take $h_{j}=s^{1/2}\langle u_{j},\Phi-m(q)\rangle$ for directions $u_{j}$ and $\|\Phi\|\leq B$. Then the covariance in (4.3) is $\langle u_{i},C(q)u_{j}\rangle$, and the term in (4.4) is at most $8B^{3}\|u_{j}\|^{3}s^{-1/2}$. We give the short gamma argument below to show where trace-norm control enters the passage to quadratic Wasserstein distance in $\mathcal{H}$.

<a id="A1.Thmtheorem2"></a>

**Lemma A.2 .**

*Let $\Phi:E\to\mathcal{H}$ be Borel with $\sup_{x}\|\Phi(x)\|\leq B$. Let $q_{n}$ be probability measures on $E$, let $s_{n}\to\infty$, and let $M_{n}\sim\operatorname{DP}(s_{n}q_{n})$. Put $V_{n}=s_{n}^{1/2}\{M_{n}\Phi-m(q_{n})\}$. If $\|C(q_{n})-C\|_{1}\to 0$ for a trace-class operator $C$, then*

$$
\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}(V_{n}),N_{\mathcal{H}}(0,C)\}\longrightarrow 0.
$$

**Proof.**

Suppress the index in $s=s_{n}$ and $q=q_{n}$. For every bounded Borel $g:E\to\mathbb{R}$, $E(M_{n}g)=qg$ and $\operatorname{Var}(M_{n}g)=\operatorname{Var}_{q}(g)/(s+1)$: for simple $g$ these are the moment formulas on a finite partition, and uniform approximation gives the bounded case (Ferguson, [1973](#bib.bib25), Theorems 3–4). Summing over the coordinates of an orthonormal basis, for every orthogonal projection $\Pi$ on $\mathcal{H}$,

<a id="A1.E15"></a>

$$
E\|\Pi V_{n}\|^{2}=\frac{s}{s+1}\operatorname{tr}\{\Pi C(q)\Pi\}.
\tag{A.15}
$$

Fix $u\in\mathcal{H}$ and put $g=\langle u,\Phi-m(q)\rangle$, so that $qg=0$, $\|g\|_{\infty}\leq 2B\|u\|$, and $qg^{2}=\langle u,C(q)u\rangle$. Choose a simple Borel function $h=\sum_{k}c_{k}1_{A_{k}}$ on a finite Borel partition $(A_{k})$ with $qh=0$ and $\|g-h\|_{\infty}\leq 2/s$; centering a uniform simple approximation of $g$ achieves this. The vector $(M_{n}(A_{k}))_{k}$ has the Dirichlet distribution with parameters $sq(A_{k})$, so it can be realized as $(G_{k}/G)_{k}$ with independent $G_{k}\sim\operatorname{Gamma}(sq(A_{k}),1)$, where $G_{k}=0$ for cells of zero mass, and $G=\sum_{k}G_{k}\sim\operatorname{Gamma}(s,1)$. Hence

$$
s^{1/2}M_{n}h=\frac{T_{n}}{G/s},\qquad T_{n}=s^{-1/2}\sum_{k}c_{k}G_{k},\qquad
Ee^{itT_{n}}=\exp\Bigl{\{}-s\,q\log\bigl{(}1-iths^{-1/2}\bigr{)}\Bigr{\}}.
$$

Since $|{-\log(1-w)}-w-w^{2}/2|\leq|w|^{3}$ for complex $|w|\leq 1/2$ and $qh=0$, for each fixed real $t$,

$$
-s\,q\log\bigl{(}1-iths^{-1/2}\bigr{)}=-\frac{t^{2}}{2}\,qh^{2}+O\bigl{(}|t|^{3}\|h\|_{\infty}^{3}s^{-1/2}\bigr{)}.
$$

Moreover, $|qh^{2}-qg^{2}|\leq\|g-h\|_{\infty}(\|g\|_{\infty}+\|h\|_{\infty})\to 0$ and $qg^{2}\to\langle u,Cu\rangle$, while $G/s\to 1$ in probability. Slutsky’s theorem gives $s^{1/2}M_{n}h\Rightarrow N(0,\langle u,Cu\rangle)$, and $E|s^{1/2}M_{n}(g-h)|^{2}\leq\|g-h\|_{\infty}^{2}\to 0$ by the variance formula. Therefore $\langle u,V_{n}\rangle=s^{1/2}M_{n}g\Rightarrow N(0,\langle u,Cu\rangle)$ for every $u\in\mathcal{H}$, which is convergence of all finite-dimensional projections.

Let $P_{m}$ project onto the first $m$ vectors of an orthonormal basis. By ([A.15](#A1.E15)) and trace-norm convergence, $\limsup_{n}E\|(I-P_{m})V_{n}\|^{2}\leq\operatorname{tr}\{(I-P_{m})C(I-P_{m})\}$, which tends to zero as $m\to\infty$. The criterion ([A.11](#A1.E11)) gives $V_{n}\Rightarrow N_{\mathcal{H}}(0,C)$. Finally, $E\|V_{n}\|^{2}=\{s/(s+1)\}\operatorname{tr}C(q)\to\operatorname{tr}C$, the second moment of the limit. Weak convergence together with convergence of second moments is equivalent to quadratic Wasserstein convergence on a separable Hilbert space. ∎

##### Sufficiency

Suppose ([A.13](#A1.E13)) and $\Omega_{n}\to 0$. By the subsequence principle, consider any deterministic sequence of starting histories along which both convergences hold. Under the path coupling of [Section A.2](#A1.SS2), $\widetilde{Z}_{n}=n^{1/2}\{\widetilde{Q}_{\infty,n}\Phi-m(Q_{n})\}$ with $\widetilde{Q}_{\infty,n}\sim\operatorname{DP}\{(a+n)Q_{n}\}$. [Lemma A.2](#A1.Thmtheorem2), applied with $s_{n}=a+n$ and $q_{n}=Q_{n}$, and $n/(a+n)\to 1$ give $\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}_{n}^{*}(\widetilde{Z}_{n}),\mathcal{L}(G_{P})\}\to 0$. The exact coupling cost ([A.9](#A1.E9)) bounds $\mathsf{W}_{2,\mathcal{H}}^{2}\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})\}$ by $\Omega_{n}$, so the triangle inequality yields

$$
\mathsf{W}_{2,\mathcal{H}}\!\left\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}(G_{P})\right\}\leq\Omega_{n}^{1/2}+\mathsf{W}_{2,\mathcal{H}}\!\left\{\mathcal{L}_{n}^{*}(\widetilde{Z}_{n}),\mathcal{L}(G_{P})\right\}\longrightarrow 0.
$$

Quadratic Wasserstein convergence implies bounded-Lipschitz convergence, and the subsequence argument proves both in external probability.

##### Necessity and second moments

Suppose the conditional laws of $Z_{n}$ converge weakly to $G_{P}$, and consider a deterministic sequence of starting histories along which this convergence and ([A.13](#A1.E13)) hold. Portmanteau applied to the nonnegative continuous squared norm gives the lower bound in

$$
\operatorname{tr}C(P)\leq\liminf_{n}\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}\leq\limsup_{n}\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}\leq\lim_{n}\frac{n}{a+n+1}\operatorname{tr}C(Q_{n})=\operatorname{tr}C(P).
$$

The upper bound follows from $\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}=\sigma_{n}^{2}-\Omega_{n}$ (Equation (3.4) of the main paper) and $\Omega_{n}\geq 0$. Hence the second moments converge and $\Omega_{n}\to 0$. Weak convergence together with convergence of second moments is equivalent to quadratic Wasserstein convergence on a separable Hilbert space. The subsequence principle gives both conclusions in external probability. Together with sufficiency, this proves the first three equivalences in ([A.14](#A1.E14)).

##### A uniform fourth-moment bound

For the other continuation limits used below, we also retain a direct uniform-integrability bound. Write the scaled terminal fluctuation as a sum of Hilbert martingale differences,

<a id="A1.E16"></a>

$$
Z_{n}=n^{1/2}\{\Theta_{\infty}-m(Q_{n})\}=\sum_{i=n}^{\infty}\xi_{ni},\qquad\xi_{ni}=n^{1/2}\gamma_{i+1}\{K_{i}\Phi(X_{i+1})-m(Q_{i})\},
\tag{A.16}
$$

so that $\|\xi_{ni}\|\leq b_{ni}:=2Bn^{1/2}\gamma_{i+1}$ and $A=\sum_{i\geq n}b_{ni}^{2}\leq 4B^{2}$. First, for any partial sum $S$ of a separable-Hilbert martingale and next martingale difference $\xi$ with deterministic norm bound $\|\xi\|\leq b$, the nonnegative upper bound $0\leq\|S+\xi\|^{2}\leq\|S\|^{2}+b^{2}+2\langle S,\xi\rangle$ squares to $\|S+\xi\|^{4}\leq\|S\|^{4}+2b^{2}\|S\|^{2}+b^{4}+4(\|S\|^{2}+b^{2})\langle S,\xi\rangle+4\langle S,\xi\rangle^{2}$. Applying $4\langle S,\xi\rangle^{2}\leq 4b^{2}\|S\|^{2}$ and conditional centering gives

<a id="A1.E17"></a>

$$
E\|S+\xi\|^{4}\leq E\|S\|^{4}+6b^{2}E\|S\|^{2}+b^{4}.
\tag{A.17}
$$

Starting from $S_{0}=0$ with deterministic increment bounds $\|\xi_{k}\|\leq b_{k}$, martingale orthogonality $E\|S_{k-1}\|^{2}\leq\sum_{j<k}b_{j}^{2}$ and summation yield $E\|S_{m}\|^{4}\leq 6\sum_{k=1}^{m}b_{k}^{2}\sum_{j<k}b_{j}^{2}+\sum_{k=1}^{m}b_{k}^{4}=3(\sum_{k=1}^{m}b_{k}^{2})^{2}-2\sum_{k=1}^{m}b_{k}^{4}$, exact on independent symmetric scalar signs of magnitudes $b_{k}$. For ([A.16](#A1.E16)), Fatou’s lemma immediately gives $\mathsf{E}_{n}^{*}\|Z_{n}\|^{4}\leq 3A^{2}\leq 48B^{4}$ from the harmonic increment bounds alone, without using the Dirichlet coupling. This elementary increment estimate remains available for other bounded-increment Hilbert martingales used below.

The same-start Dirichlet coupling of Theorem 3.1 of the main paper sharpens this fourth-moment bound and retains the squared covariance loss. Fix any starting history, write $s=a+n>0$, $q=Q_{n}$, $m=q\Phi$, $X=\Phi-m$, $D=(s+1)(s+2)(s+3)$, and $T=n^{1/2}(M\Phi-m)=n^{1/2}MX$ for the coupled draw $M\sim\operatorname{DP}(sq)$. For any sub-$\sigma$-field $\mathcal{G}\subseteq\mathcal{F}_{\infty}$, set $U=E(T\mid\mathcal{G})$ and $R_{\mathcal{G}}=E(\|T-U\|^{2}\mid\mathcal{G})$. Orthogonality gives $E(\|T\|^{2}\mid\mathcal{G})=\|U\|^{2}+R_{\mathcal{G}}$, so squaring and taking expectations yield the exact slack identity

$$
E\|T\|^{4}-E\|U\|^{4}-(ER_{\mathcal{G}})^{2}=E\operatorname{Var}(\|T\|^{2}\mid\mathcal{G})+\operatorname{Var}(R_{\mathcal{G}})+2E(\|U\|^{2}R_{\mathcal{G}})\geq 0,
$$

and hence $E\|U\|^{4}+(ER_{\mathcal{G}})^{2}\leq E\|T\|^{4}$. At $\mathcal{G}=\mathcal{F}_{\infty}$, Theorem 3.1 of the main paper gives $(U,ER_{\mathcal{G}})=(Z_{n},\Omega_{n})$, while at any finite horizon $\mathcal{G}=\mathcal{F}_{N}$ ($N\geq n$) nested conditional orthogonality gives $U=n^{1/2}(Q_{N}\Phi-m)$ and $ER_{\mathcal{F}_{N}}=\Omega_{n}+\mathsf{E}_{n}^{*}\|Z_{n}-n^{1/2}(Q_{N}\Phi-m)\|^{2}$, so the same upper bound controls finite-horizon forecasts with the remaining forecast variation inside the squared residual.

To evaluate $E\|T\|^{4}$, note that all terms vanish when $n=0$ or $B=0$. Assume $n\geq 1$ and $B>0$, put $Y=MX$, let $X^{\prime},\widetilde{X}$ be independent draws from $\mathcal{L}_{q}(X)$, and write $v=q\|X\|^{2}$, $C=C_{\Phi}(q)$, $c=\operatorname{tr}(C^{2})=E\langle X^{\prime},\widetilde{X}\rangle^{2}$, $w=q\|X\|^{4}$, and $m_{4}=E\|Y\|^{4}$ (finite since $\|Y\|\leq 2B$). By the Dirichlet mixing identity in item 2 of [Section A.2](#A1.SS2), $M$ has the same law as $WM^{\prime}+(1-W)\delta_{\xi^{\prime}}$ with mutually independent $W\sim\operatorname{Beta}(s,1)$, $M^{\prime}\sim\operatorname{DP}(sq)$, and $\xi^{\prime}\sim q$, so $Y$ has the same law as $WY^{\prime}+(1-W)X^{\prime}$ with mutually independent $W\sim\operatorname{Beta}(s,1)$, $Y^{\prime}\stackrel{{\scriptstyle d}}{{=}}Y$, and $X^{\prime}\sim\mathcal{L}_{q}(X)$. Expanding $\|WY^{\prime}+(1-W)X^{\prime}\|^{4}$, independence and centering remove the odd terms, while $\operatorname{Cov}(Y^{\prime})=C/(s+1)$ (Ferguson, [1973](#bib.bib25), Theorems 3–4) gives $E\|Y^{\prime}\|^{2}=v/(s+1)$ and $E\langle Y^{\prime},X^{\prime}\rangle^{2}=E\langle\widetilde{X},X^{\prime}\rangle^{2}/(s+1)=c/(s+1)$, yielding $m_{4}=E(W^{4})m_{4}+E\{(1-W)^{4}\}w+E\{W^{2}(1-W)^{2}\}(2v^{2}+4c)/(s+1)$. Substituting $E(W^{4})=s/(s+4)$, $E\{(1-W)^{4}\}=24/\{D(s+4)\}$, and $E\{W^{2}(1-W)^{2}\}=2s/\{(s+2)(s+3)(s+4)\}$ gives

$$
m_{4}=\frac{s}{s+4}m_{4}+\frac{24w}{D(s+4)}+\frac{4s(v^{2}+2c)}{D(s+4)},
$$

and solving for $m_{4}$ yields the exact Hilbert Dirichlet fourth moment $E\|T\|^{4}=n^{2}m_{4}=n^{2}\{s(v^{2}+2c)+6w\}/D$. In the scalar case ($\mathcal{H}=\mathbb{R}$, where $c=v^{2}$), this reduces to $DE(Y^{4})=3sv^{2}+6w$, the centered fourth-moment case of the Hjort–Ongaro recursion as stated and proved in Letac and Piccioni ([2018](#bib.bib48), Proposition 3.2, (19)); averaging that scalar identity over standard Gaussian directions in finite-dimensional projections (with $v$ and $c$ for that finite-rank compression, where $E_{g}\langle g,Y\rangle^{4}=3\|Y\|^{4}$ and $E_{g}\langle Cg,g\rangle^{2}=v^{2}+2c$) and passing to increasing finite-rank projections also recovers the Hilbert formula above. Keeping the direct refresh derivation, we now combine this classical Dirichlet moment with the squared-loss projection bound and a sharp bounded-feature optimization. Setting $u=B^{2}-\|m\|^{2}\in[0,B^{2}]$, Cauchy–Schwarz gives $c\leq v^{2}\leq u^{2}$, while $0\leq\|X\|^{2}=\|\Phi\|^{2}-\|m\|^{2}-2\langle X,m\rangle\leq u-2\langle X,m\rangle$ squares and averages under $q$ to $w\leq u^{2}+4\langle Cm,m\rangle\leq u^{2}+4u(B^{2}-u)$. Thus $s(v^{2}+2c)+6w\leq 3(s-6)u^{2}+24B^{2}u$. On $[0,B^{2}]$, this quadratic achieves its maximum at the interior point $u_{*}=4B^{2}/(6-s)$ for $0<s<2$, with value $48B^{4}/(6-s)$, and at the endpoint $u_{*}=B^{2}$ for $s\geq 2$, with value $(3s+6)B^{4}$. Defining $F(s)=48/(6-s)$ for $0<s<2$ and $F(s)=3s+6$ for $s\geq 2$ (which coincide at $s=2$), we obtain $n^{2}F(s)/D=3n^{2}/\{(s+1)(s+3)\}<3$ when $s\geq 2$, while for $0<s<2$ (which with $n\geq 1$ occurs only at $n=1$, $0<a<1$) we have $F(s)<12$ and $D-4s^{2}=s^{3}+2s^{2}+11s+6>0$, so $n^{2}F(s)/D<3$ there as well. Combining this with the projection inequality yields, for every $n\geq 0$ and every starting history,

<a id="A1.E18"></a>

$$
\mathsf{E}_{n}^{*}\|Z_{n}\|^{4}+\Omega_{n}^{2}\leq\frac{n^{2}B^{4}F(a+n)}{(a+n+1)(a+n+2)(a+n+3)}\leq 3B^{4}.
\tag{A.18}
$$

For any fixed $a>0$, $n\geq 1$, and $B>0$, the first upper bound in ([A.18](#A1.E18)) is sharp for the fourth moment alone when the model and starting history may vary: fix a unit vector $e\in\mathcal{H}$, take $E=\{-1,1\}$, $\Phi(x)=Bxe$, and base law $q$ with $q(\{1\})=\frac{1}{2}\{1+(1-u_{*}/B^{2})^{1/2}\}$ (making every step in the quadratic bound exact), start at $Q_{0}=q$, apply full refresh $K_{i}(x,\cdot)=Q_{i}$ for $0\leq i<n$ (keeping $Q_{n}=q$ on every history), and switch to identity updates $K_{i}=I$ for $i\geq n$, so $\Omega_{n}=0$ and $Z_{n}=T$ almost surely. Letting $n\to\infty$ at any fixed $a>0$ with balanced signs ($u_{*}=B^{2}$) shows that the uniform Hilbert constant $3$ is optimal; we do not claim sharpness at prescribed positive loss $\Omega_{n}>0$ or at a fixed finite horizon $N$. For the convergence arguments below, only finiteness and uniformity over starting histories matter. In particular, for every $R>0$,

$$
\sup_{n,\,\text{starting histories}}\mathsf{E}_{n}^{*}\!\left[\|Z_{n}\|^{2}1\{\|Z_{n}\|>R\}\right]\leq\frac{3B^{4}}{R^{2}}\longrightarrow 0\quad\text{as }R\to\infty.
$$

Thus any weakly convergent sequence of these conditional terminal laws also has convergent second moments and converges in quadratic Wasserstein distance, including when its limit is not the efficient Gaussian.

##### Occupation equivalence

For fixed $\kappa>1,t>0$,

<a id="A1.E19"></a>

$$
\Omega_{n}\geq\frac{nt}{(a+\lfloor\kappa n\rfloor+1)(a+\lfloor\kappa n\rfloor+2)}\mathsf{E}_{n}^{*}\sum_{i=n}^{\lfloor\kappa n\rfloor}1\{\mathfrak{d}_{i}>t\}.
\tag{A.19}
$$

Hence $\Omega_{n}\to 0$ implies the last line of ([A.14](#A1.E14)). Conversely, threshold at $t$, use $\mathfrak{d}_{i}\leq B^{2}$, and let $t\downarrow 0$. That occupation condition implies $n^{-1}\mathsf{E}_{n}^{*}\sum_{i=n}^{\lfloor\kappa n\rfloor}\mathfrak{d}_{i}\to
0$ for each fixed $\kappa$. The corresponding part of $\Omega_{n}$ tends to zero; the remaining tail is at most

$$
B^{2}n\sum_{i>\lfloor\kappa n\rfloor}\frac{1}{(a+i+1)(a+i+2)}=\frac{B^{2}n}{a+\lfloor\kappa n\rfloor+2}\leq B^{2}/\kappa+o(1).
$$

Let $\kappa\to\infty$. This establishes the unconditional occupation equivalence in Lemma 3.2 of the main paper and completes the proof of ([A.14](#A1.E14)).

The condition permits infinitely many large defects. For example, it holds if $\mathfrak{d}_{i}\leq r_{i}+D1\{i\in S\}$ on every history, with deterministic bounded $r_{i}\to 0$ and a history-uniform bound $|S\cap[0,N)|=o(N)$. The conditional expected formulation also allows random schedules without a deterministic support set.

<a id="A1.SS5"></a>

### A.5 Past displacement centering, conditional quantiles, and coverage

Fong and Yiu ([2026a](#bib.bib27), Theorems 2–3 and Section 4.4) obtain coverage in the parametric setting by matching the sampling limit of a consistent initial estimate with the conditional Gaussian limit of the resampling law. The same sufficient condition works for Hilbert balls even when $C$ has a nontrivial nullspace and the radius is computed from the same observations as the center.

<a id="A1.Thmtheorem3"></a>

**Lemma A.3 .**

*Let $\mathcal{H}$ be a separable real Hilbert space and let $G\sim N_{\mathcal{H}}(0,C)$, where $C\neq 0$ is a positive self-adjoint trace-class operator. Under an external law $\mathsf{S}$, let $\widehat{\theta}_{n}$ be an observed-history-measurable center and let $\mathsf{P}_{n}^{*}$ be a probability kernel specified on those histories under which $\Theta$ is an $\mathcal{H}$-valued random element with conditional law $\mathcal{L}_{n}^{*}(\Theta)$. Suppose, for a fixed $\theta_{0}\in\mathcal{H}$ and deterministic $s_{n}>0$, that*

$$
d_{\mathrm{BL},\mathcal{H}}\!\left[\mathcal{L}_{n}^{*}\{s_{n}(\Theta-\widehat{\theta}_{n})\},\mathcal{L}(G)\right]\longrightarrow 0\quad\textnormal{in $\mathsf{S}$-probability},\qquad s_{n}(\widehat{\theta}_{n}-\theta_{0})\Rightarrow G\quad\textnormal{under $\mathsf{S}$}.
$$

*For fixed $0<\alpha<1$, define*

$$
R_{n,\alpha}=\inf\{r\geq 0:\mathsf{P}_{n}^{*}(\|\Theta-\widehat{\theta}_{n}\|\leq r)\geq 1-\alpha\}.
$$

*Then the distribution function $F(r)=\Pr(\|G\|\leq r)$ is continuous on $[0,\infty)$ and strictly increasing there, with $F(0)=0$. Its $(1-\alpha)$-quantile $q_{\alpha}$ is positive and unique, and*

<a id="A1.E20"></a>

$$
s_{n}R_{n,\alpha}\longrightarrow q_{\alpha}\quad\textnormal{in $\mathsf{S}$-probability},\qquad\mathsf{S}(\|\widehat{\theta}_{n}-\theta_{0}\|\leq R_{n,\alpha})\longrightarrow 1-\alpha.
\tag{A.20}
$$

**Proof.**

By the spectral expansion, $\|G\|^{2}=\sum_{j}\nu_{j}Z_{j}^{2}$, with independent standard normal $Z_{j}$, positive $\nu_{j}$, and $0<\sum_{j}\nu_{j}<\infty$; the sum may be finite. Conditioning on all coordinates except the first proves that $\|G\|$ has no atoms. The remaining sum $V=\sum_{j\geq 2}\nu_{j}Z_{j}^{2}$ has positive probability of being smaller than any $\delta>0$: choose a finite truncation whose expected tail is less than $\delta/4$, use Markov’s inequality for that tail, and restrict the finitely many other coordinates to a sufficiently small neighborhood of zero. Independence gives positive probability for their intersection. For $0\leq u<v$, choose $0<\delta<v^{2}-u^{2}$. The independent events $V<\delta$ and $u^{2}<\nu_{1}Z_{1}^{2}<v^{2}-\delta$ have positive probability and imply $u<\|G\|<v$. This proves the asserted regularity, including positive small-ball probabilities.

The norm map is continuous, so the conditional distribution function $F_{n}(t)=\mathsf{P}_{n}^{*}(s_{n}\|\Theta-\widehat{\theta}_{n}\|\leq t)$ converges to $F(t)$ in $\mathsf{S}$-probability for every fixed $t\geq 0$. This follows either by continuous upper and lower approximations to the ball indicator or by applying weak convergence along almost surely convergent subsequences. For $0<\varepsilon<q_{\alpha}$, $F(q_{\alpha}-\varepsilon)<1-\alpha<F(q_{\alpha}+\varepsilon)$. With $\mathsf{S}$-probability tending to one, we therefore have $F_{n}(q_{\alpha}-\varepsilon)<1-\alpha<F_{n}(q_{\alpha}+\varepsilon)$, which gives $q_{\alpha}-\varepsilon\leq s_{n}R_{n,\alpha}\leq q_{\alpha}+\varepsilon$ and hence $s_{n}R_{n,\alpha}\to q_{\alpha}$ in $\mathsf{S}$-probability. Finally,

$$
\bigl{(}s_{n}\|\widehat{\theta}_{n}-\theta_{0}\|,\,s_{n}R_{n,\alpha}\bigr{)}\Rightarrow(\|G\|,q_{\alpha})
$$

by Slutsky’s theorem. Since $\|G\|$ has a continuous distribution on $[0,\infty)$, the pair $(\|G\|,q_{\alpha})$ assigns zero probability to the boundary $\{x=r\}$ of $\{(x,r):x\leq r\}$, and the Portmanteau theorem gives $\mathsf{S}(\|\widehat{\theta}_{n}-\theta_{0}\|\leq R_{n,\alpha})\to\Pr(\|G\|\leq q_{\alpha})=1-\alpha$ without requiring independence between $\widehat{\theta}_{n}$ and $R_{n,\alpha}$. ∎

**Proof of Theorem 3.3 of the main paper.**

For part (a), in Equation (3.8) of the main paper, $(a+n)(Q_{n}\Phi-\mathbb{P}_{n}\Phi)=a(Q_{0}\Phi-\mathbb{P}_{n}\Phi)+\sum_{i=0}^{n-1}R_{i}(X_{i+1})$, the initial term has norm at most $2aB$ and vanishes after division by $n^{1/2}$. Under $P^{\infty}$, the centered innovations $R_{i}(X_{i+1})-PR_{i}$ form a bounded Hilbert martingale difference sequence with conditional second moments $P\|R_{i}-PR_{i}\|^{2}\leq 4B^{2}$; whenever $n^{-1}\sum_{i<n}P\|R_{i}-PR_{i}\|^{2}\to 0$ in $P^{\infty}$-probability, bounded convergence and martingale orthogonality send $n^{-1/2}\sum_{i<n}\{R_{i}(X_{i+1})-PR_{i}\}\to 0$ in $L^{2}(\mathcal{H})$. Combining this with $n^{-1/2}\|\sum_{i<n}PR_{i}\|\to 0$ in $P^{\infty}$-probability from Equation (3.7) of the main paper yields $n^{1/2}(Q_{n}\Phi-\mathbb{P}_{n}\Phi)\to 0$ in $P^{\infty}$-probability and $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ by the bounded Hilbert-valued central limit theorem.

For part (b), trace-norm consistency $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ and $\Omega_{n}\to 0$ in $P^{\infty}$-probability yield $\mathsf{W}_{2,\mathcal{H}}[\mathcal{L}_{n}^{*}(Z_{n}),N_{\mathcal{H}}\{0,C_{\Phi}(P)\}]\to 0$ in $P^{\infty}$-probability by Lemma 3.2 of the main paper, while $n^{1/2}(Q_{n}\Phi-\mathbb{P}_{n}\Phi)\to 0$ in $P^{\infty}$-probability and the Hilbert central limit theorem for $\mathbb{P}_{n}\Phi$ give $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$. Applying [Lemma A.3](#A1.Thmtheorem3) with $s_{n}=n^{1/2}$, $\widehat{\theta}_{n}=Q_{n}\Phi$, $\theta_{0}=P\Phi$, and $\Theta=\Theta_{\infty}$ yields $P^{\infty}(P\Phi\in B_{n,\alpha})\to 1-\alpha$ whenever $C_{\Phi}(P)\neq 0$. For $\ell\in\mathcal{H}$ with $\sigma_{\ell}^{2}=\langle\ell,C_{\Phi}(P)\ell\rangle>0$, projecting both Gaussian limits onto $\ell$ gives $n^{1/2}\langle\ell,Q_{n}\Phi-P\Phi\rangle\Rightarrow N(0,\sigma_{\ell}^{2})$ and conditional convergence of $n^{1/2}\langle\ell,\Theta_{\infty}-Q_{n}\Phi\rangle$ to $N(0,\sigma_{\ell}^{2})$ in $P^{\infty}$-probability; since $\Phi_{\mathrm{N}}$ is continuous and strictly increasing, $n^{1/2}\{\xi^{*}_{n,u}(\ell)-\langle\ell,Q_{n}\Phi\rangle\}\to\sigma_{\ell}z_{u}$ in $P^{\infty}$-probability for every $u\in(0,1)$, and Slutsky’s theorem yields $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 1-\alpha$. ∎

##### Auxiliary predictable Hellinger–displacement test

Normalize the squared Hellinger distance by $h^{2}(P,Q)=\frac{1}{2}\int\{(dP)^{1/2}-(dQ)^{1/2}\}^{2}$, put $d_{\mathrm{H},i}=h(P,Q_{i})$, and let $\delta_{i}\in[0,2B]$ be a predictable bound satisfying $\delta_{i}\geq\sup_{x}\|R_{i}(x)\|$. Because exact invariance $Q_{i}K_{i}=Q_{i}$ gives

<a id="A1.E21"></a>

$$
Q_{i}R_{i}=0,\qquad PR_{i}=(P-Q_{i})R_{i},\qquad\|PR_{i}\|\leq 2\operatorname{TV}(P,Q_{i})\delta_{i}\leq 2^{3/2}d_{\mathrm{H},i}\delta_{i},
\tag{A.21}
$$

using $\sup_{\|g\|_{\infty}\leq 1}|(P-Q_{i})g|=2\operatorname{TV}(P,Q_{i})\leq 2^{3/2}d_{\mathrm{H},i}$, the predictable conditions $n^{-1}\sum_{i=0}^{n-1}\delta_{i}^{2}\to 0$ and $n^{-1/2}\sum_{i=0}^{n-1}d_{\mathrm{H},i}\delta_{i}\to 0$ in $P^{\infty}$-probability imply Equation (3.7) of the main paper. Moreover, the Hellinger–displacement overlap admits the layer-cake representation

$$
\sum_{i=0}^{n-1}d_{\mathrm{H},i}\delta_{i}=\int_{0}^{1}\int_{0}^{2B}\sum_{i=0}^{n-1}1\{d_{\mathrm{H},i}>u,\,\delta_{i}>v\}\,dv\,du.
$$

<a id="A1.SS6"></a>

### A.6 Finite-continuation error, horizon rescaling, and Dirichlet completion

When we simulate a continuation path in practice, we stop after a finite horizon $N\geq n$. Let $L_{n,N}=\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{N}\Phi-Q_{n}\Phi)\}$ be the conditional law after $N-n$ continuation steps. Coupling this continuation with its terminal limit $\Theta_{\infty}$, applying Equation (3.4) of the main paper at time $N$, and conditioning at $n$ give, on every starting history with $Q_{n}\|\Phi\|^{2}<\infty$,

<a id="A1.E22"></a>

$$
\begin{split}\mathsf{W}_{2,\mathcal{H}}^{2}\!\left\{\mathcal{L}_{n}^{*}(Z_{n}),L_{n,N}\right\}&\leq n\mathsf{E}_{n}^{*}\|\Theta_{\infty}-Q_{N}\Phi\|^{2}\\
&=\frac{n}{a+N+1}\mathsf{E}_{n}^{*}\operatorname{tr}C_{\Phi}(Q_{N})-n\sum_{i=N}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathfrak{d}_{i}}{(a+i+1)(a+i+2)}\\
&\leq\frac{n\operatorname{tr}C_{\Phi}(Q_{n})}{a+N+1},\end{split}
\tag{A.22}
$$

where the last inequality drops the nonnegative post-$N$ deficit and applies $\mathsf{E}_{n}^{*}C_{\Phi}(Q_{N})\preceq C_{\Phi}(Q_{n})$ from [Section A.2](#A1.SS2). When $\sup_{x}\|\Phi(x)\|\leq B<\infty$, this bound is at most $nB^{2}/(a+N+1)$, so $N/n\to\infty$ suffices for vanishing $n^{1/2}$-scale truncation error, whereas Monte Carlo error from estimating quantiles with finitely many simulated trajectories is separate.

The effect of stopping early can be seen in the Gaussian location recursion of Holmes and Walker ([2023](#bib.bib40), Example 5.1). With known variance $\sigma^{2}>0$, each step $m\to m+1$ adds an independent $N\{0,\sigma^{2}/(m+1)^{2}\}$ innovation to the running mean. Truncating their infinite series at a fixed $N>n$ gives conditional variance $\sigma^{2}T_{n,N}$, where $T_{n,N}=\sum_{k=n+1}^{N}k^{-2}$ and $nT_{n,N}\to 1-r^{-1}$ if $N/n\to r>1$. To calculate coverage, suppose in addition that the first $n$ observations are independent $N(\mu,\sigma^{2})$ draws. The initial sample mean has law $N(\mu,\sigma^{2}/n)$, so the equal-tailed interval for $\mu$ at step $N$ has exact coverage $2\Phi_{\mathrm{N}}\{z_{1-\alpha/2}(nT_{n,N})^{1/2}\}-1$, tending to $83.42\%$ at $r=2$ and nominal $95\%$. Here the mean is unbounded and the predictive measures themselves fail the martingale condition. Mixing the next Gaussian predictive over the new observation increases its variance by $\sigma^{2}/(m+1)^{2}$.

Fong and Yiu ([2026a](#bib.bib27), Section 3.4) approximate the unsimulated tail of a parametric recursion by a Gaussian innovation. Agnoletto, Rigon and Dunson ([2026a](#bib.bib1), Propositions 2–3 and Section 3.4) apply this idea to recursive least squares. Under their Assumptions 1 and 3 the independent standardized innovations have deterministic vector weights. The fixed design is bounded with positive definite limiting second moment, and the bounded scales depend only on the design and converge to a positive constant. The conditional covariance through step $N$ is $\Sigma_{n}-\Sigma_{N}$ in their notation. Since $n\Sigma_{n}$ has a positive definite limit, $n(\Sigma_{n}-\Sigma_{N})$ has $1-r^{-1}$ times that limit when $N/n\to r>1$. Their Gaussian addition restores the exact covariance at the conjugate choice of scales and the exact law then follows for Gaussian innovations.

The same fraction $1-r^{-1}$ follows for the raw quantile process of Fong and Yiu ([2026b](#bib.bib28), Theorem 2). Under their Assumptions 3 and 4, write $S_{j}$ for the tail starting at $j$ and $G$ for their scaled Brownian bridge. When $N/n\to r>1$, $n^{1/2}S_{n+1}$ and $n^{1/2}S_{N+1}$ converge weakly in the supremum norm to $G$ and $r^{-1/2}G$, respectively. The difference is therefore tight and is independent of the second tail because the two sums use disjoint blocks of independent uniforms. Dividing the limiting finite-dimensional characteristic functions gives $(1-r^{-1})^{1/2}G$ as the limit of the difference. Rearrangement preserves the integral. Subtracting the two tail variances for the mean given by their Proposition 5 gives limiting scaled variance $(1-r^{-1})a^{2}/12$, with $a$ denoting their learning-rate multiplier.

In predictive regression with simulated covariates and invertible information matrices $I_{i}$, Sun and Fong ([2026](#bib.bib62), Theorem 1 and Lemmas C.1–C.2) scale the score in their (2) so that, given the past and the new covariate, the increment has covariance $I_{i-1}^{-1}-I_{i}^{-1}$. Summing gives $\operatorname{Cov}(\beta_{N}\mid\mathcal{F}_{n})=I_{n}^{-1}-E(I_{N}^{-1}\mid\mathcal{F}_{n})$. The amount of variation left to simulate depends on the design law, and coverage also depends on the sampling law of the fitted $\beta_{n}$.

Here the tail depends on the future kernels. The Dirichlet coupling controls the error at each finite horizon. Instead of returning $Q_{N}\Phi$ at step $N$, one can complete the continuation by drawing $D_{N}\sim\operatorname{DP}\{(a+N)Q_{N}\}$ conditionally on $\mathcal{F}_{N}$ and forming $Z^{\mathrm{comp}}_{n,N}=n^{1/2}(D_{N}\Phi-Q_{n}\Phi)$. Taking $D_{N}=M_{N}$ in the chained path coupling of [Section A.2](#A1.SS2), where $M_{N}\mid\mathcal{F}_{N}\sim\operatorname{DP}\{(a+N)Q_{N}\}$ and $\Theta_{\infty}=E(M_{N}\Phi\mid\mathcal{F}_{\infty})$, Hilbert orthogonality and Equation (3.4) of the main paper applied from step $N$ yield, on every history with $Q_{n}\|\Phi\|^{2}<\infty$,

<a id="A1.E23"></a>

$$
\mathsf{W}_{2,\mathcal{H}}^{2}\!\left\{\mathcal{L}_{n}^{*}\bigl{(}Z^{\mathrm{comp}}_{n,N}\bigr{)},\mathcal{L}_{n}^{*}(Z_{n})\right\}\leq n\mathsf{E}_{n}^{*}\|M_{N}\Phi-\Theta_{\infty}\|^{2}=n\sum_{i=N}^{\infty}\frac{\mathsf{E}_{n}^{*}\mathfrak{d}_{i}}{(a+i+1)(a+i+2)}.
\tag{A.23}
$$

Unlike raw truncation ([A.22](#A1.E22)), Dirichlet completion supplies the remaining Pólya innovation variance. Its squared error in this coupling equals the post-$N$ covariance loss and vanishes whenever $K_{i}=I$ for all $i\geq N$.

##### Minimax midpoint approximation for unknown post-$N$ kernels

Fix a history $x_{1:N}\in E^{N}$ through time $N\geq n$ with $Q_{N}\|\Phi\|^{2}<\infty$, center at $m_{N}=Q_{N}\Phi$, and work in unscaled feature coordinates. Let $D=\mathcal{L}(V)\in\mathcal{P}_{2}(\mathcal{H})$ be the centered Dirichlet law of $V=M_{N}\Phi-m_{N}$ ($M_{N}\sim\operatorname{DP}\{(a+N)Q_{N}\}$), with conditional Dirichlet root mean square $\varrho_{N}=(E\|V\|^{2})^{1/2}=\{\operatorname{tr}C_{\Phi}(Q_{N})/(a+N+1)\}^{1/2}$, and let $H=\mathcal{L}(V/2)$ be the half-scaled Dirichlet law. Let $\mathcal{K}_{N}$ denote the class of centered terminal feature laws $L=\mathcal{L}(\Theta_{\infty}-m_{N})$ obtainable from invariant harmonic continuations $(K_{i})_{i\geq N}$ starting from this fixed history. Suppose a single proposed square-integrable law $\nu\in\mathcal{P}_{2}(\mathcal{H})$ must be chosen at $x_{1:N}$ without knowing the future kernels $(K_{i})_{i\geq N}$, evaluated by worst-case quadratic Wasserstein distance $\sup_{L\in\mathcal{K}_{N}}\mathsf{W}_{2,\mathcal{H}}(\nu,L)$ (allowing an optimal coupling separately for each rule). Then $H$ is the unique minimax feature law in $\mathcal{P}_{2}(\mathcal{H})$, with exact minimax radius $\varrho_{N}/2$ and worst-case squared risk $\varrho_{N}^{2}/4$.

To verify the upper bound, fix any $L\in\mathcal{K}_{N}$. By Theorem 3.1 of the main paper applied from time $N$, there is a coupling of $U\sim L$ with $V\sim D$ satisfying $E(V\mid\mathcal{F}_{\infty})=U$ and hence $E(V\mid U)=U$ almost surely. Orthogonality gives $E\langle U,V\rangle=E\|U\|^{2}$, so

$$
\mathsf{W}_{2,\mathcal{H}}^{2}(H,L)\leq E\|U-V/2\|^{2}=E\|U\|^{2}-E\langle U,V\rangle+\tfrac{1}{4}E\|V\|^{2}=\frac{\varrho_{N}^{2}}{4}
$$

independently of the post-$N$ kernels. For the matching lower bound and uniqueness, both extreme laws belong to $\mathcal{K}_{N}$ at this same history: freezing via $K_{i}(x,\cdot)=Q_{i}$ ($i\geq N$) yields $\delta_{0}$, while identity continuation $K_{i}=I$ ($i\geq N$) yields $D$. Fix any candidate $\nu\in\mathcal{P}_{2}(\mathcal{H})$ (not required to be centered or an attainable continuation). Under any coupling $(X,Y)$ of $(\nu,D)$, expanding $\|X-Y/2\|^{2}$ gives $\frac{1}{2}\|X\|^{2}+\frac{1}{2}\|X-Y\|^{2}=\|X-Y/2\|^{2}+\frac{1}{4}\|Y\|^{2}$, and taking expectations gives $\frac{1}{2}\mathsf{W}_{2,\mathcal{H}}^{2}(\nu,\delta_{0})+\frac{1}{2}E\|X-Y\|^{2}=E\|X-Y/2\|^{2}+\varrho_{N}^{2}/4$. Because $(X,Y)\mapsto(X,Y/2)$ is a bijection between couplings of $(\nu,D)$ and couplings of $(\nu,H)$ with inverse $(X,Y^{\prime})\mapsto(X,2Y^{\prime})$, taking the infimum over couplings requires no optimal-transport regularity and yields

$$
\sup_{L\in\mathcal{K}_{N}}\mathsf{W}_{2,\mathcal{H}}^{2}(\nu,L)\geq\tfrac{1}{2}\mathsf{W}_{2,\mathcal{H}}^{2}(\nu,\delta_{0})+\tfrac{1}{2}\mathsf{W}_{2,\mathcal{H}}^{2}(\nu,D)=\frac{\varrho_{N}^{2}}{4}+\mathsf{W}_{2,\mathcal{H}}^{2}(\nu,H).
$$

Hence the worst-case squared risk is at least $\varrho_{N}^{2}/4$ (radius at least $\varrho_{N}/2$), with equality if and only if $\nu=H$, including when $\varrho_{N}=0$. Because the lower bound uses only the frozen and identity suffixes, $H$ and the minimax squared risk $\varrho_{N}^{2}/4$ remain unchanged for every subclass of $\mathcal{K}_{N}$ containing $\delta_{0}$ and $D$, including the laws of constant-refresh suffixes $K_{i}=(1-u)I+uQ_{i}$ ($i\geq N$) with unknown $u\in[0,1]$.

In original coordinates, the midpoint law is implemented simultaneously for every square-integrable feature by returning the random probability measure $(Q_{N}+M_{N})/2$ (with feature mean $(Q_{N}\Phi+M_{N}\Phi)/2$); uniqueness holds for the square-integrable feature law $H$, without asserting uniqueness of an implementing kernel. The midpoint equalizes the frozen-tail and identity-tail errors at radius $\varrho_{N}/2$: when the post-$N$ kernels are known to be $K_{i}=I$, full Dirichlet completion ([A.23](#A1.E23)) is exact while halving adds error $\varrho_{N}/2$, and when the tail is known to be frozen, raw stopping $Q_{N}$ is exact. This decision guarantee concerns conditional-law approximation at a fixed history rather than frequentist coverage. Viewed from an earlier fixed start $n\leq N$ with a known prefix policy and unknown invariant suffix, integrating the displayed lower bound across the same two suffix policies preserves exact minimaxity for expected conditional squared $n^{1/2}$-scaled transport risk, with value $n\mathsf{E}_{n}^{*}\operatorname{tr}C_{\Phi}(Q_{N})/\{4(a+N+1)\}$. When $n\geq 1$ and $Q_{n}\|\Phi\|^{2}<\infty$, a measurable assignment $h\mapsto\nu_{h}$ of time-$N$ feature laws attains this value only if $\nu_{h}$ equals the conditional midpoint law at $\mathsf{P}_{n}^{*}$-almost every time-$N$ history $h$. The measurable path coupling bounds the squared $\mathsf{W}_{2,\mathcal{H}}$ distance between the pooled marginal laws by this same quantity and hence by $n\operatorname{tr}C_{\Phi}(Q_{n})/\{4(a+N+1)\}$ via $\mathsf{E}_{n}^{*}C_{\Phi}(Q_{N})\preceq C_{\Phi}(Q_{n})$, though pooling histories does not preserve the matching lower bound.

Indeed, a binary prefix shows strict separation after pooling. Take $E=\{0,1\}$, $\Phi(x)=x$, $a=n=1$, $Q_{0}=\operatorname{Bern}(1/2)$, initial refresh $K_{0}(x,\cdot)=Q_{0}$ (so $Q_{1}=\operatorname{Bern}(1/2)$ on every $x_{1}\in\{0,1\}$), and one identity step $K_{1}=I$ to $N=2$. The two branches $h_{0}=(x_{1},0)$ and $h_{1}=(x_{1},1)$ each occur with probability $1/2$, with $Q_{2}(h_{0})=\frac{2}{3}\delta_{0}+\frac{1}{3}\delta_{1}$ ($m_{0}=1/3$, $Z\sim\operatorname{Beta}(1,2)$) and $Q_{2}(h_{1})=\frac{1}{3}\delta_{0}+\frac{2}{3}\delta_{1}$ ($m_{1}=2/3$, $Z\sim\operatorname{Beta}(2,1)$). Each branch has conditional Dirichlet variance $1/18$, so the conditional midpoint $J=(m+Z)/2$ has conditional squared coupling cost $1/72$ and expected conditional minimax squared risk $1/72$. For any invariant suffix $(K_{i})_{i\geq 2}$, the chained coupling of Theorem 3.1 of the main paper and [Section A.2](#A1.SS2) applied from time $N=2$ on each branch $h\in\{h_{0},h_{1}\}$ couples $Z$ with $\Theta_{\infty}$ so that $E(Z\mid\mathcal{F}_{\infty})=\Theta_{\infty}$ and induces the branch coupling $\pi_{h}=\mathcal{L}_{2,h}^{*}(J,\Theta_{\infty})$ with squared cost $1/72$; averaging gives the pooled coupling $\pi_{\mathrm{pool}}=\frac{1}{2}\pi_{h_{0}}+\frac{1}{2}\pi_{h_{1}}$ of $(\mathcal{L}_{1}^{*}(J),\mathcal{L}_{1}^{*}(\Theta_{\infty}))$ with cost $1/72$. If $\mathsf{W}_{2}^{2}\{\mathcal{L}_{1}^{*}(J),\mathcal{L}_{1}^{*}(\Theta_{\infty})\}=1/72$, then $\pi_{\mathrm{pool}}$ is optimal and thus has monotone support on $\mathbb{R}^{2}$. Within each branch $h\in\{h_{0},h_{1}\}$, $Z=2J-m$ is strictly increasing in $J$, making $\operatorname{supp}\mathcal{L}_{2,h}^{*}(Z,\Theta_{\infty})$ monotone; applying the bounded scalar necessity argument of [Section A.2](#A1.SS2) from time $N=2$ (which relies only on monotonicity of the conditional coupling) forces either $\Theta_{\infty}=m$ almost surely or $\Theta_{\infty}=Z=2J-m$ almost surely on each branch. On the open overlap $(1/3,2/3)$ of the branch $J$-supports $[1/6,2/3]$ and $[1/3,5/6]$ (where both densities are strictly positive), none of the four pairs $\{1/3,2j-1/3\}\times\{2/3,2j-2/3\}$ agree on $(1/3,2/3)\setminus\{1/2\}$, and perturbing around any point of strict inequality contradicts monotonicity of $\operatorname{supp}(\pi_{\mathrm{pool}})$.

Parameterizing suffix kernels on the binary tree $\mathcal{T}_{\geq 2}=\bigcup_{i\geq 2}\{0,1\}^{i}$ by row probabilities $\kappa\in[0,1]^{\mathcal{T}_{\geq 2}\times\{0,1\}}$, every-history invariance is a closed constraint at each node, so the invariant suffix set $\mathcal{K}_{\mathrm{inv}}$ is compact in the product topology. Finite-horizon pooled laws vary continuously in $\mathsf{W}_{2}$ on $\mathcal{K}_{\mathrm{inv}}$, and ([A.22](#A1.E22)) gives uniform truncation error $\mathsf{W}_{2}^{2}\{\mathcal{L}_{1}^{*}(\Theta_{\infty}^{\kappa}),\mathcal{L}_{1}^{*}(Q_{M}^{\kappa}\Phi)\}\leq\operatorname{tr}C_{\Phi}(Q_{1})/(a+M+1)=1/\{4(M+2)\}\to 0$ over $\mathcal{K}_{\mathrm{inv}}$. Hence $\kappa\mapsto\mathsf{W}_{2}^{2}\{\mathcal{L}_{1}^{*}(J),\mathcal{L}_{1}^{*}(\Theta_{\infty}^{\kappa})\}$ is continuous on compact $\mathcal{K}_{\mathrm{inv}}$ and attains its maximum strictly below $1/72$, showing that the pooled minimax squared risk is strictly below the expected conditional value $1/72$.

Whether the pooled midpoint law is itself minimax depends on how far the later mean moves. Fix a history at time $n$ with $Q_{n}\|\Phi\|^{2}<\infty$ and a prefix policy up to $N\geq n$, work in unscaled feature coordinates, and write $m=Q_{n}\Phi$, $X=Q_{N}\Phi$, $Z=M_{N}\Phi$, and $J=(X+Z)/2$. If $X=m$ almost surely under $\mathsf{P}_{n}^{*}$, then $\mathcal{L}_{n}^{*}(J)$ is the unique minimax law in $\mathcal{P}_{2}(\mathcal{H})$ for the unscaled pooled squared risk. Indeed, freezing and copying after time $N$ have the pooled laws $\delta_{m}$ and $\mathcal{L}_{n}^{*}(Z)$. For these two laws the averaging identity used above bounds the worst unscaled pooled squared risk of any candidate $\nu\in\mathcal{P}_{2}(\mathcal{H})$ from below by $\frac{1}{4}\mathsf{E}_{n}^{*}\|Z-m\|^{2}+\mathsf{W}_{2,\mathcal{H}}^{2}\{\nu,\mathcal{L}_{n}^{*}(J)\}$, and the pooled coupling bounds that of $\mathcal{L}_{n}^{*}(J)$ from above by the first term.

A small movement of the later mean already destroys pooled optimality. Let $E$ be finite, let $\Phi=f$ be real with $\operatorname{Var}_{q}(f)>0$ for the fixed fitted law $q=Q_{n}$ at time $n$, and put $e=\mathsf{E}_{n}^{*}|X-m|$. There are constants $c,e_{0}>0$, depending only on $a$, $n$, $N$, the history at time $n$, $q$, and $f$, such that whenever $0<e\leq e_{0}$ some law has a worst unscaled pooled squared risk smaller than that of $\mathcal{L}_{n}^{*}(J)$ by at least $ce$. For example, if the identity step $K_{1}=I$ in the binary prefix above is replaced by $K_{1}=(1-\rho)Q_{1}+\rho I$ ($\rho\in(0,1]$), then $e=\rho/6$, so for every sufficiently small $\rho>0$ the pooled midpoint law is not minimax. The proof gives no explicit $e_{0}$, and the strict bound below $1/72$ above compares only with the expected conditional value rather than among candidate pooled laws, so the printed case $\rho=1$ remains open.

To prove the small-movement claim, subtract $m$ from $f$, so that $m=0$, and let $|f|\leq B$ (with $B>0$ since $\operatorname{Var}_{q}(f)>0$). Put $\tau^{2}=\mathsf{E}_{n}^{*}X^{2}$ and $V=\frac{1}{4}\mathsf{E}_{n}^{*}(Z-X)^{2}=\{\operatorname{Var}_{q}(f)-\tau^{2}\}/\{4(a+N+1)\}$. Then $\mathsf{E}_{n}^{*}J^{2}=V+\tau^{2}$ and $\mathsf{E}_{n}^{*}Z^{2}=4V+\tau^{2}$. For an invariant suffix with terminal value $\Theta$ let $r=\mathsf{E}_{n}^{*}(\Theta-X)^{2}$ and $W^{2}=\mathsf{W}_{2}^{2}\{\mathcal{L}_{n}^{*}(J),\mathcal{L}_{n}^{*}(\Theta)\}$, so that $W^{2}\leq V$. The histories of a given length that can occur have probabilities bounded below uniformly over the kernels, since $Q_{i}\geq\{(a+n)/(a+i)\}q$ and the support of $Q_{i}$ does not grow along reachable histories. Hence $\tau^{2}=O(e^{2})$. For the identity suffix $\Theta=Z$, and $2JZ\leq 2J^{2}+\frac{1}{2}Z^{2}$ under any coupling gives $W^{2}\geq V-\frac{1}{2}\tau^{2}=V-O(e^{2})$.

It remains to find a law whose worst unscaled pooled squared risk is at most $V-ce$. For $s>0$, integrating $\{(1+s)u-v\}^{2}=(1+s)(u-v)^{2}+s(1+s)u^{2}-sv^{2}$ under an optimal coupling of $J$ and $\Theta$ (with $\mathsf{E}_{n}^{*}\Theta^{2}=r+\tau^{2}$) gives

$$
\mathsf{W}_{2}^{2}\bigl{[}\mathcal{L}_{n}^{*}\{(1+s)J\},\mathcal{L}_{n}^{*}(\Theta)\bigr{]}\leq(1+s)W^{2}+s(V-r)+s^{2}(V+\tau^{2}).
$$

If $r\geq 3V$, the right side is at most $V-sV+s^{2}(V+\tau^{2})$. We may therefore take $s$ to be a small multiple of $e$ once there are $c_{0},e_{1}>0$ such that $W^{2}\leq V-c_{0}e$ whenever $0<e\leq e_{1}$ and $r<3V$.

Suppose there are no such constants. Then along some sequence of kernels $e>0$ tends to zero, $r<3V$, and $V-W^{2}=o(e)$ (with $N>n$ forced by $e>0$). Every-history invariance is a closed condition on the kernel rows, prefix included. By the bound ([A.22](#A1.E22)) without its factor $n$, which then also covers $n=0$, both $\mathcal{L}_{n}^{*}(J)$ and $\mathcal{L}_{n}^{*}(\Theta)$ are uniform limits in $\mathsf{W}_{2}$ of laws that are continuous in finitely many rows. (For $J$, continue the prefix with the identity kernel, so that $Z$ is the terminal value on the same path as $X$.) By compactness we may assume that the kernels converge at every history. In the limit $X=0$, $W^{2}=V>0$, and $r\leq 3V$, so the pooled coupling is optimal and has monotone support. By the scalar necessity argument of [Section A.2](#A1.SS2), on each history of positive probability at time $N$ either $\Theta=0$ almost surely or $\Theta=Z$ almost surely. This concerns the value of $f$ only, because the kernels may still move mass within its level sets. On every such history the support of $Z$ is the convex hull of the support of $f$ under $q$, and it contains a neighborhood of zero because $qf=0$ and $\operatorname{Var}_{q}(f)>0$. Hence the two cases cannot both occur, since they would put pairs $(z/2,0)$ and $(z^{\prime}/2,z^{\prime})$ with $0<z^{\prime}<z$ into the support of the pooled coupling. If $\Theta=Z$ almost surely on every such history, then $r=4V$. So $\Theta=0$ almost surely in the limit, and $\mathsf{E}_{n}^{*}|\Theta|\to 0$ along the sequence.

This makes $\mathsf{E}_{n}^{*}\Theta^{2}$ negligible compared with $\mathsf{E}_{n}^{*}|\Theta|$. For $I\geq N$ put $p=Q_{I}f$. The increments of $Q_{i}f$ after time $I$ are at most $2B/(a+i+1)$, so expanding fourth powers gives $\mathsf{E}_{n}^{*}(\Theta-p)^{4}\leq 44B^{2}(a+I)^{-1}\mathsf{E}_{n}^{*}(\Theta-p)^{2}$. Since $y^{2}\leq\lambda|y|+y^{4}/\lambda^{2}$ for $\lambda>0$, taking $\lambda=\{88B^{2}/(a+I)\}^{1/2}$ yields $\mathsf{E}_{n}^{*}(\Theta-p)^{2}\leq\varepsilon_{I}\mathsf{E}_{n}^{*}|\Theta-p|\leq 2\varepsilon_{I}\mathsf{E}_{n}^{*}|\Theta|$ with $\varepsilon_{I}=2\lambda\to 0$ uniformly over the kernels. For fixed $I$ the lower bound on the probabilities of reachable histories gives $\mathsf{E}_{n}^{*}p^{2}=O\{(\mathsf{E}_{n}^{*}|p|)^{2}\}=O\{(\mathsf{E}_{n}^{*}|\Theta|)^{2}\}$. Since $\mathsf{E}_{n}^{*}\Theta^{2}=\mathsf{E}_{n}^{*}p^{2}+\mathsf{E}_{n}^{*}(\Theta-p)^{2}$, letting the sequence advance and then $I\to\infty$ gives $\mathsf{E}_{n}^{*}\Theta^{2}=o(\mathsf{E}_{n}^{*}|\Theta|)$.

Finally, take mutually independent copies $J,J^{\prime}\sim\mathcal{L}_{n}^{*}(J)$ and $\Theta,\Theta^{\prime}\sim\mathcal{L}_{n}^{*}(\Theta)$, and let an independent fair coin choose between the pair $(\max(J,J^{\prime}),\max(\Theta,\Theta^{\prime}))$ and the pair $(\min(J,J^{\prime}),\min(\Theta,\Theta^{\prime}))$. This is a coupling of $\mathcal{L}_{n}^{*}(J)$ and $\mathcal{L}_{n}^{*}(\Theta)$ under which, because both laws have mean zero, the product has mean $\frac{1}{4}E|J-J^{\prime}|\,E|\Theta-\Theta^{\prime}|\geq\{V/(4B)\}\mathsf{E}_{n}^{*}|\Theta|$, since $E|J-J^{\prime}|\geq\mathsf{E}_{n}^{*}|J|\geq\mathsf{E}_{n}^{*}J^{2}/B$ and $E|\Theta-\Theta^{\prime}|\geq\mathsf{E}_{n}^{*}|\Theta|$. As $\tau^{2}\leq\mathsf{E}_{n}^{*}\Theta^{2}$ and $e\leq\mathsf{E}_{n}^{*}|\Theta|$,

$$
V-W^{2}\geq\frac{V}{2B}\mathsf{E}_{n}^{*}|\Theta|-2\mathsf{E}_{n}^{*}\Theta^{2}\geq\frac{V}{4B}e
$$

far along the sequence. This contradicts $V-W^{2}=o(e)$.

As a direct upper-bound extension of the fixed-history problem, let $V=M_{N}\Phi-m_{N}$ and $U\sim L$ again be the centered variables of the step-$N$ coupling. Suppose $\varrho_{N}>0$ and extra interval information restricts the retained variance fraction $p=E\|U\|^{2}/\varrho_{N}^{2}$ of the unknown post-$N$ suffix to a nonempty closed interval $I\subseteq[0,1]$. Setting $t=\operatorname{proj}_{I}(1/2)$ and proposing $\mathcal{L}(tV)$ (implemented in original coordinates by $(1-t)Q_{N}+tM_{N}$), orthogonality $E\langle V,U\rangle=E\|U\|^{2}=p\varrho_{N}^{2}$ in the step-$N$ coupling gives

$$
\frac{\mathsf{W}_{2,\mathcal{H}}^{2}\{\mathcal{L}(tV),L\}}{\varrho_{N}^{2}}\leq t^{2}+(1-2t)p=t(1-t)-2\Bigl{(}\frac{1}{2}-t\Bigr{)}(t-p)\leq t(1-t)\qquad(p\in I).
$$

In particular, when fractional post-$N$ loss is bounded by $\varepsilon\in[0,1/2]$ ($I=[1-\varepsilon,1]$), taking $t=1-\varepsilon$ reduces the worst-case normalized squared-error guarantee from full completion’s $\varepsilon$ to $\varepsilon(1-\varepsilon)$, while $I=[0,1]$ recovers $t=1/2$ and $1/4$. This is a direct upper guarantee using the extra interval restriction; we do not assert sharpness of $t(1-t)$ at a given restricted start.

Finally, fix a starting history with $Q_{n}\|\Phi\|^{2}<\infty$ and horizon $N\geq n$, and set $s=a+n$, $b=a+N$, $k=N-n$, $C_{i}=C_{\Phi}(Q_{i})$,

$$
F_{n,N}=\sum_{i=n}^{N-1}\frac{\mathsf{E}_{n}^{*}\mathcal{D}_{i}}{(a+i+1)(a+i+2)},\qquad D_{n,N}=n\operatorname{tr}F_{n,N}=n\sum_{i=n}^{N-1}\frac{\mathsf{E}_{n}^{*}\mathfrak{d}_{i}}{(a+i+1)(a+i+2)}.
$$

In the chained coupling of [Section A.2](#A1.SS2), property (I3) extended from indicators to square-integrable $\Phi$ by $L^{2}$ approximation via the common marginal $Q_{n}$ gives $E(M_{n}\Phi\mid\mathcal{F}_{N},M_{N})=M_{N}\Phi$ almost surely, so $E(\widetilde{Z}_{n}\mid\mathcal{F}_{N},M_{N})=Z^{\mathrm{comp}}_{n,N}$. Using (I2), $M_{N}\mid\mathcal{F}_{N}\sim\operatorname{DP}(bQ_{N})$, and summing the finite potential ([A.8](#A1.E8)) across $n\leq i<N$ yields the exact prefix second-moment and coupling-cost identities

$$
\displaystyle\mathsf{E}_{n}^{*}\|\widetilde{Z}_{n}-Z^{\mathrm{comp}}_{n,N}\|^{2}=D_{n,N},
$$

$$
\displaystyle\mathsf{E}_{n}^{*}\|Z^{\mathrm{comp}}_{n,N}\|^{2}=\frac{n\operatorname{tr}C_{n}}{s+1}-D_{n,N},
$$

$$
\displaystyle\mathsf{E}_{n}^{*}\|n^{1/2}(Q_{N}\Phi-Q_{n}\Phi)\|^{2}=\frac{nk\operatorname{tr}C_{n}}{b(s+1)}-\frac{b+1}{b}D_{n,N}.
$$

Here $D_{n,N}$ measures the prefix discrepancy between $Z^{\mathrm{comp}}_{n,N}$ and the initial Dirichlet draw $\widetilde{Z}_{n}$, distinct from the post-$N$ suffix error against the actual terminal law $Z_{n}$ in ([A.23](#A1.E23)).

Suppose $\sup_{x}\|\Phi(x)\|\leq B<\infty$ and $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ along a deterministic sequence of starting histories. For arbitrary horizons $N\geq n$, $\mathcal{L}_{n}^{*}(Z^{\mathrm{comp}}_{n,N})\to N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ (weakly, or equivalently in $\mathsf{W}_{2,\mathcal{H}}$) if and only if $D_{n,N}\to 0$: sufficiency follows from $\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}_{n}^{*}(Z^{\mathrm{comp}}_{n,N}),\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})\}\leq D_{n,N}^{1/2}\to 0$ and [Lemma A.2](#A1.Thmtheorem2), while necessity even from weak convergence follows from lower semicontinuity of $\|\cdot\|^{2}$ and the second identity above, which gives $\operatorname{tr}C_{\Phi}(P)\leq\liminf_{n}\{n\operatorname{tr}C_{n}/(s+1)-D_{n,N}\}=\operatorname{tr}C_{\Phi}(P)-\limsup_{n}D_{n,N}$. Similarly, if $N/n\to r\in(1,\infty)$, then

<a id="A1.E24"></a>

$$
\mathsf{W}_{2,\mathcal{H}}\!\left[L_{n,N},N_{\mathcal{H}}\bigl{\{}0,(1-r^{-1})C_{\Phi}(P)\bigr{\}}\right]\longrightarrow 0
\tag{A.24}
$$

(or weak convergence of $L_{n,N}$ to the same limit) holds if and only if $D_{n,N}\to 0$ (while $N/n\to 1$ gives $L_{n,N}\to\delta_{0}$ in $\mathsf{W}_{2,\mathcal{H}}$ by the step-variance sum). Indeed, for necessity, lower semicontinuity of $\|\cdot\|^{2}$ and the third identity above (with $nk/\{b(s+1)\}\to 1-r^{-1}$ and $(b+1)/b\to 1$) give $(1-r^{-1})\operatorname{tr}C_{\Phi}(P)\leq(1-r^{-1})\operatorname{tr}C_{\Phi}(P)-\limsup_{n}D_{n,N}$, forcing $D_{n,N}\to 0$. Conversely, when $D_{n,N}\to 0$, the continuation martingale $n^{1/2}(Q_{N}-Q_{n})\Phi$ has increments bounded by $2Bn^{1/2}/(a+n+1)\to 0$ and predictable covariance $W_{n,N}=n\sum_{i=n}^{N-1}(C_{i}-\mathcal{D}_{i})/(a+i+1)^{2}$. Because $(a+i+1)^{-2}\leq 2/\{(a+i+1)(a+i+2)\}$, the trace expectation of the $\mathcal{D}_{i}$ sum is at most $2D_{n,N}\to 0$. For each fixed $u\in\mathcal{H}$, ([A.12](#A1.E12)) applied to $\langle u,\Phi\rangle$ and $\langle u,\Phi\rangle^{2}$ keeps $\sup_{n\leq i<N}|\langle u,(C_{i}-C_{n})u\rangle|=O_{L^{1}}(n^{-1/2})$, while $n\sum_{i=n}^{N-1}(a+i+1)^{-2}\to 1-r^{-1}$, so $\langle u,W_{n,N}u\rangle\to(1-r^{-1})\langle u,C_{\Phi}(P)u\rangle$ in $\mathsf{P}_{n}^{*}$-probability. By ([A.8](#A1.E8)), $\mathsf{E}_{n}^{*}\|(I-P_{m})n^{1/2}(Q_{N}-Q_{n})\Phi\|^{2}\leq\{n/(a+n+1)\}\operatorname{tr}\{(I-P_{m})C_{\Phi}(Q_{n})\}\to\operatorname{tr}\{(I-P_{m})C_{\Phi}(P)\}$, which vanishes as $m\to\infty$, so ([A.10](#A1.E10))–([A.11](#A1.E11)) and the fourth-moment bound ([A.17](#A1.E17)) establish ([A.24](#A1.E24)). By the subsequence principle, both prefix criteria hold in $\mathsf{S}$-probability (or $\mathsf{S}$-almost surely) whenever $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ holds in that mode.

For $N/n\to r\in(1,\infty)$ under independent sampling $P^{\infty}$, when $f:E\to\mathbb{R}$ is bounded with $\sigma^{2}=\operatorname{Var}_{P}(f)>0$, $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\to 0$, $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$, and $D_{n,N}(f)\to 0$ (in particular when $\Omega_{n}(f)\to 0$) in $P^{\infty}$-probability, unadjusted equal-tailed intervals formed from $Q_{N}f$ therefore have limiting coverage $2\Phi_{\mathrm{N}}\{z_{1-\alpha/2}(1-r^{-1})^{1/2}\}-1$ ($83.42\%$ at $r=2$ and $1-\alpha=0.95$), whereas using the conditional quantiles of $Q_{n}f+(1-n/N)^{-1/2}(Q_{N}f-Q_{n}f)$ restores limiting coverage $1-\alpha$. Moreover, in Equation (2.1) of the main paper, this rescaling always comes from a probability measure on $E$ for $N>n$. Multiplying Equation (2.1) of the main paper by $a+i+1$ and summing over $n\leq i<N$ gives $(a+N)Q_{N}-(a+n)Q_{n}=\sum_{i=n}^{N-1}K_{i}(X_{i+1},\cdot)$, so $Q_{N}=(1-\theta_{n,N})Q_{n}+\theta_{n,N}\bar{K}_{n,N}$ with $\theta_{n,N}=(N-n)/(a+N)\in(0,1)$ and average realized update row $\bar{K}_{n,N}=(N-n)^{-1}\sum_{i=n}^{N-1}K_{i}(X_{i+1},\cdot)$. For any $\lambda\in[0,(a+N)/(N-n)]$, $Q_{n}+\lambda(Q_{N}-Q_{n})=(1-\lambda\theta_{n,N})Q_{n}+(\lambda\theta_{n,N})\bar{K}_{n,N}$ is therefore a probability measure on $E$ integrating any $Q_{n}$- and $Q_{N}$-integrable $f$ to $Q_{n}f+\lambda(Q_{N}f-Q_{n}f)$; in particular, $\lambda=(1-n/N)^{-1/2}$ satisfies $\lambda\theta_{n,N}=\{N(N-n)\}^{1/2}/(a+N)\leq N/(a+N)<1$.

This finite-horizon algebra also identifies the exact covariance left unmatched at finite $N$. For $N>n$ ($k=N-n>0$, $b=a+N$, $s=a+n$, $m_{i}=Q_{i}\Phi$, $\Gamma_{n,N}=\operatorname{Cov}_{n}^{*}(Q_{N}\Phi)$, and $F=F_{n,N}$), the convex range $[0,b/k]$ suffices uniformly across histories and continuations (it need not be necessary on a given path, since a frozen path with $Q_{N}=Q_{n}$ permits any $\lambda$), and it contains both the asymptotic factor $\lambda_{0}=(1-n/N)^{-1/2}=(N/k)^{1/2}$ and the finite-horizon factor $\lambda_{*}=(b/k)^{1/2}=\{(a+N)/(N-n)\}^{1/2}$, which satisfies $\lambda_{*}\theta_{n,N}=(k/b)^{1/2}\in(0,1)$. As in [Section A.2](#A1.SS2), $Q_{n}\|\Phi\|^{2}<\infty$ makes $Q_{N}\Phi$ square-integrable and both $\Gamma_{n,N}$ and $\mathsf{E}_{n}^{*}C_{N}$ trace-class; the law of total covariance gives $\mathsf{E}_{n}^{*}C_{N}=C_{n}-\Gamma_{n,N}$. Using the one-step conditional covariance $\operatorname{Cov}_{i}^{*}(m_{i+1}-m_{i})=\gamma_{i+1}^{2}(C_{i}-\mathcal{D}_{i})$ given $\mathcal{F}_{i}$ and summing the finite potential ([A.8](#A1.E8)) across $n\leq i<N$ gives $\mathsf{E}_{n}^{*}L_{N}=\Gamma_{n,N}+(C_{n}-\Gamma_{n,N})/(b+1)=C_{n}/(s+1)-F$. Rearranging $b\Gamma_{n,N}/(b+1)=kC_{n}/\{(s+1)(b+1)\}-F$ and multiplying by $(b+1)/k$ yields the trace-class operator identities

$$
\lambda_{*}^{2}\Gamma_{n,N}=\frac{C_{\Phi}(Q_{n})}{a+n+1}-\frac{b+1}{k}F,\qquad\lambda_{0}^{2}\Gamma_{n,N}=\frac{N}{a+N}\left\{\frac{C_{\Phi}(Q_{n})}{a+n+1}-\frac{b+1}{k}F\right\}.
$$

Whenever the prefix feature deficit vanishes ($F=0$, in particular for every square-integrable $\Phi$ under identity updates $K_{i}=I$ on $n\leq i<N$), the rescaled probability measure $Q_{n}+\lambda_{*}(Q_{N}-Q_{n})=\{1-(k/b)^{1/2}\}Q_{n}+(k/b)^{1/2}\bar{K}_{n,N}$ matches the exact feature covariance $C_{\Phi}(Q_{n})/(a+n+1)$ of the same-start Dirichlet draw $D\sim\operatorname{DP}\{(a+n)Q_{n}\}$, whereas the original factor $\lambda_{0}$ retains the fraction $N/(a+N)$ of that covariance. Matching covariance does not reproduce the full Dirichlet feature law for any bounded $\Phi$ ($\sup_{x}\|\Phi(x)\|\leq B<\infty$) that is not $Q_{n}$-almost surely constant, even when $F=0$. Indeed, by separability of $\mathcal{H}$ there is a unit vector $u\in\mathcal{H}$ such that $f=\langle u,\Phi\rangle$ is nonconstant under $Q_{n}$, so $m=Q_{n}f<M:=\operatorname{ess\,sup}_{Q_{n}}f\leq B$. Because $\mathsf{E}_{n}^{*}\bar{K}_{n,N}=Q_{n}$ gives $\bar{K}_{n,N}(f>M)=0$ $\mathsf{P}_{n}^{*}$-almost surely, we have $\bar{K}_{n,N}f\leq M$ almost surely; since $\lambda_{0}\theta_{n,N}\leq\lambda_{*}\theta_{n,N}=(k/b)^{1/2}<1$, both rescalings $\lambda\in\{\lambda_{*},\lambda_{0}\}$ satisfy $\{Q_{n}+\lambda(Q_{N}-Q_{n})\}f\leq m+(k/b)^{1/2}(M-m)=:c<M$ $\mathsf{P}_{n}^{*}$-almost surely. On the other hand, setting $\delta=(M-c)/2>0$ and $A=\{x\in E:f(x)\geq M-\delta\}$, we have $0<p_{A}:=Q_{n}(A)<1$ (since $M-\delta>c>m=Q_{n}f$), and applying the Dirichlet process definition to $(A,A^{c})$ (Ferguson, [1973](#bib.bib25), proof of Proposition 1) gives $W:=D(A)\sim\operatorname{Beta}\{sp_{A},s(1-p_{A})\}$. Since $Df\geq(M-\delta)-(1-W)(M-\delta+B)$ exceeds $c$ whenever $1-W<\delta/(M-\delta+B)\in(0,1)$, an event of strictly positive probability, projecting onto $u$ yields $\mathsf{W}_{2,\mathcal{H}}^{2}[\mathcal{L}_{n}^{*}(\{Q_{n}+\lambda(Q_{N}-Q_{n})\}\Phi),\mathcal{L}(D\Phi)]\geq E\{(Df-c)_{+}^{2}\}>0$ for both $\lambda_{*}$ and $\lambda_{0}$. Moreover, neither rescaling promises finite-sample coverage or exact recovery of a general smoothed terminal law. For fixed $a>0$ and $N/n\to r\in(1,\infty)$, we have $(b+1)/k\to r/(r-1)$ and $\lambda_{*}/\lambda_{0}=(1+a/N)^{1/2}\to 1$, so the factor ratio suffices to transfer the proportional-horizon Gaussian limit and leaves the coverage hypotheses unchanged.

For exact finite-sample evaluation of the truncated two-color Pólya urn under $p=q_{0}=1/2$, $a=2$, and $N=2n$ (panel C of Figure 1 of the main paper), write $K\sim\operatorname{Bin}(n,1/2)$ for the observed count of color $1$. Conditional on $K=k$, the Pólya-urn continuation generates $U\mid(K=k)\sim\operatorname{Beta}(k+1,n-k+1)$ and additional color-$1$ count $J\mid(K=k,U)\sim\operatorname{Bin}(n,U)$, yielding the finite discrete forecast $Q_{2n}(1)=(1+k+J)/(2n+2)$ with distribution function $F_{k}$. Under the lower-quantile convention $\xi^{*}_{n,u}=\inf\{x:F_{k}(x)\geq u\}$, the closed equal-tailed interval $[\xi^{*}_{n,\alpha/2},\xi^{*}_{n,1-\alpha/2}]$ contains a target $t$ if and only if $F_{k}(t)\geq\alpha/2$ and $F_{k}(t-)<1-\alpha/2$. Summing $\Pr(K=k)$ over integers $k\in\{0,\ldots,n\}$ satisfying this criterion at $t=1/2$ gives the exact coverages in panel C of Figure 1 of the main paper ($86.68\%$ at $n=100$ and $84.53\%$ at $n=1{,}000$ for $\alpha=0.05$).

<a id="A1.SS7"></a>

### A.7 Refining-grid spatial smoothing and total-variation density limits

**Proof of Proposition 6.1 of the main paper.**

In the nested refining-partition construction of Berti et al. ([2021](#bib.bib13), Example 13) and Berti et al. ([2023a](#bib.bib14), Examples 3–4) (with $a$ denoting $c$ in Example 4), we take dyadic grids so each observation is smoothed while preserving $Q_{m}K_{m}=Q_{m}$. For comparison, Battiston and Cappello ([2026](#bib.bib4), Section 4.3) study almost-c.i.d. recursive kernel smoothers, whereas Hilbert et al. ([2026](#bib.bib38), arXiv:2607.03927v2, (2.1)–(2.2)) construct a predictive kernel density estimator that refits every past observation with the current bandwidth $h_{n}$ (here $X_{i+1}$ retains its earlier cell $A_{i}(X_{i+1})$ even as later cells narrow). When $h_{n}=cn^{-\gamma}$ ($0<\gamma<1$) and the kernel is bounded, symmetric, unimodal at $0$, and has finite first moment, their Theorem 2.7 shows that the weak limit of that estimator almost surely has a Lebesgue density; in one dimension, their Theorem 2.8 gives uniform density convergence, and hence convergence in total variation, for $0<\gamma<1/2$ under smoothness, second-moment, and characteristic-function conditions on the kernel. For the refining-grid continuation, part (c) gives a limiting Lebesgue density and almost-sure total-variation convergence across all $0<\gamma<1$ when $w_{i}\asymp(i+1)^{-\gamma}$. Post-sampling Dirichlet smoothing over order-statistic spacings appears in Banks ([1988](#bib.bib3), Section 2) and Kaplan and Hofmann ([2023](#bib.bib45), Section 2.2). Berti et al. ([2023a](#bib.bib14), Theorem 4) compare working path laws on $\mathbb{R}^{\mathbb{N}}$. Part (c) asks when the terminal draw $Q_{\infty}$ on $\mathbb{R}$ has a Lebesgue density under continuation from a supplied history. Because $Q_{0}$ has a strictly positive Lebesgue density $q_{0}$ on $\mathbb{R}$, every dyadic cell $A\in\mathcal{A}_{i}$ satisfies $Q_{0}(A)>0$; for each fixed Borel set $S\subseteq\mathbb{R}$, $x\mapsto K_{i}(x,S)=\sum_{k\in\mathbb{Z}}1_{[kw_{i},(k+1)w_{i})}(x)Q_{0}(S\cap[kw_{i},(k+1)w_{i}))/Q_{0}([kw_{i},(k+1)w_{i}))$ is Borel measurable, and $S\mapsto K_{i}(x,S)$ is a probability measure for each $x\in\mathbb{R}$, defining a Markov kernel independent of past observations. Inducting on $n\geq 0$ in Equation (2.1) of the main paper gives Equation (6.2) of the main paper on every history $X_{1:n}\in\mathbb{R}^{n}$. Since $J_{0}\leq\cdots\leq J_{m}$, each cell of $\mathcal{A}_{m}$ lies inside a single cell of $\mathcal{A}_{i}$ ($0\leq i<m$), so $g_{m}=dQ_{m}/dQ_{0}$ is strictly positive, bounded by $M_{m}:=\|g_{m}\|_{\infty}<\infty$ on each history, and constant on every cell of $\mathcal{A}_{m}$; hence $Q_{m}(\cdot\mid A)=Q_{0}(\cdot\mid A)$ for all $A\in\mathcal{A}_{m}$, proving $Q_{m}K_{m}=Q_{m}$ on every finite history.

For part (a), let $\sup_{x}\|\Phi(x)\|\leq B$ and $\|\Phi(x)-\Phi(y)\|\leq L_{\Phi}|x-y|$. Since $K_{i}(x,\cdot)$ is supported on $A_{i}(x)$ of width $w_{i}$, $\|R_{i}(x)\|\leq\int K_{i}(x,dy)\|\Phi(y)-\Phi(x)\|\leq L_{\Phi}w_{i}$, and conditional variance minimization gives

$$
\mathfrak{d}_{i}=\int Q_{i}(dx)\,\operatorname{tr}\operatorname{Cov}_{Y\sim K_{i}(x,\cdot)}\{\Phi(Y)\}\leq\int Q_{i}(dx)\!\int K_{i}(x,dy)\|\Phi(y)-\Phi(x)\|^{2}\leq L_{\Phi}^{2}w_{i}^{2}.
$$

Monotonicity $w_{n}\leq w_{n-1}\leq\cdots\leq w_{0}$ and $\sum_{i=0}^{n-1}w_{i}=o(n^{1/2})$ imply $nw_{n}\leq\sum_{i=0}^{n-1}w_{i}=o(n^{1/2})$, so $w_{n}=o(n^{-1/2})\to 0$, and Equation (3.2) of the main paper yields

$$
\Omega_{n}\leq nL_{\Phi}^{2}w_{n}^{2}\sum_{i=n}^{\infty}\frac{1}{(a+i+1)(a+i+2)}=\frac{nL_{\Phi}^{2}w_{n}^{2}}{a+n+1}\longrightarrow 0
$$

on every starting history. Meanwhile, Equation (3.8) of the main paper gives $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\leq n^{1/2}(2aB+L_{\Phi}\sum_{i<n}w_{i})/(a+n)\to 0$ on every path, so the bounded Hilbert central limit theorem gives $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ under $P^{\infty}$. For $\Psi_{2}(x)=\Phi(x)\otimes\Phi(x)$, any $u,v\in\mathcal{H}$ with $\|u\|,\|v\|\leq B$ satisfy $\|u\otimes u-v\otimes v\|_{1}\leq\|(u-v)\otimes u\|_{1}+\|v\otimes(u-v)\|_{1}\leq 2B\|u-v\|$, so $\|\Psi_{2}(x)\|_{1}\leq B^{2}$ and $\|\Psi_{2}(x)-\Psi_{2}(y)\|_{1}\leq 2BL_{\Phi}|x-y|$. Telescoping $(a+n)(Q_{n}\Psi_{2}-\mathbb{P}_{n}\Psi_{2})$ therefore bounds $\|Q_{n}\Psi_{2}-\mathbb{P}_{n}\Psi_{2}\|_{1}\leq(2aB^{2}+2BL_{\Phi}\sum_{i<n}w_{i})/(a+n)\to 0$ pathwise, and combining this with the Bochner strong law in the separable trace-class space gives $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ $P^{\infty}$-almost surely. Along each observed path on which $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$, combining $\mathsf{W}_{2,\mathcal{H}}^{2}\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})\}\leq\Omega_{n}\to 0$ from Equation (3.5) of the main paper with the deterministic-history Dirichlet Gaussian limit in [Section A.4](#A1.SS4) yields $\mathsf{W}_{2,\mathcal{H}}[\mathcal{L}_{n}^{*}\{n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)\},N_{\mathcal{H}}\{0,C_{\Phi}(P)\}]\to 0$ $P^{\infty}$-almost surely. Coverage of $B_{n,\alpha}$ (when $C_{\Phi}(P)\neq 0$) and $I_{n,\alpha}(\ell)$ (when $\langle\ell,C_{\Phi}(P)\ell\rangle>0$) follows from [Lemma A.3](#A1.Thmtheorem3) and linear projection ([Section D.5](#A4.SS5)). For $k_{\sigma}(x,y)=\exp\{-(x-y)^{2}/(2\sigma^{2})\}$, $\|\Phi_{\sigma}(x)\|_{\mathcal{H}_{\sigma}}=1$ and $\|\Phi_{\sigma}(x)-\Phi_{\sigma}(y)\|_{\mathcal{H}_{\sigma}}^{2}=2-2\exp\{-(x-y)^{2}/(2\sigma^{2})\}\leq(x-y)^{2}/\sigma^{2}$; if $C_{\Phi_{\sigma}}(P)=0$, then $\Phi_{\sigma}(X)=P\Phi_{\sigma}$ $P$-almost surely, which forces $P$ to be a point mass since the displayed distance is positive for $x\neq y$. More generally, the Gaussian kernel distinguishes probability measures by Sriperumbudur et al. ([2010](#bib.bib61), Theorem 9), since its spectral measure has full support on $\mathbb{R}$.

For part (b), let $r=dP/dQ_{0}>0$ with $\psi=\log r\in C^{1}(\mathbb{R})$ and $PM<\infty$, where $M(x)=\sup_{|y-x|\leq 1}|\psi^{\prime}(y)|$, and suppose $w_{i}\downarrow 0$ with $\sum_{i=0}^{n-1}w_{i}^{2}=o(n^{1/2})$. Fix a cell $A\in\mathcal{A}_{i}$ of width $w_{i}\leq 1$. For any $x,y,z\in A$, every point $u$ on the segment between $y$ and $z$ satisfies $|u-x|\leq w_{i}\leq 1$, so the mean value theorem gives $|\psi(y)-\psi(z)|\leq w_{i}M(x)$ and hence $\operatorname{osc}_{A}\psi:=\sup_{y,z\in A}\{\psi(y)-\psi(z)\}\leq w_{i}M(x)$ for every $x\in A$. Since $Q_{0}(r\mid A)=\int_{A}r(z)\,Q_{0}(dz\mid A)$, every $y\in A$ satisfies $r(y)/Q_{0}(r\mid A)\geq e^{-\operatorname{osc}_{A}\psi}$, yielding

$$
\operatorname{TV}\bigl{\{}P(\cdot\mid A),Q_{0}(\cdot\mid A)\bigr{\}}=\int_{A}\left\{1-\frac{r(y)}{Q_{0}(r\mid A)}\right\}_{+}Q_{0}(dy\mid A)\leq 1-e^{-\operatorname{osc}_{A}\psi}\leq w_{i}M(x)
$$

for every $x\in A$. For any unit vector $u\in\mathcal{H}$, $\langle u,\Phi\rangle$ has oscillation at most $L_{\Phi}w_{i}$ on $A$; shifting by the midpoint of its range on $A$ gives $|\int_{A}\langle u,\Phi\rangle\,d\{Q_{0}(\cdot\mid A)-P(\cdot\mid A)\}|\leq(L_{\Phi}w_{i})\operatorname{TV}\{P(\cdot\mid A),Q_{0}(\cdot\mid A)\}\leq L_{\Phi}w_{i}^{2}\inf_{x\in A}M(x)\leq L_{\Phi}w_{i}^{2}P(M\mid A)$. Taking the supremum over $\|u\|=1$ and averaging over cells $A\in\mathcal{A}_{i}$ with weights $P(A)$ yields

<a id="A1.E25"></a>

$$
\|PR_{i}\|\leq L_{\Phi}w_{i}^{2}PM,\qquad P\|R_{i}-PR_{i}\|^{2}\leq P\|R_{i}\|^{2}\leq L_{\Phi}^{2}w_{i}^{2}.
\tag{A.25}
$$

Under independent sampling $P^{\infty}$, rewriting Equation (3.8) of the main paper as

$$
(a+n)(Q_{n}\Phi-\mathbb{P}_{n}\Phi)=a(Q_{0}\Phi-P\Phi)+\sum_{i=0}^{n-1}PR_{i}+\sum_{i=0}^{n-1}\left\{R_{i}(X_{i+1})-PR_{i}-\frac{a}{n}\bigl{(}\Phi(X_{i+1})-P\Phi\bigr{)}\right\}
$$

and using independence across $i=0,\ldots,n-1$ gives, for any scalar bounded $f$, the exact finite-sample mean-square identity whose expectations are evaluated by numerical quadrature in panel D of Figure 1 of the main paper,

<a id="A1.E26"></a>

$$
E_{P}\bigl{\{}n(Q_{n}f-\mathbb{P}_{n}f)^{2}\bigr{\}}=\frac{n}{(a+n)^{2}}\left[\left\{a(Q_{0}f-Pf)+\sum_{i=0}^{n-1}PR_{i}\right\}^{2}+\sum_{i=0}^{n-1}\operatorname{Var}_{P}\!\left(R_{i}-\frac{a}{n}f\right)\right],
\tag{A.26}
$$

and for Hilbert-valued $\Phi$, combining ([A.25](#A1.E25)) with $n^{-1}\sum_{i<n}w_{i}^{2}\to 0$ and $n^{-1/2}\sum_{i<n}w_{i}^{2}\to 0$ yields $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ in $L^{2}(P^{\infty})$. Because $w_{i}\downarrow 0$, Cesàro averaging gives $n^{-1}\sum_{i<n}w_{i}\to 0$, so the pathwise telescoping bound $\|Q_{n}\Psi_{2}-\mathbb{P}_{n}\Psi_{2}\|_{1}\leq(2aB^{2}+2BL_{\Phi}\sum_{i<n}w_{i})/(a+n)\to 0$ and the Bochner strong law still give $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ $P^{\infty}$-almost surely. The pathwise loss bound $\Omega_{n}\leq nL_{\Phi}^{2}w_{n}^{2}/(a+n+1)\to 0$ remains valid on every history, yielding $\mathsf{W}_{2,\mathcal{H}}[\mathcal{L}_{n}^{*}(Z_{n}),N_{\mathcal{H}}\{0,C_{\Phi}(P)\}]\to 0$ $P^{\infty}$-almost surely and the stated coverage limits by part (b) of Theorem 3.3 of the main paper.

For the continuation assertion of part (c), fix a starting history $x_{1:n}\in\mathbb{R}^{n}$, so $M_{n}=\|g_{n}\|_{\infty}<\infty$ and $\mathsf{E}_{n,x_{1:n}}^{*}Q_{i}(A)=Q_{n}(x_{1:n},A)\leq M_{n}Q_{0}(A)$ for all $i\geq n$ and Borel $A\subseteq\mathbb{R}$. Fix a compact interval $D=[-K,K]$ ($K>0$), and let $\mathcal{C}_{i}(D)=\{A\in\mathcal{A}_{i}:A\cap D\neq\varnothing\}$, which contains at most $N_{i}(D)\leq 2K/w_{i}+2$ cells. On $L^{2}(D,Q_{0})$, $(g_{i}|_{D})_{i\geq n}$ is a martingale because $g_{i}$ is constant on each cell of $\mathcal{A}_{i}$ and $\mathsf{E}_{i}^{*}[1_{A_{i}(X_{i+1})}(y)/Q_{0}\{A_{i}(X_{i+1})\}]=\sum_{A\in\mathcal{A}_{i}}\{Q_{i}(A)/Q_{0}(A)\}1_{A}(y)=g_{i}(y)$. Bounding conditional variance by the conditional second moment and using $Q_{n}(x_{1:n},A)/Q_{0}(A)\leq M_{n}$ and $Q_{0}(A\cap D)\leq Q_{0}(A)$ give

<a id="A1.E27"></a>

$$
\displaystyle\mathsf{E}_{n,x_{1:n}}^{*}\|g_{i+1}-g_{i}\|_{L^{2}(D,Q_{0})}^{2}\leq\frac{1}{(a+i+1)^{2}}\,\mathsf{E}_{n,x_{1:n}}^{*}\!\int_{D}\frac{1_{A_{i}(X_{i+1})}(y)}{Q_{0}\{A_{i}(X_{i+1})\}^{2}}\,Q_{0}(dy)
$$

$$
\displaystyle=\frac{1}{(a+i+1)^{2}}\sum_{A\in\mathcal{C}_{i}(D)}\frac{Q_{n}(x_{1:n},A)Q_{0}(A\cap D)}{Q_{0}(A)^{2}}\leq\frac{M_{n}N_{i}(D)}{(a+i+1)^{2}}.
\tag{A.27}
$$

Since $\sum_{i=0}^{\infty}\{w_{i}(a+i+1)^{2}\}^{-1}<\infty$, ([A.27](#A1.E27)) is summable over $i\geq n$, so $(g_{N}|_{D})_{N\geq n}$ is $L^{2}(D,Q_{0})$-bounded and converges $\mathsf{P}_{n,x_{1:n}}^{*}$-almost surely and in $L^{2}(D,Q_{0})$ (hence in $L^{1}(D,Q_{0})$) on every interval $D=[-m,m]$ ($m\in\mathbb{N}$), defining a consistent nonnegative Borel limit $g_{\infty}$ on $\mathbb{R}$. By [Lemma A.1](#A1.Thmtheorem1), $(Q_{N})_{N\geq n}$ is uniformly tight and converges weakly $\mathsf{P}_{n,x_{1:n}}^{*}$-almost surely to $Q_{\infty}=\mathcal{T}$. Integrating against compactly supported continuous functions identifies $Q_{\infty}(S)=\int_{S}g_{\infty}\,dQ_{0}$ first on bounded Borel sets and then on all Borel sets by monotone convergence, so $\int_{\mathbb{R}}g_{\infty}\,dQ_{0}=Q_{\infty}(\mathbb{R})=1$ and $Q_{\infty}\ll Q_{0}\ll\mathrm{Leb}$ $\mathsf{P}_{n,x_{1:n}}^{*}$-almost surely. Moreover, for each $m\in\mathbb{N}$, $\operatorname{TV}(Q_{N},Q_{\infty})\leq\frac{1}{2}\|g_{N}-g_{\infty}\|_{L^{1}([-m,m],Q_{0})}+\frac{1}{2}Q_{N}([-m,m]^{c})+\frac{1}{2}Q_{\infty}([-m,m]^{c})$; letting $N\to\infty$ via local $L^{1}$ convergence and Doob’s uniform tail bound from the proof of [Lemma A.1](#A1.Thmtheorem1) and then $m\to\infty$ gives $\operatorname{TV}(Q_{N},Q_{\infty})\to 0$ $\mathsf{P}_{n,x_{1:n}}^{*}$-almost surely. The local-$L^{2}(Q_{0})$ bound in ([A.27](#A1.E27)) likewise verifies the moment hypothesis of Berti, Pratelli and Rigo ([2013](#bib.bib9), Theorem 4) with $\lambda=Q_{0}$ and $p=2$ on the c.i.d. continuation tail. Each compact set lies in some $D$, and the successive predictive densities give absolute continuity of every finite tail law with respect to the corresponding product of $Q_{0}$. Their Theorem 1 then gives convergence in total variation.

For the external assertion of part (c), note first that because $w_{i}=2^{-J_{i}}$ is nonincreasing, summability of $\sum_{i=0}^{\infty}\{w_{i}(a+i+1)^{2}\}^{-1}$ implies $\sum_{i=n}^{2n-1}\{w_{i}(a+i+1)^{2}\}^{-1}\geq n/\{w_{n}(a+2n+1)^{2}\}\to 0$ and hence $nw_{n}\to\infty$ (the external proof below uses only $J_{i}\to\infty$ and $nw_{n}\to\infty$). Let $P\ll\mathrm{Leb}$, so $P\ll Q_{0}$ with Radon–Nikodym derivative $g=dP/dQ_{0}\in L^{1}(Q_{0})$. Under $P^{\infty}$, $E_{P}Q_{n}$ has $Q_{0}$-density $\bar{g}_{n}=(a+n)^{-1}\{a+\sum_{i=0}^{n-1}E_{Q_{0}}(g\mid\sigma(\mathcal{A}_{i}))\}$. Because $J_{i}\to\infty$, the increasing $\sigma$-fields $\sigma(\mathcal{A}_{i})$ generate $\mathcal{B}(\mathbb{R})$, so Doob’s $L^{1}(Q_{0})$ martingale convergence theorem and Cesàro averaging give $\operatorname{TV}(E_{P}Q_{n},P)=\frac{1}{2}\|\bar{g}_{n}-g\|_{L^{1}(Q_{0})}\to
0$. Fix $K>w_{0}$ and put $\mathcal{C}_{n,K}=\mathcal{C}_{n}([-K,K])$ and $U_{n,K}=\bigcup_{A\in\mathcal{C}_{n,K}}A$, so $|\mathcal{C}_{n,K}|\leq 2K/w_{n}+2$ and $[-K,K]\subseteq U_{n,K}$. Since both $g_{n}$ and $\bar{g}_{n}$ are constant on every $A\in\mathcal{A}_{n}$, $\int_{U_{n,K}}|g_{n}-\bar{g}_{n}|\,dQ_{0}=\sum_{A\in\mathcal{C}_{n,K}}|Q_{n}(A)-E_{P}Q_{n}(A)|$. For $0\leq i<n$, the independent vectors $V_{i}=(K_{i}(X_{i+1},A))_{A\in\mathcal{C}_{n,K}}$ have nonnegative entries summing to at most $1$, so $E_{P}\|V_{i}-E_{P}V_{i}\|_{2}^{2}\leq E_{P}\|V_{i}\|_{2}^{2}\leq 1$, and Cauchy–Schwarz gives

$$
\displaystyle E_{P}\int_{U_{n,K}}|g_{n}-\bar{g}_{n}|\,dQ_{0}\leq|\mathcal{C}_{n,K}|^{1/2}\left[\sum_{A\in\mathcal{C}_{n,K}}\operatorname{Var}_{P}\{Q_{n}(A)\}\right]^{1/2}
$$

$$
\displaystyle\leq\frac{\{|\mathcal{C}_{n,K}|n\}^{1/2}}{a+n}=O\bigl{\{}(nw_{n})^{-1/2}\bigr{\}}\longrightarrow 0
$$

because $nw_{n}\to\infty$. Since $K_{i}(x,U_{n,K}^{c})=0$ whenever $|x|\leq K-w_{0}$, we also have $E_{P}\int_{U_{n,K}^{c}}|g_{n}-\bar{g}_{n}|\,dQ_{0}\leq 2E_{P}Q_{n}(U_{n,K}^{c})\leq\{2a/(a+n)\}Q_{0}([-K,K]^{c})+2P(|X|>K-w_{0})$. Sending $n\to\infty$ and then $K\to\infty$ gives $E_{P}\operatorname{TV}(Q_{n},E_{P}Q_{n})\to 0$ and hence $E_{P}\operatorname{TV}(Q_{n},P)\to 0$. Finally, altering a single coordinate of $x_{1:n}\in\mathbb{R}^{n}$ changes $Q_{n}$ in normalized total variation by at most $(a+n)^{-1}$; by independence the corresponding conditional expectations have range of length at most $(a+n)^{-1}$ at each step. The upper-tail bound of McDiarmid ([1989](#bib.bib52), Theorem 6.7) gives $P^{\infty}\{\operatorname{TV}(Q_{n},P)-E_{P}\operatorname{TV}(Q_{n},P)>\varepsilon\}\leq\exp\{-2\varepsilon^{2}(a+n)^{2}/n\}$ for every $\varepsilon>0$, which is summable in $n$, so the Borel–Cantelli lemma yields $\operatorname{TV}(Q_{n},P)\to 0$ $P^{\infty}$-almost surely. ∎

##### Second-order cell drift and exactness at $\gamma=1/4$

Assume the density and log-ratio hypotheses of part (b) of Proposition 6.1 of the main paper (without its schedule rate condition $\sum_{i<n}w_{i}^{2}=o(n^{1/2})$), namely that $Q_{0}$ has a strictly positive Lebesgue density $q_{0}$ (not assumed continuous) and $r=dP/dQ_{0}$ admits a strictly positive version with $\psi=\log r\in C^{1}(\mathbb{R})$ and $PM<\infty$ for $M(x)=\sup_{|y-x|\leq 1}|\psi^{\prime}(y)|$, and let $f:\mathbb{R}\to\mathbb{R}$ be bounded and $C^{1}(\mathbb{R})$ with bounded derivative $f^{\prime}$. Write $K_{w}$ for the cell kernel Equation (6.1) of the main paper at dyadic width $w\in(0,1]$ and $A_{w}(x)=[a_{w}(x),a_{w}(x)+w)$ for the cell containing $x$. On each cell $A=A_{w}(x)$, the cell-conditional drift satisfies

$$
Q_{0}(f\mid A)-P(f\mid A)=Q_{0}(f\mid A)-\frac{Q_{0}(fr\mid A)}{Q_{0}(r\mid A)}=-\frac{\operatorname{Cov}_{Q_{0}(\cdot\mid A)}(f,r)}{Q_{0}(r\mid A)}.
$$

By Lebesgue’s differentiation theorem, Lebesgue-almost every (hence $P$-almost every) $x\in\mathbb{R}$ is a Lebesgue point of $q_{0}\in L^{1}(\mathbb{R})$ with $q_{0}(x)>0$. Because $A_{w}(x)\subseteq[x-w,x+w]$, the cell mean error satisfies

$$
\frac{1}{w}\int_{A_{w}(x)}|q_{0}(y)-q_{0}(x)|\,dy\leq\frac{2}{2w}\int_{x-w}^{x+w}|q_{0}(y)-q_{0}(x)|\,dy\longrightarrow 0\qquad(w\downarrow 0).
$$

Consequently $\bar{q}_{w}(x):=w^{-1}Q_{0}\{A_{w}(x)\}\to q_{0}(x)>0$, and the rescaled conditional density $h_{w,x}(u)=q_{0}\{a_{w}(x)+wu\}/\bar{q}_{w}(x)$ on $[0,1)$ converges to $1$ in $L^{1}[0,1)$ as $w\downarrow 0$, since $\int_{0}^{1}|h_{w,x}(u)-1|\,du\leq\bar{q}_{w}(x)^{-1}[w^{-1}\int_{A_{w}(x)}|q_{0}(y)-q_{0}(x)|\,dy+|q_{0}(x)-\bar{q}_{w}(x)|]\to 0$ (when $q_{0}$ is continuous, $h_{w,x}\to 1$ uniformly on $[0,1)$ at every $x\in\mathbb{R}$). In particular, the coordinate variance under $h_{w,x}$ tends to $1/12$. First-order Taylor expansions of $f$ and $r$ around $x$ have remainders $o(w)$ uniformly on $A_{w}(x)$; centering removes constants, so $L^{1}[0,1)$ convergence gives $w^{-2}\operatorname{Cov}_{Q_{0}(\cdot\mid A_{w}(x))}(f,r)\to f^{\prime}(x)r^{\prime}(x)/12$ while $Q_{0}(r\mid A_{w}(x))\to r(x)$, yielding $w^{-2}\{Q_{0}(f\mid A_{w}(x))-P(f\mid A_{w}(x))\}\to-f^{\prime}(x)\psi^{\prime}(x)/12$ for $P$-almost every $x\in\mathbb{R}$ (and for every $x\in\mathbb{R}$ when $q_{0}$ is continuous). Because the cell total-variation estimate in the proof of part (b) (which uses only $w\leq 1$ and these density and log-ratio hypotheses) bounds $|Q_{0}(f\mid A_{w}(x))-P(f\mid A_{w}(x))|\leq\|f^{\prime}\|_{\infty}w^{2}M(x)$ with $PM<\infty$, averaging over $P$ and applying dominated convergence yields

<a id="A1.E28"></a>

$$
P(K_{w}f-f)=-\frac{w^{2}}{12}P(f^{\prime}\psi^{\prime})+o(w^{2})\qquad(w\downarrow 0).
\tag{A.28}
$$

Let $w_{i}\downarrow 0$, put $S_{n}=\sum_{i=0}^{n-1}w_{i}^{2}$, $\sigma^{2}=\operatorname{Var}_{P}(f)>0$, $\kappa=-P(f^{\prime}\psi^{\prime})/12$, and $\delta_{n}=\kappa S_{n}/(\sigma n^{1/2})$, and fix any $\alpha\in(0,1)$ with $z=z_{1-\alpha/2}$. By ([A.25](#A1.E25)) and ([A.26](#A1.E26)), the centered residual sum in $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)$ has variance $O(S_{n}/n+n^{-1})\to 0$ and the starting weight contributes $O(n^{-1/2})$, while $w_{i}\downarrow 0$ still gives $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ and $\Omega_{n}(f)\to 0$, so the scaled conditional endpoints around $Q_{n}f$ converge $P^{\infty}$-almost surely to $\pm\sigma z$. By ([A.28](#A1.E28)), the deterministic drift in $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)$ is $O(n^{-1/2})$ when $S_{n}$ stays bounded and $\{\kappa+o(1)\}S_{n}/n^{1/2}$ by weighted averaging when $S_{n}\to\infty$. Whenever $\kappa\neq 0$, passing from any subsequence of $\mathbb{N}$ to a further subsequence along which $S_{n}/n^{1/2}$ converges in $[0,\infty]$ and applying the shifted sampling central limit theorem at finite limits (or escape to infinity when $S_{n}/n^{1/2}\to\infty$) yield, even for oscillating schedules,

$$
P^{\infty}\bigl{\{}Pf\in I_{n,\alpha}(f)\bigr{\}}=\Phi_{\mathrm{N}}(z-\delta_{n})-\Phi_{\mathrm{N}}(-z-\delta_{n})+o(1).
$$

Now suppose $P\neq Q_{0}$. Since $r=e^{\psi}\not\equiv 1$ integrates to $1$ under $Q_{0}$, $\psi^{\prime}$ is not identically zero and by continuity has constant strict sign on some nonempty bounded open interval $(u,v)$. Letting $f(x)=\int_{-\infty}^{x}\tau(y)\,dy$ be the primitive of a nonnegative continuous tent $\tau$ supported in $[u,v]$ and strictly positive on an open subinterval, $f$ is bounded and $C^{1}(\mathbb{R})$ with bounded derivative $\tau$, has $\operatorname{Var}_{P}(f)>0$ by full support of $P$, and satisfies $\kappa=-P(\tau\psi^{\prime})/12\neq 0$. Hence for each fixed $P\neq Q_{0}$ obeying the density and log-ratio hypotheses of part (b), each refining dyadic schedule $w_{i}\downarrow 0$, and any single fixed interior level $\alpha\in(0,1)$, having $P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\to 1-\alpha$ (or $\liminf_{n\to\infty}P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\geq 1-\alpha$) for every bounded $C^{1}$ feature $f$ with bounded derivative and $\operatorname{Var}_{P}(f)>0$ is equivalent to $S_{n}=o(n^{1/2})$ (for $w_{i}\asymp(i+1)^{-\gamma}$, equivalently $\gamma>1/4$); sufficiency is part (b) and necessity uses the tent witness together with strict decrease of $t\mapsto\Phi_{\mathrm{N}}(z-t)-\Phi_{\mathrm{N}}(-z-t)$ on $[0,\infty]$. No necessity assertion is made pointwise for a feature with $\kappa=0$, and at $P=Q_{0}$ the cell drift vanishes identically.

For a worked example, take $Q_{0}=N(0,1)$, $P=N(1/2,1)$, and $f(x)=\sin x$. Then $\psi(x)=x/2-1/8$, $\psi^{\prime}(x)=1/2$, $f^{\prime}(x)=\cos x$, and $P(\cos X)=\operatorname{Re}E_{P}(e^{iX})=e^{-1/2}\cos(1/2)$, so $\kappa=-e^{-1/2}\cos(1/2)/24\approx-0.02217836<0$. By the shift formula above, at $\gamma=1/4$ ($w_{i}\asymp(i+1)^{-1/4}$), $S_{n}/n^{1/2}$ stays bounded away from zero, keeping $\limsup_{n\to\infty}P^{\infty}\{Pf\in I_{n,\alpha}(f)\}<1-\alpha$ for every $\alpha\in(0,1)$ even if dyadic rounding prevents a single limit; for $0<\gamma<1/4$, $S_{n}/n^{1/2}\to\infty$ makes the root-$n$ centering error diverge (illustrated by panel D of Figure 1 of the main paper at $\gamma=1/5$) and drives coverage to zero at every fixed $\alpha\in(0,1)$.

<a id="A1.SS8"></a>

### A.8 Proof of the local coverage converse

**Proof of Theorem 3.5 of the main paper.**

Whenever Equation (3.11) of the main paper holds for every $\alpha\in D$ with $(0,\alpha_{0})\subseteq\overline{D}$ ($\alpha_{0}\in(0,1]$), nesting $I_{n,\alpha^{\prime}}(f)\subseteq I_{n,\alpha}(f)$ ($0<\alpha\leq\alpha^{\prime}<1$) extends Equation (3.11) of the main paper to every $\alpha\in(0,\alpha_{0})$ by approximating $\alpha$ from above in $D\cap(\alpha,\alpha_{0})$; in particular, density in $(0,1)$ ($\alpha_{0}=1$) extends it to all $\alpha\in(0,1)$. Write $g=(f-Pf)/\sigma$, so $Pg=0$, $Pg^{2}=1$, $\|g\|_{\infty}\leq 2\|f\|_{\infty}/\sigma<\infty$, $P_{n,h}g=hn^{-1/2}$, and $P_{n,h}f\in I_{n,\alpha}(f)$ if and only if $hn^{-1/2}\in I_{n,\alpha}(g)$. Put $u=1-\alpha\in(0,1)$ and $J_{n}(u)=n^{1/2}I_{n,1-u}(g)=[n^{1/2}\xi^{*}_{n,(1-u)/2}(g),\,n^{1/2}\xi^{*}_{n,(1+u)/2}(g)]$, so Equation (3.11) of the main paper on $(0,\alpha_{0})$ states $\liminf_{n\to\infty}P_{n,h}^{\otimes n}\{h\in J_{n}(u)\}\geq u$ for all $h\in\mathbb{R}$ and $u\in(1-\alpha_{0},1)$.

##### Step 1: Tightness and subsequential limit at $h=0$

Set $T_{n}=n^{1/2}\mathbb{P}_{n}g$, $Y_{n}=n^{1/2}Q_{n}g$, $\mu_{n}=\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}$, and $D_{n}=\Omega_{n}(g)\geq 0$. Under $P^{\infty}$, $T_{n}\Rightarrow N(0,1)$, and Equation (3.4) of the main paper gives

<a id="A1.E29"></a>

$$
\int_{\mathbb{R}}x^{2}\,\mu_{n}(dx)=\frac{n}{a+n+1}\operatorname{Var}_{Q_{n}}(g)-D_{n}.
\tag{A.29}
$$

Without assuming Equation (3.12) of the main paper, ([A.18](#A1.E18)) applied to $g$ bounds $\int x^{4}\,\mu_{n}(dx)\leq 3\|g\|_{\infty}^{4}<\infty$ on every history, so $(\mu_{n})_{n\geq 1}$ lies in a deterministic compact subset of $(\mathcal{P}_{2}(\mathbb{R}),\mathsf{W}_{2})$. For each fixed $u\in(0,1)$, Chebyshev’s inequality and $\int x^{2}\,\mu_{n}(dx)\leq\|g\|_{\infty}^{2}$ bound both endpoints of $J_{n}(u)-Y_{n}$ in magnitude by $M_{u}:=2^{1/2}\|g\|_{\infty}(1-u)^{-1/2}$. Hence $\{0\in J_{n}(u)\}\subseteq\{|Y_{n}|\leq M_{u}\}$, so Equation (3.11) of the main paper at $h=0$ yields $\limsup_{n\to\infty}P^{\otimes n}(|Y_{n}|>M_{u})\leq 1-u$, and sending $u\uparrow 1$ (using only arbitrarily large $u\in(1-\alpha_{0},1)$) proves tightness of $(Y_{n})_{n\geq 1}$ under $P^{\infty}$.

Assume part (a)(i). From any subsequence of $\mathbb{N}$, extract a further subsequence along which $(T_{n},Y_{n},\mu_{n})\Rightarrow(T,Y,\mu)$ in $\mathbb{R}\times\mathbb{R}\times(\mathcal{P}_{2}(\mathbb{R}),\mathsf{W}_{2})$ under $P^{\otimes n}$, with joint limit law $R_{0}$. Then $T\sim N(0,1)$ under $R_{0}$ and $\int x\,\mu(dx)=0$ $R_{0}$-almost surely.

##### Step 2: Tilt transfer, width continuity, and application of Lemma 3.4 of the main paper

Fix $h\in\mathbb{R}$, and write $L_{n,h}=dP_{n,h}^{\otimes n}/dP^{\otimes n}=\prod_{j=1}^{n}\{1+hn^{-1/2}g(X_{j})\}$ for $n>h^{2}\|g\|_{\infty}^{2}$. Because $g$ is bounded with $Pg=0$ and $Pg^{2}=1$, Taylor’s theorem gives $\log L_{n,h}=hT_{n}-\frac{1}{2}h^{2}\mathbb{P}_{n}g^{2}+O_{h}(n^{-1/2})=hT_{n}-\frac{1}{2}h^{2}+o_{P^{\infty}}(1)$, while $E_{P}(L_{n,h}^{2})=(1+h^{2}/n)^{n}\leq e^{h^{2}}$ gives uniform integrability and contiguity. Applying van der Vaart ([1998](#bib.bib64), Theorem 6.6) to bounded continuous functionals on $\mathbb{R}^{2}\times\mathcal{P}_{2}(\mathbb{R})$ shows that $(T_{n},Y_{n},\mu_{n})$ converges in distribution under $P_{n,h}^{\otimes n}$ to the tilted law $dR_{h}=e^{hT-h^{2}/2}\,dR_{0}$.

For $\nu\in\mathcal{P}_{2}(\mathbb{R})$ and $p\in(0,1)$, write $q_{\nu}(p)=\inf\{x\in\mathbb{R}:\nu((-\infty,x])\geq p\}$, and for $u\in(0,1)$ set $m_{\nu}(u)=\tfrac{1}{2}[q_{\nu}\{(1+u)/2\}+q_{\nu}\{(1-u)/2\}]$ and $r_{\nu}(u)=\tfrac{1}{2}[q_{\nu}\{(1+u)/2\}-q_{\nu}\{(1-u)/2\}]\geq 0$. Each monotone map $q_{\nu}$ has at most countably many discontinuities on $(0,1)$, so Fubini’s theorem yields a deterministic Lebesgue-full set $U_{0}\subseteq(0,1)$ such that, for every $u\in U_{0}$, both $(1-u)/2$ and $(1+u)/2$ are $R_{0}$-almost-sure (and by equivalence $R_{h}$-almost-sure) continuity points of $q_{\mu}$. Because weak convergence $\nu_{k}\to\nu$ gives $q_{\nu_{k}}(p)\to q_{\nu}(p)$ at continuity points of $q_{\nu}$, for every $u\in U_{0}$ and $h\in\mathbb{R}$ we obtain $(Y_{n}+m_{\mu_{n}}(u)-h,\,r_{\mu_{n}}(u))\Rightarrow(Y+m_{\mu}(u)-h,\,r_{\mu}(u))$ under $P_{n,h}^{\otimes n}$. The Portmanteau closed-set inequality on $\{(x,r)\in\mathbb{R}\times[0,\infty):|x|\leq r\}$ then yields

<a id="A1.E30"></a>

$$
R_{h}\bigl{\{}|Y+m_{\mu}(u)-h|\leq r_{\mu}(u)\bigr{\}}\geq\limsup_{k\to\infty}P_{n_{k},h}^{\otimes n_{k}}\bigl{\{}h\in J_{n_{k}}(u)\bigr{\}}\geq u.
\tag{A.30}
$$

On $(\mathcal{P}_{2}(\mathbb{R}),\mathsf{W}_{2})$, the quantile map $\nu\mapsto q_{\nu}\in L^{2}(0,1)$ is an isometry ($\mathsf{W}_{2}^{2}(\nu,\nu^{\prime})=\int_{0}^{1}\{q_{\nu}(p)-q_{\nu^{\prime}}(p)\}^{2}\,dp$), and taking paired half-differences $r_{\nu}(u)=\tfrac{1}{2}[q_{\nu}\{(1+u)/2\}-q_{\nu}\{(1-u)/2\}]$ is a bounded linear map from $L^{2}(0,1)$ to $L^{2}(0,1)$. Hence $\nu\mapsto\int_{0}^{1}r_{\nu}(u)^{2}\,du$ is continuous on $(\mathcal{P}_{2}(\mathbb{R}),\mathsf{W}_{2})$. Since $W_{n}=\int_{0}^{1}r_{\mu_{n}}(u)^{2}\,du$ and $(W_{n}-1)_{+}\to 0$ in $P^{\infty}$-probability, we have $\int_{0}^{1}r_{\mu}(u)^{2}\,du\leq 1$ $R_{0}$-almost surely, and hence $E_{R_{h}}\int_{0}^{1}r_{\mu}(u)^{2}\,du\leq 1$ for every $h\in\mathbb{R}$.

Applying Lemma 3.4 of the main paper with $U=(Y,\mu)$, $C_{u}=Y+m_{\mu}(u)$, and $r_{u}=r_{\mu}(u)$ gives $Y+m_{\mu}(u)=T$ and $r_{\mu}(u)=z_{(1+u)/2}$ for Lebesgue-almost every $u\in(0,1)$, $R_{0}$-almost surely. Adding and subtracting identifies $Y+q_{\mu}(p)=T+\Phi_{\mathrm{N}}^{-1}(p)$ for Lebesgue-almost every $p\in(0,1)$, so the shifted law $Y+\mu$ equals $N(T,1)$ $R_{0}$-almost surely. Because $\int x\,\mu(dx)=0$, taking expectations yields $Y=T$ and hence $\mu=N(0,1)$ $R_{0}$-almost surely. Thus $\mathsf{W}_{2}(Y-T+\mu,N(0,1))=0$ at every subsequential limit, which proves $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-\mathbb{P}_{n}f)\},N(0,\sigma^{2})]\to 0$ in $P^{\infty}$-probability, establishing (a)(i) $\Rightarrow$ (a)(ii).

##### Step 3: Converse, compact uniformity, and Bayesian-bootstrap equivalence

At any fixed $n\geq 1$ and history, write $\Delta_{n}=\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-\mathbb{P}_{n}f)\},N(0,\sigma^{2})]$ in original units, $\delta_{n}=\Delta_{n}/\sigma=\mathsf{W}_{2}(Y_{n}-T_{n}+\mu_{n},N(0,1))$, $d_{n}=Y_{n}-T_{n}=n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)/\sigma$, $v_{n}=\int_{\mathbb{R}}x^{2}\,\mu_{n}(dx)=W_{n}+\int_{0}^{1}m_{\mu_{n}}(u)^{2}\,du$, and $z(u)=z_{(1+u)/2}$ on $u\in(0,1)$ (so $\int_{0}^{1}z(u)^{2}\,du=1$ and $\int_{0}^{1}m_{\mu_{n}}(u)\,du=0$). Pairing $(1\pm u)/2$ in the $L^{2}(0,1)$ quantile isometry from Step 2 gives

$$
\displaystyle\delta_{n}^{2}=d_{n}^{2}+\int_{0}^{1}m_{\mu_{n}}(u)^{2}\,du+\int_{0}^{1}\{r_{\mu_{n}}(u)-z(u)\}^{2}\,du
$$

$$
\displaystyle=d_{n}^{2}+v_{n}+1-2\int_{0}^{1}r_{\mu_{n}}(u)z(u)\,du\geq d_{n}^{2}+(v_{n}-W_{n})+(W_{n}^{1/2}-1)^{2}\geq d_{n}^{2}+(v_{n}^{1/2}-1)^{2},
$$

where the first inequality uses Cauchy–Schwarz ($\int_{0}^{1}r_{\mu_{n}}(u)z(u)\,du\leq W_{n}^{1/2}$) and the second uses $W_{n}\leq v_{n}$. Suppose (a)(ii) holds, i.e., $\Delta_{n}\to 0$ in $P^{\infty}$-probability. The paired bound immediately forces $d_{n}\to 0$, $\int_{0}^{1}m_{\mu_{n}}(u)^{2}\,du\to 0$, $W_{n}\to 1$ (so $(W_{n}-1)_{+}\to 0$), and $v_{n}\to 1$ in $P^{\infty}$-probability without any variance ceiling. Fix $\alpha\in(0,1)$ and $M<\infty$, and let $(h_{n})$ be any sequence in $[-M,M]$. Since $E_{P}(L_{n,h_{n}}^{2})=(1+h_{n}^{2}/n)^{n}\leq e^{M^{2}}$, Cauchy–Schwarz transfers convergence in $P^{\otimes n}$-probability to $P_{n,h_{n}}^{\otimes n}$-probability, so the endpoints of $J_{n}(1-\alpha)-T_{n}$ converge to $\pm z_{1-\alpha/2}$ in $P_{n,h_{n}}^{\otimes n}$-probability, while the bounded Lindeberg central limit theorem gives $T_{n}-h_{n}=n^{1/2}(\mathbb{P}_{n}g-P_{n,h_{n}}g)\Rightarrow N(0,1)$ under $P_{n,h_{n}}^{\otimes n}$. Slutsky’s theorem yields $P_{n,h_{n}}^{\otimes n}\{P_{n,h_{n}}f\in I_{n,\alpha}(f)\}\to 1-\alpha$; since $(h_{n})$ in $[-M,M]$ was arbitrary, $\sup_{|h|\leq M}|P_{n,h}^{\otimes n}\{P_{n,h}f\in I_{n,\alpha}(f)\}-(1-\alpha)|\to 0$, establishing (a)(ii) $\Rightarrow$ (a)(i) and the uniform-coverage claim.

To prove (a)(ii) $\Leftrightarrow$ (a)(iii), realize the Bayesian bootstrap (Rubin, [1981](#bib.bib59)) conditionally given $X_{1:n}$ via independent unit exponentials $E_{1},\ldots,E_{n}$ as $B_{n}f=(\sum_{j=1}^{n}E_{j}f(X_{j}))/\sum_{j=1}^{n}E_{j}$. Along $P^{\infty}$-almost every observed trajectory, $\operatorname{Var}_{\mathbb{P}_{n}}(f)\to\sigma^{2}>0$ and $\sup_{x}|f(x)|\leq B_{f}<\infty$, so the conditional Lindeberg central limit theorem gives $n^{-1/2}\sum_{j=1}^{n}(E_{j}-1)\{f(X_{j})-\mathbb{P}_{n}f\}\Rightarrow N(0,\sigma^{2})$ while $n^{-1}\sum_{j=1}^{n}E_{j}\to 1$ in probability; hence $n^{1/2}(B_{n}f-\mathbb{P}_{n}f)\Rightarrow N(0,\sigma^{2})$ conditionally $P^{\infty}$-almost surely. By the Dirichlet moment formulas (Ferguson, [1973](#bib.bib25), Theorems 3–4), its conditional second moment is $n\operatorname{Var}_{\mathbb{P}_{n}}(f)/(n+1)\to\sigma^{2}$ almost surely, upgrading convergence to $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(B_{n}f-\mathbb{P}_{n}f)\},N(0,\sigma^{2})]\to 0$ $P^{\infty}$-almost surely. The triangle inequality in $\mathsf{W}_{2}$ proves (ii) $\Leftrightarrow$ (iii).

##### Step 4: Part (b) under the predictive-variance ceiling

Pairing the quantiles of $\mu_{n}$ at $(1+u)/2$ and $(1-u)/2$ gives

$$
W_{n}=\int_{0}^{1}r_{\mu_{n}}(u)^{2}\,du\leq\int_{0}^{1}\bigl{\{}m_{\mu_{n}}(u)^{2}+r_{\mu_{n}}(u)^{2}\bigr{\}}\,du=\int_{\mathbb{R}}x^{2}\,\mu_{n}(dx)=\frac{n}{a+n+1}\operatorname{Var}_{Q_{n}}(g)-D_{n},
$$

using ([A.29](#A1.E29)), which is Equation (3.13) of the main paper. Under Equation (3.12) of the main paper, $W_{n}\leq 1+o_{P^{\infty}}(1)$, so $(W_{n}-1)_{+}\to 0$ in $P^{\infty}$-probability automatically. If (iv) holds, Lemma 3.2 of the main paper gives $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-Q_{n}f)\},N(0,\sigma^{2})]\to 0$ in $P^{\infty}$-probability, and shifting by $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)=o_{P^{\infty}}(1)$ yields (ii). Conversely, put $t_{n}=\min\{1,(\delta_{n}^{2}-d_{n}^{2})^{1/2}\}\in[0,1]$, $c_{n}=n/(a+n+1)$, and $V_{n}=\operatorname{Var}_{Q_{n}}(f)$. By Step 3, $(1-v_{n}^{1/2})_{+}\leq t_{n}$, so $(1-v_{n})_{+}\leq 2t_{n}-t_{n}^{2}\leq 2\delta_{n}$ and $(\sigma^{2}-\sigma^{2}v_{n})_{+}\leq\sigma^{2}(2t_{n}-t_{n}^{2})\leq 2\sigma\Delta_{n}$. Multiplying ([A.29](#A1.E29)) by $\sigma^{2}$ gives $\sigma^{2}v_{n}=c_{n}V_{n}-\Omega_{n}(f)$, equivalently the bookkeeping identity $\Omega_{n}(f)+(1-c_{n})V_{n}+(\sigma^{2}-V_{n})_{+}=(V_{n}-\sigma^{2})_{+}+\sigma^{2}(1-v_{n})$. Since all three left-hand terms are nonnegative and $|V_{n}-\sigma^{2}|=(V_{n}-\sigma^{2})_{+}+(\sigma^{2}-V_{n})_{+}$, both cases $V_{n}\geq\sigma^{2}$ and $V_{n}<\sigma^{2}$ yield

$$
\max\bigl{\{}\Omega_{n}(f),\,|\operatorname{Var}_{Q_{n}}(f)-\sigma^{2}|\bigr{\}}\leq\bigl{[}\operatorname{Var}_{Q_{n}}(f)-\sigma^{2}\bigr{]}_{+}+\sigma^{2}(2t_{n}-t_{n}^{2})\leq\bigl{[}\operatorname{Var}_{Q_{n}}(f)-\sigma^{2}\bigr{]}_{+}+2\sigma\Delta_{n}.
$$

Hence (a)(ii) ($\Delta_{n}\to 0$ in $P^{\infty}$-probability) together with Equation (3.12) of the main paper forces $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\to 0$, $\Omega_{n}(f)\to 0$, and $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ in $P^{\infty}$-probability, proving (ii) $\Rightarrow$ (iv). Since Step 3 already equates (ii) with (iii) and shows that (ii) implies Equation (3.11) of the main paper (and compact-shift uniformity) at every $\alpha\in(0,1)$, fix any $\alpha_{0}\in(0,1)$ and any set $D\subseteq(0,1)$ with $(0,\alpha_{0})\subseteq\overline{D}$; it remains only to prove that Equation (3.12) of the main paper together with Equation (3.11) of the main paper for every fixed $h\in\mathbb{R}$ and every $\alpha\in D$ implies (ii).

Define $\mathcal{G}\subset\mathcal{P}_{2}(\mathbb{R})$ as the class of probability laws $\nu$ admitting a joint law of $(X,A,Z)$ with $X\sim\nu$, $A\in[0,1]$ almost surely, $Z\sim N(0,1)$ independent of $(X,A)$, and $X+(1-A)^{1/2}Z\sim N(0,1)$. Writing $X=\{X+(1-A)^{1/2}Z\}-(1-A)^{1/2}Z$ puts $X\in L^{2}$ for every $\nu\in\mathcal{G}$, and independence gives $E(X)=0$ and $E(X^{2})=E(A)\leq 1$, so indeed $\mathcal{G}\subset\mathcal{P}_{2}(\mathbb{R})$. Moreover, $\mathcal{G}$ is closed under weak convergence (hence in $\mathsf{W}_{2}$): if $\nu_{m}\in\mathcal{G}$ converges weakly to $\nu$ with realizations $(X_{m},A_{m},Z_{m})$, tightness in $\mathbb{R}\times[0,1]\times\mathbb{R}$ yields a subsequential weak limit $(X,A,Z)$ with $X\sim\nu$, $A\in[0,1]$ almost surely, $Z\sim N(0,1)$ independent of $(X,A)$ (by factorization of joint characteristic functions), and $X+(1-A)^{1/2}Z\sim N(0,1)$ by continuous mapping.

Take any deterministic sequence of starting histories $x_{1:n_{k}}$ ($n_{k}\to\infty$) satisfying $[\operatorname{Var}_{Q_{n_{k}}}(g)-1]_{+}\to 0$; write $n=n_{k}$ for brevity. Put $N_{n}=n+n^{2}$ and $\xi_{n,i}=n^{1/2}(Q_{i+1}-Q_{i})g=n^{1/2}\gamma_{i+1}\{K_{i}g(X_{i+1})-Q_{i}g\}$ for $i\geq n$, and split $n^{1/2}(Q_{\infty}-Q_{n})g=S_{n}+R_{n}$ with $S_{n}=\sum_{i=n}^{N_{n}-1}\xi_{n,i}$ and $R_{n}=\sum_{i=N_{n}}^{\infty}\xi_{n,i}$. By martingale orthogonality and $\operatorname{Var}_{Q_{i}}(K_{i}g)\leq\operatorname{Var}_{Q_{i}}(g)\leq\|g\|_{\infty}^{2}$,

$$
\mathsf{E}_{n}^{*}(R_{n}^{2})\leq n\|g\|_{\infty}^{2}\sum_{i=N_{n}}^{\infty}\frac{1}{(a+i+1)^{2}}\leq\frac{n\|g\|_{\infty}^{2}}{a+N_{n}}\leq\frac{\|g\|_{\infty}^{2}}{n}\longrightarrow 0,
$$

uniformly across all starting histories. For the finite row $(\xi_{n,i})_{n\leq i<N_{n}}$, its predictable variance sum $A_{n}:=n\sum_{i=n}^{N_{n}-1}\gamma_{i+1}^{2}\operatorname{Var}_{Q_{i}}(K_{i}g)$ satisfies $0\leq A_{n}\leq\|g\|_{\infty}^{2}$ deterministically because $n\sum_{i=n}^{\infty}\gamma_{i+1}^{2}\leq n/(a+n)<1$. Using $\operatorname{Var}_{Q_{i}}(K_{i}g)\leq\operatorname{Var}_{Q_{i}}(g)$ and $|\operatorname{Var}_{Q_{i}}(g)-\operatorname{Var}_{Q_{n}}(g)|\leq|Q_{i}g^{2}-Q_{n}g^{2}|+2\|g\|_{\infty}|Q_{i}g-Q_{n}g|$, ([A.12](#A1.E12)) applied to $g^{2}$ and $g$ yields

$$
\mathsf{E}_{n}^{*}(A_{n}-1)_{+}\leq\bigl{[}\operatorname{Var}_{Q_{n}}(g)-1\bigr{]}_{+}+\mathsf{E}_{n}^{*}\sup_{i\geq n}\bigl{|}\operatorname{Var}_{Q_{i}}(g)-\operatorname{Var}_{Q_{n}}(g)\bigr{|}\leq\bigl{[}\operatorname{Var}_{Q_{n}}(g)-1\bigr{]}_{+}+\frac{6\|g\|_{\infty}^{2}}{(a+n)^{1/2}}\longrightarrow 0.
$$

Set $\rho_{n}=(1-A_{n})_{+}\in[0,1]$, which is $\mathcal{F}_{N_{n}}$-measurable, and on an extended probability space append $n$ independent fair signs $\varepsilon_{1},\ldots,\varepsilon_{n}\in\{-1,1\}$ independent of $\mathcal{F}_{N_{n}}$ via $\eta_{n,j}=(\rho_{n}/n)^{1/2}\varepsilon_{j}$ ($1\leq j\leq n$). The augmented finite martingale-difference row $(\xi_{n,n},\ldots,\xi_{n,N_{n}-1},\eta_{n,1},\ldots,\eta_{n,n})$ has maximal increment bounded deterministically by $\max(2\|g\|_{\infty},1)n^{-1/2}\to 0$ and predictable variance sum $A_{n}+\rho_{n}=\max(A_{n},1)$, which is bounded deterministically by $\max(\|g\|_{\infty}^{2},1)$ and tends to $1$ in $\mathsf{P}_{n}^{*}$-probability because $(A_{n}-1)_{+}\to 0$. By ([A.10](#A1.E10)) in [Section A.3](#A1.SS3), $S_{n}+\rho_{n}^{1/2}S^{\prime}_{n}\Rightarrow N(0,1)$, where $S^{\prime}_{n}=n^{-1/2}\sum_{j=1}^{n}\varepsilon_{j}\Rightarrow Z\sim N(0,1)$ is independent of $(S_{n},A_{n})$. Since $(S_{n},A_{n},S^{\prime}_{n})$ is tight ($\mathsf{E}_{n}^{*}(S_{n}^{2})=\mathsf{E}_{n}^{*}(A_{n})\leq\|g\|_{\infty}^{2}$ and $A_{n}\in[0,\|g\|_{\infty}^{2}]$), every subsequential weak limit $(X,A,Z)$ satisfies $A\in[0,1]$ almost surely (as $A_{n}\geq 0$ and $(A_{n}-1)_{+}\to 0$), $Z\sim N(0,1)$ independent of $(X,A)$, and $X+(1-A)^{1/2}Z\sim N(0,1)$, so $\mathcal{L}(X)\in\mathcal{G}$. Because $\mathsf{E}_{n}^{*}(R_{n}^{2})\to 0$ and ([A.18](#A1.E18)) keeps $\int x^{4}\,\mu_{n}(dx)\leq 3\|g\|_{\infty}^{4}$ on every history, every subsequential $\mathsf{W}_{2}$-limit of $(\mu_{n})$ lies in $\mathcal{G}$; compactness of $\{\nu:\int x^{4}\,d\nu\leq 3\|g\|_{\infty}^{4}\}$ in $(\mathcal{P}_{2}(\mathbb{R}),\mathsf{W}_{2})$ therefore forces $\operatorname{dist}_{\mathsf{W}_{2}}(\mu_{n},\mathcal{G}):=\inf_{\nu\in\mathcal{G}}\mathsf{W}_{2}(\mu_{n},\nu)\to 0$.

To transfer this to random histories under Equation (3.12) of the main paper, note that $\nu\mapsto\operatorname{dist}_{\mathsf{W}_{2}}(\nu,\mathcal{G})$ is $1$-Lipschitz on $(\mathcal{P}_{2}(\mathbb{R}),\mathsf{W}_{2})$ and hence Borel. If $\operatorname{dist}_{\mathsf{W}_{2}}(\mu_{n},\mathcal{G})$ did not converge to zero in $P^{\infty}$-probability, there would exist $\varepsilon,\delta>0$ and a subsequence $(m_{k})$ with $P^{\otimes m_{k}}\{\operatorname{dist}_{\mathsf{W}_{2}}(\mu_{m_{k}},\mathcal{G})>\varepsilon\}\geq\delta$; passing to a further subsequence $(n_{k})$ with $P^{\otimes n_{k}}\{[\operatorname{Var}_{Q_{n_{k}}}(g)-1]_{+}>1/k\}<\delta/2$ would make $\{\operatorname{dist}_{\mathsf{W}_{2}}(\mu_{n_{k}},\mathcal{G})>\varepsilon,\,[\operatorname{Var}_{Q_{n_{k}}}(g)-1]_{+}\leq 1/k\}$ nonempty for every $k$, and choosing one deterministic prefix $x_{1:n_{k}}$ in each would contradict the deterministic-prefix limit above. Hence $\operatorname{dist}_{\mathsf{W}_{2}}(\mu_{n},\mathcal{G})\to 0$ in $P^{\infty}$-probability.

Now put $\beta=\alpha_{0}\in(0,1)$, $u_{0}=1-\beta\in(0,1)$, and $z=q_{u_{0}}=z_{1-\beta/2}>0$ (writing $q_{u}=z_{(1+u)/2}$ as in Lemma 3.4 of the main paper). By nesting from the opening paragraph, Equation (3.11) of the main paper holds for every fixed $h\in\mathbb{R}$ and every $\alpha\in(0,\alpha_{0})$ (i.e., $u\in(u_{0},1)$). By Step 1’s tightness at $h=0$ (which uses only $u\uparrow 1$ inside $(u_{0},1)$), from any subsequence of $\mathbb{N}$ we extract a further subsequence $(n_{k})$ along which $(T_{n_{k}},Y_{n_{k}},\mu_{n_{k}})\Rightarrow(T,Y,\mu)$ under $P^{\otimes n_{k}}$, with joint law $R_{0}$ and $T\sim N(0,1)$. Because $\operatorname{dist}_{\mathsf{W}_{2}}(\mu_{n},\mathcal{G})\to 0$ in $P^{\infty}$-probability and $\mathcal{G}$ is $\mathsf{W}_{2}$-closed, $\mu\in\mathcal{G}$ $R_{0}$-almost surely. Step 2’s contiguity, Fubini, and Portmanteau arguments yield the tilted laws $dR_{h}=e^{hT-h^{2}/2}\,dR_{0}$ and ([A.30](#A1.E30)) for every $h\in\mathbb{R}$ and every $u\in U_{0}\cap(u_{0},1)$, a Lebesgue-full subset of $(u_{0},1)$.

For any $\nu\in\mathcal{G}$ realized by $(X,A,Z)$ with $X+(1-A)^{1/2}Z\sim N(0,1)$, pairing $(1\pm u)/2$ via $\{(x-y)/2\}^{2}\leq(x^{2}+y^{2})/2$, changing variables to $A_{\beta}=(0,\beta/2)\cup(1-\beta/2,1)$ (Lebesgue measure $\beta$), and applying $x^{2}\leq z^{2}+(x^{2}-z^{2})_{+}$ together with conditional Jensen for the convex function $\phi_{z}(x)=(x^{2}-z^{2})_{+}$ give

$$
\int_{u_{0}}^{1}r_{\nu}(u)^{2}\,du\leq\int_{A_{\beta}}q_{\nu}(p)^{2}\,dp\leq\beta z^{2}+E\bigl{\{}(X^{2}-z^{2})_{+}\bigr{\}}\leq\beta z^{2}+E\bigl{\{}(Z^{2}-z^{2})_{+}\bigr{\}}=\int_{u_{0}}^{1}q_{u}^{2}\,du,
$$

using $\Pr(|Z|>z)=\beta$ so $E(Z^{2}\,1_{\{|Z|>z\}})=\beta z^{2}+E\{(Z^{2}-z^{2})_{+}\}$. For any $x\in\mathbb{R}$ and $a\in[0,1)$, let $W=x+(1-a)^{1/2}Z\sim N(x,1-a)$: if $|x|\leq z$, then $\phi_{z}(x)=0<E\{\phi_{z}(W)\}$ since $\Pr(|W|>z)>0$; if $|x|>z$, then $\phi_{z}(w)\geq w^{2}-z^{2}=\phi_{z}(x)+2x(w-x)+(w-x)^{2}$ for all $w\in\mathbb{R}$ gives $E\{\phi_{z}(W)\}-\phi_{z}(x)\geq E\{(W-x)^{2}\}=1-a>0$. Thus $E[\phi_{z}\{X+(1-A)^{1/2}Z\}\mid X,A]-\phi_{z}(X)>0$ everywhere on $\{A<1\}$, so equality in the chain above forces $\Pr(A<1)=0$, hence $A=1$ almost surely and $\nu=\mathcal{L}(X)=N(0,1)$.

Define filled intervals on $u\in(0,1)$ by $(C_{u},r_{u})=(T,q_{u})$ for $0<u\leq u_{0}$ and $(C_{u},r_{u})=(Y+m_{\mu}(u),r_{\mu}(u))$ for $u_{0}<u<1$; these are finite, jointly measurable functions of $(T,Y,\mu)$ independent of $h$, and Lemma 3.4 of the main paper requires no nesting. For every $h\in\mathbb{R}$, $R_{h}(|C_{u}-h|\leq r_{u})=u$ for $u\in(0,u_{0}]$ since $T\sim N(h,1)$ under $R_{h}$, and $R_{h}(|C_{u}-h|\leq r_{u})\geq u$ for $u\in U_{0}\cap(u_{0},1)$ by ([A.30](#A1.E30)). Because $\mu\in\mathcal{G}$ $R_{0}$-almost surely (hence $R_{h}$-almost surely by mutual equivalence), the tail bound gives

$$
\int_{0}^{1}r_{u}^{2}\,du=\int_{0}^{u_{0}}q_{u}^{2}\,du+\int_{u_{0}}^{1}r_{\mu}(u)^{2}\,du\leq\int_{0}^{u_{0}}q_{u}^{2}\,du+\int_{u_{0}}^{1}q_{u}^{2}\,du=1
$$

$R_{h}$-almost surely, so $E_{R_{h}}\int_{0}^{1}r_{u}^{2}\,du\leq 1$ for every $h\in\mathbb{R}$. Applying Lemma 3.4 of the main paper with $U=(Y,\mu)$ yields $C_{u}=T$ and $r_{u}=q_{u}$ for Lebesgue-almost every $u\in(0,1)$, $R_{0}$-almost surely. On $(u_{0},1)$, $r_{\mu}(u)=q_{u}$ almost everywhere forces $\int_{u_{0}}^{1}r_{\mu}(u)^{2}\,du=\int_{u_{0}}^{1}q_{u}^{2}\,du$ and hence equality in the tail-width chain above, so $\mu=N(0,1)$ $R_{0}$-almost surely by the strictness criterion. Consequently $m_{\mu}(u)=0$ on $(0,1)$, and $Y+m_{\mu}(u)=C_{u}=T$ for almost every $u\in(u_{0},1)$ gives $Y=T$ $R_{0}$-almost surely. Thus $\mathsf{W}_{2}(Y-T+\mu,N(0,1))=0$ at every subsequential limit, establishing (ii) and completing part (b). ∎

<a id="A1.SS9"></a>

### A.9 Necessity counterexamples: four-point inefficiency, stopped Brownian urn, and clipped-normal rule

**Proof of Proposition 3.6 of the main paper.**

Write $d=(t+1)/2$, $v=(t-1)^{2}/4$, and $m(x)=Kf(x)=d\,\operatorname{sgn}(x)$. Because $Q_{0}$ is uniform on $E=\{-t,-1,1,t\}$ and $K$ preserves $\operatorname{sgn}(x)$ while replacing $|x|$ by a uniform draw from $\{1,t\}$, induction in Equation (2.1) of the main paper keeps the conditional distribution of $|X|$ given each sign uniform on $\{1,t\}$ under $Q_{i}$, so $Q_{i}K=Q_{i}$ on every finite history. Both $Q_{0}$ and $P$ assign positive mass to all four states.

Under $P$, direct evaluation gives $Pf=Pm=0$, $\sigma^{2}=Pf^{2}=t$, $P(fm)=d\{P(|X|=t)\cdot t+P(|X|=1)\cdot 1\}=d\cdot 2t/(t+1)=t$, $Pm^{2}=d^{2}=t+v$, and $P(m-f)^{2}=v$. Along the local tilts Equation (3.9) of the main paper, $P_{n,h}m=Pm+hn^{-1/2}P(fm)/\sigma=h(t/n)^{1/2}=P_{n,h}f$ exactly. Let $N_{+}=\sum_{j=1}^{n}1_{\{X_{j}>0\}}$ be the observed count of positive draws. Then $Q_{n}(\{1,t\})=p_{n}:=(a/2+N_{+})/(a+n)$, so $Q_{n}f=d(2p_{n}-1)=n\mathbb{P}_{n}m/(a+n)$. Since $m$ is bounded with $P_{n,h}m=P_{n,h}f$ and $\operatorname{Var}_{P_{n,h}}(m)\to d^{2}$, the triangular-array Lindeberg central limit theorem yields

$$
n^{1/2}(Q_{n}f-P_{n,h}f)\Rightarrow N(0,d^{2})\qquad\text{under }P_{n,h}^{\otimes n}.
$$

Under continuation $\mathsf{P}_{n}^{*}$, the sign sequence follows an unsmoothed two-color Pólya urn with initial weights $(a/2+N_{+},a/2+n-N_{+})$, so its limiting positive mass $U$ has conditional law $\operatorname{Beta}(a/2+N_{+},a/2+n-N_{+})$ and $Q_{\infty}f=d(2U-1)$. Representing $U=G_{1}/(G_{1}+G_{2})$ by independent gamma variables and applying the central limit theorem and delta method show that, because $p_{n}\to 1/2$ in $P_{n,h}^{\otimes n}$-probability, $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-Q_{n}f)\}\Rightarrow N(0,d^{2})$ in $P_{n,h}^{\otimes n}$-probability; combining weak convergence with exact conditional second-moment convergence $n\operatorname{Var}_{n}^{*}(Q_{\infty}f)=4d^{2}p_{n}(1-p_{n})n/(a+n+1)\to d^{2}$ upgrades the limit to $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-Q_{n}f)\},N(0,d^{2})]\to
0$ in $P_{n,h}^{\otimes n}$-probability. Continuity of the limiting quantiles and Slutsky’s theorem therefore give $P_{n,h}^{\otimes n}\{P_{n,h}f\in I_{n,\alpha}(f)\}\to 1-\alpha$ for every fixed $h\in\mathbb{R}$ and $\alpha\in(0,1)$.

Under $P^{\infty}$, $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)=n^{1/2}\mathbb{P}_{n}(m-f)+O(n^{-1/2})\Rightarrow N(0,v)$ since $P(m-f)=0$ and $P(m-f)^{2}=v$. Because $Q_{n}$ gives uniform magnitude conditional on sign, $Q_{n}(f^{2})=(1+t^{2})/2=d^{2}+v=t+2v$, so $\operatorname{Var}_{Q_{n}}(f)=t+2v-(Q_{n}f)^{2}\to t+2v$ in $P^{\infty}$-probability. Meanwhile, $\operatorname{Var}_{n}^{*}(Q_{\infty}f)=4d^{2}p_{n}(1-p_{n})/(a+n+1)$, so Equation (3.4) of the main paper gives

$$
\Omega_{n}(f)=\frac{n}{a+n+1}\bigl{\{}t+2v-(Q_{n}f)^{2}-4d^{2}p_{n}(1-p_{n})\bigr{\}}=\frac{nv}{a+n+1}\longrightarrow v>0.
$$

Finally, $\mathsf{W}_{2}$-continuity of the reported squared half-width gives $W_{n}\to d^{2}/\sigma^{2}=d^{2}/t=1+v/t=(t+1)^{2}/(4t)>1$ in $P^{\infty}$-probability, which diverges as $t\to\infty$. ∎

##### General fixed-partition criterion, zero-loss projection, and finite-sample calculation

More generally, let $f:E\to\mathbb{R}$ be a bounded scalar feature with $\sigma^{2}=\operatorname{Var}_{P}(f)>0$, let $(A_{1},\ldots,A_{J})$ be a finite Borel partition with $Q_{0}(A_{j})>0$ for every $j$ (allowing cells with $P(A_{j})=0$), set $K(x,\cdot)=Q_{0}(\cdot\mid A_{j})$ on $A_{j}$ (keeping the common conditional base on every history), and write $m=Kf$ with $V=\operatorname{Var}_{P}(m)>0$. Then $Q_{n}f=(aQ_{0}f+n\mathbb{P}_{n}m)/(a+n)$ and the limiting cell weights are Dirichlet with parameters $aQ_{0}(A_{j})+N_{n,j}$. Writing $c_{j}=Q_{0}(f\mid A_{j})$ and representing those weights as $W_{j}=G_{j}/S_{n}$ with independent $G_{j}\sim\operatorname{Gamma}\{aQ_{0}(A_{j})+N_{n,j},1\}$ and $S_{n}=\sum_{j=1}^{J}G_{j}$, the identity $\sum_{j=1}^{J}(c_{j}-Q_{n}f)\{aQ_{0}(A_{j})+N_{n,j}\}=0$ gives

$$
n^{1/2}(Q_{\infty}f-Q_{n}f)=\frac{a+n}{S_{n}}\cdot\frac{n^{1/2}}{a+n}\sum_{j=1}^{J}(c_{j}-Q_{n}f)\bigl{\{}G_{j}-aQ_{0}(A_{j})-N_{n,j}\bigr{\}}.
$$

Under $P_{n,h}^{\otimes n}$ for any fixed $h\in\mathbb{R}$, any cell with $P(A_{j})=0$ has $N_{n,j}=0$ almost surely and a fixed $O(1)$-variance coordinate $G_{j}\sim\operatorname{Gamma}\{aQ_{0}(A_{j}),1\}$, so its scaled fluctuation $n^{-1/2}\{G_{j}-aQ_{0}(A_{j})\}$ vanishes in $L^{2}(\mathsf{P}_{n}^{*})$ and drops out of the limit; on cells with $P(A_{j})>0$, $N_{n,j}/n\to P(A_{j})>0$ in $P_{n,h}^{\otimes n}$-probability, so the independent-gamma central limit theorem with $S_{n}/(a+n)\to 1$ and $Q_{n}f\to Pm$, together with exact conditional second-moment convergence $n\operatorname{Var}_{n}^{*}(Q_{\infty}f)=\{n/(a+n+1)\}\operatorname{Var}_{Q_{n}}(m)\to V$ in $P_{n,h}^{\otimes n}$-probability, gives $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-Q_{n}f)\}\to N(0,V)$ in $\mathsf{W}_{2}$ in $P_{n,h}^{\otimes n}$-probability for every $h\in\mathbb{R}$. Under $P_{n,h}^{\otimes n}$ for any fixed $h\in\mathbb{R}$, if $Pm\neq Pf$ then $Q_{n}f\to Pm\neq Pf=\lim_{n}P_{n,h}f$ while the interval half-width is $O_{p}(n^{-1/2})$, so coverage tends to zero at that very $h$; if $Pm=Pf$, then $n^{1/2}(Q_{n}f-P_{n,h}f)\Rightarrow N[h\{\operatorname{Cov}_{P}(m,f)-\sigma^{2}\}/\sigma,\,V]$. Because shifting a centered normal variable strictly reduces the mass of any symmetric interval, attaining $\liminf_{n\to\infty}P_{n,h}^{\otimes n}\{P_{n,h}f\in I_{n,\alpha}(f)\}\geq 1-\alpha$ at even a single prespecified nonzero tilt $h\neq 0$ and a single interior level $\alpha\in(0,1)$ (and equivalently for every $h\in\mathbb{R}$ and every $\alpha\in(0,1)$) holds if and only if $Pm=Pf$ and $\operatorname{Cov}_{P}(m,f)=\sigma^{2}$. Testing $h=0$ alone cannot detect $\operatorname{Cov}_{P}(m,f)\neq\sigma^{2}$: for uniform $P=Q_{0}$ on $\{-3,-1,1,3\}$, $f(x)=x$, and within-sign uniform magnitude refresh, $m(x)=2\operatorname{sgn}(x)$ has $Pm=Pf=0$ and $V=4>0$, giving limiting coverage $1-\alpha$ at $h=0$ even though $\operatorname{Cov}_{P}(m,f)=4\neq 5=\sigma^{2}$.

When the calibration identities $Pm=Pf$ and $\operatorname{Cov}_{P}(m,f)=\sigma^{2}$ hold, $V=\sigma^{2}+P(m-f)^{2}$, $\Omega_{n}(f)\to D:=\sum_{j=1}^{J}P(A_{j})\operatorname{Var}_{Q_{0}(\cdot\mid A_{j})}(f)$, and $\operatorname{Var}_{Q_{n}}(f)-\sigma^{2}\to P(m-f)^{2}+D$, separating the efficiency penalty from covariance loss. In particular, $m=f$ $P$-almost surely can coexist with $D>0$: choose cells $(A_{1},\ldots,A_{J})$ with $Q_{0}(A_{j})>0$ such that the cell means $c_{j}=Q_{0}(f\mid A_{j})$ are not all equal, $\operatorname{Var}_{Q_{0}(\cdot\mid A_{j})}(f)>0$ on at least one cell $A_{j}$, and each cell $A_{j}$ contains a point $x\in A_{j}$ with $f(x)=c_{j}$; then let $P$ concentrate within each $A_{j}$ on $\{x\in A_{j}:f(x)=c_{j}\}$ with $P(A_{j})>0$ for all $j$ so that $\sigma^{2}=\operatorname{Var}_{P}(f)>0$ and $D=\sum_{j=1}^{J}P(A_{j})\operatorname{Var}_{Q_{0}(\cdot\mid A_{j})}(f)>0$. Then $P(m-f)^{2}=0$ and $V=\sigma^{2}$, so $W_{n}\to 1$ and part (a) of Theorem 3.5 of the main paper holds, yet $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}+D>\sigma^{2}$ and $\Omega_{n}(f)\to D>0$, showing directly why efficient reported width alone leaves covariance loss unidentified whereas the predictive-variance ceiling Equation (3.12) of the main paper forces both $P(m-f)^{2}$ and $D$ to vanish.

For global uniformity beyond local contiguity, put $g=(f-Pf)/\sigma$ and define the score-tilted family directly by $dP_{c}=(1+cg)\,dP$ for all slopes $c\in\mathbb{R}$ with $1+cg\geq 0$ $P$-almost surely (whereas the local sufficient cutoff $n>h^{2}\|g\|_{\infty}^{2}$ at $h=n^{1/2}c$ restricts to $|c|\|g\|_{\infty}<1$ and can exclude valid boundary or asymmetric slopes). Because $g$ is bounded with $Pg=0$ and $Pg^{2}=1$, the full valid slope domain is a compact interval containing $0$ in its interior, and the identities $Pm=Pf$ and $\operatorname{Cov}_{P}(m,f)=\sigma^{2}$ give $P_{c}m=P_{c}f$ identically on that domain. More generally, for this fixed finite partition, base $Q_{0}$, and bounded feature $f$, let $\mathcal{R}$ be any nonempty family of sampling laws $R$ on $E$ satisfying $Rm=Rf$ (in particular, $\{P_{c}:c\in\mathcal{C}\}$ for any nonempty set $\mathcal{C}$ of valid slopes under the two identities). Then uniform exact calibration

$$
\sup_{R\in\mathcal{R}}\sup_{\alpha\in(0,1)}\bigl{|}R^{\otimes n}\bigl{\{}Rf\in
I_{n,\alpha}(f)\bigr{\}}-(1-\alpha)\bigr{|}\longrightarrow 0
$$

holds if and only if $\inf_{R\in\mathcal{R}}\operatorname{Var}_{R}(m)>0$. For sufficiency, suppose $\inf_{R\in\mathcal{R}}\operatorname{Var}_{R}(m)\geq v_{0}>0$. Given any sequence $(R_{n})$ in $\mathcal{R}$, pass to a subsequence along which the probabilities of the grouped level sets of $m$ converge (possibly with zero limits) and $\operatorname{Var}_{R_{n}}(m)\to v\geq v_{0}>0$. Because $K$ fixes $m$ and $m^{2}$ on every cell and $Q_{i}f=Q_{i}m$, we have $Q_{n}f=(aQ_{0}f+n\mathbb{P}_{n}m)/(a+n)$, so bounded empirical concentration gives $\operatorname{Var}_{Q_{n}}(m)=\operatorname{Var}_{\mathbb{P}_{n}}(m)+O(n^{-1})\to
v$ in $R_{n}^{\otimes n}$-probability, while the bounded triangular-array central limit theorem yields $n^{1/2}(Q_{n}f-R_{n}f)\Rightarrow N(0,v)$ under $R_{n}^{\otimes n}$. Under continuation from $Q_{n}$, the pushforward $m_{*}Q_{i}$ evolves as an unsmoothed Pólya urn on the distinct values of $m$ with zero covariance loss for $m$, so the deterministic-history Gaussian limit of [Section A.4](#A1.SS4) (Lemma 3.2 of the main paper) gives $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}f-Q_{n}f)\},N(0,v)]\to 0$ in $R_{n}^{\otimes n}$-probability without requiring positive limiting cell masses. Continuity of the $N(0,v)$ quantiles gives $R_{n}^{\otimes n}\{R_{n}f\in I_{n,\alpha}(f)\}\to 1-\alpha$ for each fixed $\alpha\in(0,1)$. For any $\varepsilon>0$, a finite grid $0=\alpha_{0}<\alpha_{1}<\cdots<\alpha_{M}=1$ of mesh at most $\varepsilon$ together with nesting of the closed equal-tailed intervals and the trivial bounds $0$ and $1$ at the ends gives $\limsup_{n\to\infty}\sup_{\alpha\in(0,1)}|R_{n}^{\otimes n}\{R_{n}f\in I_{n,\alpha}(f)\}-(1-\alpha)|\leq\varepsilon$ (without asserting uniform convergence of extreme quantiles); letting $\varepsilon\downarrow 0$ and applying the subsequence principle yield uniformity over $\mathcal{R}\times(0,1)$. Conversely, suppose $\inf_{R\in\mathcal{R}}\operatorname{Var}_{R}(m)=0$. If $m$ takes only one value, $I_{n,\alpha}(f)$ is a singleton with coverage $1$ of $Rf$; otherwise the distinct cell means have minimum gap $\delta>0$, and for independent $X,X^{\prime}\sim R$,

$$
1-\max_{b}R(m=b)\leq R^{\otimes 2}\{m(X)\neq m(X^{\prime})\}\leq\frac{2\operatorname{Var}_{R}(m)}{\delta^{2}}.
$$

Choosing $R_{n}\in\mathcal{R}$ with $\operatorname{Var}_{R_{n}}(m)=o(n^{-1})$ and letting $b_{n}$ attain $\max_{b}R_{n}(m=b)$, a union bound gives an event of $R_{n}^{\otimes n}$-probability $1-o(1)$ on which $m(X_{1})=\cdots=m(X_{n})=b_{n}$. Grouping the Dirichlet parameters by equal cell means yields the deterministic grouped Dirichlet parameter measure $a\,m_{*}Q_{0}+n\delta_{b_{n}}$ on that event (even when several cells share $b_{n}$), making the entire continuation interval $I_{n,\alpha}(f)$ deterministic there; hence for any fixed $\alpha\in(0,1)$ coverage of $R_{n}f$ is within $o(1)$ of either $0$ or $1$, keeping $|R_{n}^{\otimes n}\{R_{n}f\in I_{n,\alpha}(f)\}-(1-\alpha)|\geq\min(\alpha,1-\alpha)-o(1)$ and ruling out uniform exact coverage (without necessarily ruling out conservative coverage). In Proposition 3.6 of the main paper, $g=f/t^{1/2}$ gives the full valid slope domain $|c|\leq t^{-1/2}$, on which $\operatorname{Var}_{P_{c}}(m)=d^{2}-tc^{2}\geq d^{2}-1>0$, so that four-point example calibrates uniformly over the entire valid score interval and all $\alpha\in(0,1)$; likewise, in the zero-loss projection example below, all valid slopes $|c|\leq(2\varepsilon)^{1/2}$ satisfy $\operatorname{Var}_{P_{c}}(m)=1-2\varepsilon c^{2}\geq 1-4\varepsilon^{2}>0$. These uniformity conclusions are specific to the fixed-partition class and carry no implication for arbitrary adaptive rules or statistical efficiency.

The same fixed-partition framework also yields calibrated inefficient intervals with zero covariance loss ($D=0$). Take $E=\{-1,0,1\}\times\{-1,1\}$, $S=\{-1,1\}\times\{-1,1\}$, $f(x^{(1)},x^{(2)})=x^{(1)}$, and $Q_{0}$ uniform on $S$, and define the deterministic projection $\pi:E\to S$ by $\pi(0,s)=(s,s)$ and $\pi(x)=x$ for $x\in S$, with kernel $K(x,\cdot)=\delta_{\pi(x)}$. Partitioning $E$ into the four inverse images $A_{z}=\pi^{-1}(\{z\})$ ($z\in S$) gives $Q_{0}(A_{z})=1/4>0$ and $Q_{0}(\cdot\mid A_{z})=\delta_{z}$ on each cell, so $K(x,\cdot)=Q_{0}(\cdot\mid A_{z})$ for $x\in A_{z}$ (every cell has zero within-cell base variance, hence $D=0$). Under $P$, let a generic draw $X=(X^{(1)},X^{(2)})$ have $X^{(1)}\in\{-1,0,1\}$ with masses $(\varepsilon,1-2\varepsilon,\varepsilon)$ ($\varepsilon\in(0,1/2)$) independent of fair $X^{(2)}\in\{-1,1\}$. Then $P(A_{z})>0$ for every $z\in S$, $Pf=0$, $\sigma^{2}=2\varepsilon$, and $m(X)=Kf(X)=X^{(1)}+1_{\{X^{(1)}=0\}}X^{(2)}\in\{-1,1\}$ satisfies $Pm=0$, $P(fm)=2\varepsilon=\sigma^{2}$, and $V=\operatorname{Var}_{P}(m)=1$. Because $K$ fixes every point of $S=\operatorname{supp}(Q_{0})$ and maps $E$ into $S$, induction in Equation (2.1) of the main paper keeps $\operatorname{supp}(Q_{i})\subseteq S$ and $Q_{i}K=Q_{i}$ on every history, and continuation from $Q_{n}$ is an unsmoothed Pólya urn on $S$, so $\Omega_{n}(f)=0$ identically. Applying the fixed-partition criterion above (equivalently, noting that $Q_{n}$ is the Pólya–Dirichlet predictive of the projected i.i.d. sample $\pi(X_{1}),\ldots,\pi(X_{n})$ and each local tilt Equation (3.9) of the main paper reweights only by $x^{(1)}$, so $P_{n,h}m=P_{n,h}f$) yields exact limiting coverage at every level and fixed $h$, even though $\Omega_{n}(f)=0$, $\operatorname{Var}_{Q_{n}}(f)\to 1>2\varepsilon$, $W_{n}\to(2\varepsilon)^{-1}>1$, and $n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\Rightarrow N(0,1-2\varepsilon)$.

For the finite-sample check in panel C of Figure 1 of the main paper at $t=3$, $h=0$, and $a=2$, we have $K=N_{+}\sim\operatorname{Bin}(n,1/2)$, $U\mid(K=k)\sim\operatorname{Beta}(k+1,n-k+1)$, and $Q_{\infty}f=4U-2$, whose equal-tailed interval contains $Pf=0$ if and only if $\alpha/2\leq\Pr(U\leq 1/2\mid K=k)\leq 1-\alpha/2$ (identical to the full unsmoothed two-color Pólya urn at $p=q_{0}=1/2$). Weighting this indicator by $\Pr(K=k)$ yields the exact integer-sum coverages $94.31\%$ at $n=100$ and $94.63\%$ at $n=1{,}000$ ($\alpha=0.05$).

More generally, suppose $K\sim\operatorname{Bin}(n,p)$ ($n\geq 1$, $0<p<1$) with point masses $p_{k}=\Pr(K=k)$ and distribution function $F(k)=\Pr(K\leq k)$ extended to $k\in\mathbb{Z}$ ($p_{k}=0$ outside $\{0,\ldots,n\}$, $F(k)=0$ for $k<0$, $F(k)=1$ for $k\geq n$), let $U\mid(K=k)\sim\operatorname{Beta}(k+1,n-k+1)$, and suppose the target and reported posterior variable share the same strictly increasing affine transform of $p$ and $U$. Put $M=\max_{0\leq k\leq n}p_{k}$ and $u=\alpha/2\in(0,1/2)$. Writing $G(k)=\Pr\{\operatorname{Bin}(n+1,p)\leq k\}$ on $k\in\mathbb{Z}$, the order-statistic identity for $\operatorname{Beta}(k+1,n-k+1)$ gives $\Pr(U\leq p\mid K=k)=1-G(k)$, while conditioning on the $(n+1)$-th Bernoulli($p$) draw yields

$$
G(k)=(1-p)F(k)+pF(k-1)=F(k)-pp_{k}=F(k-1)+(1-p)p_{k}\qquad(k\in\mathbb{Z}).
$$

Because $U\mid(K=k)$ has a strictly positive continuous density on $(0,1)$, the closed equal-tailed $(1-\alpha)$-interval covers the target if and only if $u\leq 1-G(k)\leq 1-u$, equivalently $u\leq G(k)\leq 1-u$. Set $L=\min\{k\in\mathbb{Z}:G(k)\geq u\}\in\{0,\ldots,n+1\}$ and $U_{0}=\max\{k\in\mathbb{Z}:G(k)\leq 1-u\}\in\{-1,\ldots,n\}$. Since $G(L-1)<u<1-u$, we have $U_{0}\geq L-1$, so the exact finite-sample coverage is $C:=\Pr\{u\leq G(K)\leq 1-u\}=F(U_{0})-F(L-1)$, including the empty-acceptance case $U_{0}=L-1$. By definition of $L$ and $U_{0}$, $G(L-1)<u\leq G(L)$ and $G(U_{0})\leq 1-u<G(U_{0}+1)$, which via the two identities for $G$ give

$$
-(1-p)p_{L}\leq F(L-1)-u<pp_{L-1},\qquad-pp_{U_{0}}\leq 1-F(U_{0})-u<(1-p)p_{U_{0}+1}.
$$

Because $C-(1-\alpha)=-\{F(L-1)-u\}-\{1-F(U_{0})-u\}$, summing these inequalities yields the exact largest-mass coverage error bound

$$
-M<C-(1-\alpha)\leq M.
$$

For the fair-sign law $p=1/2$, this bound is sharp at every $n\geq 1$ when closed boundary ties are included. For even $n=2j$ ($j\geq 1$), the unique mode $j$ satisfies $G(j)=1/2$, so for $u\in(G(j-1),1/2)$ only $k=j$ is accepted ($C=M$) and $C-(1-\alpha)\uparrow M$ as $u\uparrow 1/2$, while strict inequality $C-(1-\alpha)<M$ holds at every interior $u\in(0,1/2)$ because equality would force $L=U_{0}=j$ and $u=G(j)=1-u$. For odd $n=2j+1$ ($j\geq 0$), the two modal counts satisfy $p_{j}=p_{j+1}=M$, $G(j)=(1-M)/2$, and $G(j+1)=(1+M)/2$; at the closed tie $u=(1-M)/2$ ($1-\alpha=M$), both modal counts $\{j,j+1\}$ are accepted, attaining $C-(1-\alpha)=2M-M=+M$, whereas $u\downarrow(1-M)/2$ yields empty acceptance ($U_{0}=j=L-1$, $C=0$) with $C-(1-\alpha)\downarrow-M$. Thus the error bound $M$ is sharp as a supremum over levels for even $n$ and as an attained maximum for odd $n$.

**Proof of Proposition 3.7 of the main paper.**

Because the repeat time $\tau_{\mathrm{rep}}(x_{1},x_{2},\ldots)=\inf\{j\geq 2:x_{j}\in\{x_{1},\ldots,x_{j-1}\}\}$ and the subsequent crossing index $\tau_{\mathrm{exit}}=\inf\{i\geq\tau_{\mathrm{rep}}:(\tau_{\mathrm{rep}}-1)^{1/2}|(Q_{i}-Q_{\tau_{\mathrm{rep}}-1})g|\geq z_{0}\}$ are stopping times with respect to $(\mathcal{F}_{i})_{i\geq 0}$, choosing $K_{i}=I$ for $i<\tau_{\mathrm{exit}}$ and $K_{i}(x,\cdot)=Q_{i}$ for $i\geq\tau_{\mathrm{exit}}$ defines a Borel measurable strategy satisfying $Q_{i}K_{i}=Q_{i}$ on every finite history.

Under $P=\operatorname{Unif}[0,1]$ and every tilted law $P_{n,h}$ ($n>h^{2}$), each observation is diffuse, so $X_{1},\ldots,X_{n}$ are almost surely pairwise distinct. Along every distinct sample prefix $X_{1:n}$, $\tau_{\mathrm{rep}}>n$, so $Q_{n}=(aQ_{0}+n\mathbb{P}_{n})/(a+n)$, $n^{1/2}|Q_{n}g-\mathbb{P}_{n}g|\leq 2an^{1/2}/(a+n)\to 0$, and $\operatorname{Var}_{Q_{n}}(g)=1-(Q_{n}g)^{2}\to 1$ both $P^{\infty}$-almost surely and in $P_{n,h}^{\otimes n}$-probability, while $n^{1/2}(Q_{n}g-P_{n,h}g)\Rightarrow N(0,1)$ under $P_{n,h}^{\otimes n}$.

Fix a sequence of prefixes $x_{1:n}$, each with distinct observations, such that $Q_{n}g\to 0$. Under $\mathsf{P}_{n,x_{1:n}}^{*}$, the event $A_{n}=\{X_{n+1}\in\{x_{1},\ldots,x_{n}\}\}$ has probability $n/(a+n)\to 1$. On $A_{n}$, $\tau_{\mathrm{rep}}=n+1$, so $k=\tau_{\mathrm{rep}}-1=n$, the reference mean is $Q_{n}g$, and the continuation coincides with the unmodified Pólya urn $(Q^{\mathrm{id}}_{i})_{i\geq n}$ started from $(a+n)Q_{n}$ and frozen at $\sigma_{n}=\inf\{i\geq n+1:n^{1/2}|(Q^{\mathrm{id}}_{i}-Q_{n})g|\geq z_{0}\}$. Because $\mathsf{P}_{n,x_{1:n}}^{*}(A_{n}^{c})=a/(a+n)\to 0$, $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}$ differs in total variation by at most $a/(a+n)$ from the law of $U_{n}:=n^{1/2}(Q^{\mathrm{id}}_{\sigma_{n}\wedge\infty}-Q_{n})g$ (where $Q^{\mathrm{id}}_{\sigma_{n}\wedge\infty}=\lim_{i\to\infty}Q^{\mathrm{id}}_{\sigma_{n}\wedge i}$).

Embed the unmodified urn martingale $M_{n}(t)$ on $t\in[0,1]$ by setting $t_{i}=1-(a+n)/(a+i)$ for $i\geq n$, $M_{n}(t_{i})=n^{1/2}(Q^{\mathrm{id}}_{i}-Q_{n})g$ ($M_{n}(1)=\lim_{i\to\infty}M_{n}(t_{i})$), and taking right-continuous piecewise-constant paths on $[0,1]$. Its jumps have magnitude at most $2n^{1/2}/(a+n+1)\to 0$, ([A.12](#A1.E12)) gives $\sup_{i\geq n}|Q^{\mathrm{id}}_{i}g-Q_{n}g|=O_{\mathsf{P}_{n}^{*}}(n^{-1/2})$, and for each $t\in[0,1]$ and $i(n,t)=\max\{i\geq n:t_{i}\leq t\}$ (or $i=\infty$ at $t=1$), the predictable quadratic variation satisfies

$$
n\sum_{r=n}^{i(n,t)-1}\frac{1-(Q^{\mathrm{id}}_{r}g)^{2}}{(a+r+1)^{2}}=t+o_{\mathsf{P}_{n}^{*}}(1).
$$

The convergence of the predictable quadratic variation is uniform by monotonicity, and its terminal value is at most $n/(a+n)<1$. By Kallenberg ([2021](#bib.bib44), Theorem 22.17(ii)), the martingale on its predictable variance clock is uniformly approximated up to that terminal value, in probability, by a Brownian motion. The jump bound above verifies the small-jump condition. Returning to the times $t_{i}$ by continuity of Brownian paths gives $M_{n}\Rightarrow B$ in the Skorokhod space $D[0,1]$, where $(B_{t})_{t\in[0,1]}$ is standard Brownian motion. On $\{\tau<1\}$ the strong Markov property and reflection (Kallenberg, [2021](#bib.bib44), Theorem 14.11 and Lemma 14.14) imply that $B$ crosses the boundary it hits immediately after $\tau$, almost surely. Also $\Pr(\max_{0\leq t\leq 1}|B_{t}|=z_{0})=0$, so the stopped-value functional $\omega\mapsto\omega(\inf\{t\in[0,1]:|\omega(t)|\geq z_{0}\}\wedge 1)$ (checking $t>0$ for $M_{n}$, where $|M_{n}(t_{n+1})|\leq 2n^{1/2}/(a+n+1)<z_{0}$ for large $n$) is continuous at $B$-almost every path. Hence $U_{n}\Rightarrow U:=B_{\tau\wedge 1}$, and the uniform fourth-moment bound ([A.18](#A1.E18)) upgrades $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}\to\mathcal{L}(U)$ to $\mathsf{W}_{2}$ along every distinct prefix sequence with $Q_{n}g\to 0$, hence in $P^{\infty}$-probability and in $P_{n,h}^{\otimes n}$-probability.

By symmetry and the reflection principle, $U$ is supported on $[-z_{0},z_{0}]$, with equal point masses $\frac{1}{2}\Pr(\tau\leq 1)$ at $-z_{0}$ and $+z_{0}$ and positive continuous interior density $f_{U}(x)=\sum_{m=-\infty}^{\infty}(-1)^{m}\phi(x-2mz_{0})$ on $(-z_{0},z_{0})$, where $\phi=\Phi_{\mathrm{N}}^{\prime}$. Indeed, extend a test function on this interval by successive odd reflections at the endpoints. On $\{\tau\leq 1\}$ its conditional expectation at $B_{1}$ given the first hit and its time is zero by symmetry. Integrating the extension against $\phi$ and folding back each reflected interval gives the series; integrating over $(-z_{0},z_{0})$ gives $\Pr(\tau>1)=1-2\alpha_{0}+4\sum_{m=1}^{\infty}(-1)^{m-1}\{1-\Phi_{\mathrm{N}}((2m+1)z_{0})\}$, whose double-hitting correction at $1-\alpha_{0}=0.95$ ($z_{0}\approx 1.9600$) is strictly positive and below $10^{-8}$ (so $\Pr(\tau>1)>1-2\alpha_{0}=0.9000$). Positivity follows by conditioning on an interior endpoint, since the Brownian bridge has positive probability of staying in a tube about the straight segment to that endpoint. Because $\{|B_{1}|>z_{0}\}\subset\{\tau\leq 1\}$ and $\Pr(\tau\leq 1,\,|B_{1}|<z_{0})>0$ (paths hitting $\pm z_{0}$ before $t=1$ have positive conditional probability of ending in $(-z_{0},z_{0})$), we have $\frac{1}{2}\Pr(\tau\leq 1)>\frac{1}{2}\Pr(|B_{1}|>z_{0})=\alpha_{0}/2$, equivalently $\Pr(|U|<z_{0})=\Pr(\tau>1)<1-\alpha_{0}$. Thus $\Pr(U\leq-z_{0})=\frac{1}{2}\Pr(\tau\leq 1)>\alpha_{0}/2$ while $\Pr(U\leq-z_{0}-\varepsilon)=0$ for all $\varepsilon>0$, and $\Pr(U\leq z_{0}-\varepsilon)<1-\frac{1}{2}\Pr(\tau\leq 1)<1-\alpha_{0}/2$ for all $\varepsilon\in(0,z_{0})$ while $\Pr(U\leq z_{0})=1$, so the quantile function of $U$ is continuous at $\alpha_{0}/2$ and $1-\alpha_{0}/2$ with values $-z_{0}$ and $+z_{0}$, respectively. Consequently the scaled endpoints of $n^{1/2}\{I_{n,\alpha_{0}}(g)-Q_{n}g\}$ converge to $\pm z_{0}$ in $P_{n,h}^{\otimes n}$-probability, and $n^{1/2}(Q_{n}g-P_{n,h}g)\Rightarrow N(0,1)$ gives Equation (3.14) of the main paper for every fixed $h\in\mathbb{R}$. Meanwhile, $\mathsf{W}_{2}$ convergence and optional stopping give $n\operatorname{Var}_{n}^{*}(Q_{\infty}g)\to E(U^{2})=E(\tau\wedge 1)<1$, so ([A.29](#A1.E29)) yields $\Omega_{n}(g)\to 1-E(\tau\wedge 1)>0$. More generally, for any nominal level $u=1-\alpha\in(0,1)$, the limiting half-width $r_{U}(u)$ satisfies $r_{U}(u)=z_{0}$ for all $u\geq\Pr(\tau>1)$ (giving constant limiting coverage $1-\alpha_{0}$), while for $0<u<\Pr(\tau>1)$, $r_{U}(u)\in(0,z_{0})$ solves $\int_{-r_{U}(u)}^{r_{U}(u)}f_{U}(x)\,dx=u$; because $\int_{-r}^{r}f_{U}(x)\,dx=\Pr(\tau>1,\,|B_{1}|\leq r)<\Pr(|B_{1}|\leq r)=2\Phi_{\mathrm{N}}(r)-1$ for every $r\in(0,z_{0})$, we have $r_{U}(u)>z_{(1+u)/2}$ and strict overcoverage $2\Phi_{\mathrm{N}}\{r_{U}(u)\}-1>u$ for every $u<1-\alpha_{0}$. ∎

##### Delayed stopping on a sparse barrier set approaching confidence one

Can a sequence of fixed tested levels $1-\alpha_{j}\uparrow 1$ replace density on an upper interval $(1-\alpha_{0},1)$ in Theorem 3.5 of the main paper(b)? One adaptation of the stopped Brownian rule above shows that mere accumulation at confidence one does not suffice. Keep the diffuse sign setup ($E=[0,1]$, $P=Q_{0}=\operatorname{Unif}[0,1]$, $a>0$, $g(x)=2\,1_{\{x>1/2\}}-1$), the pre-repeat reference index $k=\tau_{\mathrm{rep}}-1$, and the variance clock $t_{i}=1-(a+k)/(a+i)$ ($i\geq k$) from Proposition 3.7 of the main paper. Set $z_{j}=3\cdot 10^{j}$, $\alpha_{j}=2\overline{\Phi}_{\mathrm{N}}(z_{j})$ (where $\overline{\Phi}_{\mathrm{N}}=1-\Phi_{\mathrm{N}}$) for $j\geq 0$, and $S=\{\pm z_{j}:j\geq 0\}$, which is closed and locally finite in $\mathbb{R}$. Write $H_{i}=k^{1/2}(Q_{i}-Q_{k})g$ for $i\geq k$, and let $i_{0}=\inf\{i\geq\tau_{\mathrm{rep}}:t_{i}\geq 1/2\}$. Run $K_{i}=I$ until the first repeat and through the first step $i_{*}\geq i_{0}$ whose observed segment $[\min(H_{i_{*}},H_{i_{*}+1}),\,\max(H_{i_{*}},H_{i_{*}+1})]$ meets $S$, then switch to complete refresh $K_{r}(x,\cdot)=Q_{r}$ for all $r\geq i_{*}+1$. At each step $r$, whether any observed segment with $i_{0}\leq i\leq r-1$ met $S$ is a Borel function of $X_{1:r}$, so this predictable all-history strategy preserves $Q_{r}K_{r}=Q_{r}$ on every finite history without depending on $n$ or $h$.

For standard Brownian motion $(B_{t})_{t\in[0,1]}$, put $\tau=\inf\{t\in[1/2,1]:B_{t}\in S\}\wedge 1$ and $U=B_{\tau}$. Fix any $x=z_{j}=3\cdot 10^{j}\geq 3$. If $U>x$, then $B_{1/2}>x$ (otherwise continuity on $[1/2,\tau]$ would force a stop at $x\in S$ first), giving $\Pr(U>x)\leq\Pr(B_{1/2}>x)=\overline{\Phi}_{\mathrm{N}}(2^{1/2}x)<\overline{\Phi}_{\mathrm{N}}(x)$. Conversely, $\Pr(\max_{0\leq t\leq 1}B_{t}\geq x)=2\overline{\Phi}_{\mathrm{N}}(x)$ by reflection. A path hitting $x$ by time $1$ can fail to satisfy $U\geq x$ only if either (i) it already hits $x$ by time $1/2$ (probability $2\overline{\Phi}_{\mathrm{N}}(2^{1/2}x)$ by reflection), or (ii) $\max_{0\leq t\leq 1/2}B_{t}<x$ and it stops at $\tau\in[1/2,1)$ on a barrier $s\in S\cap(-\infty,x)$ before rising to $x$ by time $1$; because every $s\in S\cap(-\infty,x)$ obeys $s\leq x/10$ (including $-3<0.3$ at $j=0$), the strong Markov property at $\tau$ and reflection over remaining time $1-\tau\leq 1/2$ bound this second error by $2\overline{\Phi}_{\mathrm{N}}(0.9\cdot 2^{1/2}x)$. Shifting the Gaussian tail integral yields $\overline{\Phi}_{\mathrm{N}}(\theta x)/\overline{\Phi}_{\mathrm{N}}(x)\leq e^{-(\theta^{2}-1)x^{2}/2}$ for every $\theta>1$ and $x>0$. Applying this at $\theta=2^{1/2}$ and $\theta=0.9\cdot 2^{1/2}$ to each barrier $x=z_{j}$ (where $z_{j}\geq 3$, and $2-2e^{-u^{2}/2}-2e^{-0.31u^{2}}>1$ for all $u\geq 3$) yields

$$
\displaystyle\Pr(U\geq z_{j})\geq 2\overline{\Phi}_{\mathrm{N}}(z_{j})-2\overline{\Phi}_{\mathrm{N}}(2^{1/2}z_{j})-2\overline{\Phi}_{\mathrm{N}}(0.9\cdot 2^{1/2}z_{j})
$$

$$
\displaystyle\geq\bigl{(}2-2e^{-z_{j}^{2}/2}-2e^{-0.31z_{j}^{2}}\bigr{)}\overline{\Phi}_{\mathrm{N}}(z_{j})>\overline{\Phi}_{\mathrm{N}}(z_{j}).
$$

Combining both sides and using symmetry gives $\Pr(U>z_{j})<\alpha_{j}/2<\Pr(U\geq z_{j})$ and $\Pr(U<-z_{j})<\alpha_{j}/2<\Pr(U\leq-z_{j})$, so the quantile function of $U$ is continuous at $\alpha_{j}/2$ and $1-\alpha_{j}/2$ with values $-z_{j}$ and $+z_{j}$ for every $j\geq 0$.

Now fix any deterministic sequence of distinct prefixes $x_{1:n}$ with $Q_{n}g\to 0$. As in the proof of Proposition 3.7 of the main paper, the unstopped unmodified-urn martingale $M_{n}$ started from $(a+n)Q_{n}$ on the clock $t_{i}=1-(a+n)/(a+i)$ converges in law to $B$ in $D[0,1]$ with maximal jump at most $2n^{1/2}/(a+n+1)\to 0$, and linearly interpolating $M_{n}$ between grid times changes it uniformly by at most that maximal jump, so the interpolated unstopped paths converge to $B$ in $C[0,1]$. On the next-draw repeat event $A_{n}=\{X_{n+1}\in\{x_{1},\ldots,x_{n}\}\}$ (which has $\mathsf{P}_{n,x_{1:n}}^{*}$-probability $n/(a+n)\to 1$), we have $k=\tau_{\mathrm{rep}}-1=n$, reference center $Q_{n}g$, first tested grid clock $t_{i_{0}}\downarrow 1/2$, and the continuation coincides with the unmodified urn frozen at the first step $i_{*}\geq i_{0}$ whose observed segment meets $S$, so $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}$ differs in total variation by at most $a/(a+n)\to 0$ from the law of the stopped endpoint $U_{n}$ of $M_{n}$. Because $S$ is countable, closed, and locally finite, $B$ almost surely misses $S$ at $t=1/2$ and $t=1$, stays at positive distance from $S$ on $[1/2,1]$ when $\tau=1$, and crosses the hit barrier immediately after $\tau$ when $\tau<1$ (by strong Markov and reflection). Hence the stopped-endpoint functional is continuous at $B$-almost every path and the discrete overshoot vanishes with the maximal jump, giving $U_{n}\Rightarrow U$; the fourth-moment bound ([A.18](#A1.E18)) upgrades $\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}\to\mathcal{L}(U)$ to $\mathsf{W}_{2}$ along every deterministic distinct prefix sequence with $Q_{n}g\to 0$. Because sample prefixes are almost surely distinct under $P^{\infty}$ and each $P_{n,h}^{\otimes n}$ with $Q_{n}g\to 0$ and $\operatorname{Var}_{Q_{n}}(g)=1-(Q_{n}g)^{2}\to 1$, this $\mathsf{W}_{2}$ convergence holds in $P^{\infty}$-probability and in $P_{n,h}^{\otimes n}$-probability. Quantile continuity at $\alpha_{j}/2$ and $1-\alpha_{j}/2$ and Slutsky’s theorem then give $P_{n,h}^{\otimes n}\{P_{n,h}g\in I_{n,\alpha_{j}}(g)\}\to 2\Phi_{\mathrm{N}}(z_{j})-1=1-\alpha_{j}$ for every fixed $j\geq 0$ and every fixed $h\in\mathbb{R}$, while optional stopping and ([A.29](#A1.E29)) yield $\Omega_{n}(g)\to 1-E(U^{2})=1-E(\tau)>0$ in $P^{\infty}$-probability. This single example rules out replacing upper-interval density by mere accumulation at confidence one, without classifying arbitrary sparse sets or asserting uniform or triangular-level coverage.

##### Complementary clipped-normal rule: exact coverage up to a chosen cutoff

While Proposition 3.7 of the main paper strictly overcovers every nominal level $1-\alpha<1-\alpha_{0}$, a complementary adapted mixture rule on the same diffuse sign setup achieves *exact* limiting coverage $1-\alpha$ simultaneously at every fixed level up to $1-\alpha_{0}$ (and $1-\alpha_{0}<1-\alpha$ above it) across all fixed local tilts, while retaining strictly positive covariance loss. Take $E=[0,1]$, $P=Q_{0}=\operatorname{Unif}[0,1]$, $a>0$, and $g(x)=2\,1_{\{x>1/2\}}-1$ as in Proposition 3.7 of the main paper, so $Pg=0$, $\sigma^{2}=\operatorname{Var}_{P}(g)=1$, $\|g\|_{\infty}=1$, and $\operatorname{Var}_{Q_{i}}(g)=1-(Q_{i}g)^{2}$ on every history. Fix any $\alpha_{0}\in(0,1)$, set $c=z_{1-\alpha_{0}/2}=\Phi_{\mathrm{N}}^{-1}(1-\alpha_{0}/2)>0$ and $F(z)=\max\{-c,\min(z,c)\}$, and define the backward-heat convolution

$$
u(t,x)=E\bigl{[}F\bigl{\{}x+(1-t)^{1/2}Z\bigr{\}}\bigr{]}\qquad(0\leq t<1,\ x\in\mathbb{R},\ Z\sim N(0,1)).
$$

Then $u(0,0)=0$ by symmetry, $u$ solves $u_{t}=-u_{xx}/2$, and differentiating under the Gaussian convolution using $F^{\prime}(z)=1_{\{|z|<c\}}$ almost everywhere gives $u_{x}(t,x)=\Pr\{|x+(1-t)^{1/2}Z|<c\}\in[0,1]$; moreover, for every $\varepsilon\in(0,1)$, all partial derivatives of $u$ of positive orders are uniformly bounded on $[0,1-\varepsilon]\times\mathbb{R}$.

Define one all-history strategy in Equation (2.1) of the main paper (independent of $n$ and $h$) as follows. Use $K_{i}=I$ until the first repeated observation occurs, including the step that absorbs it. In contrast to Proposition 3.7 of the main paper (which recorded the pre-repeat index $j-1$), let $k=\tau_{\mathrm{rep}}=\inf\{j\geq 2:X_{j}\in\{X_{1},\ldots,X_{j-1}\}\}$ count the repeat itself, and put $b=a+k$, $m_{i}=Q_{i}g$, $t_{i}=1-b/(a+i)$ for $i\geq k$ (so $t_{k}=0$ and $t_{i}\uparrow 1$), and $L_{k}=0$. At each step $i\geq k$, before observing $X_{i+1}$, set

$$
\lambda_{i}=u_{x}(t_{i},L_{i})\in[0,1],\qquad K_{i}(x,\cdot)=\lambda_{i}\delta_{x}+(1-\lambda_{i})Q_{i},
$$

and after observing $X_{i+1}$, set $d_{i}=b^{1/2}\{g(X_{i+1})-m_{i}\}/(a+i+1)$ and $L_{i+1}=L_{i}+d_{i}$. Because $K_{i}g(x)=\lambda_{i}g(x)+(1-\lambda_{i})m_{i}$, we have $b^{1/2}(m_{i+1}-m_{i})=\lambda_{i}d_{i}$. Every quantity determining $K_{i}$ at step $i$ is a Borel function of $X_{1:i}$, and both $I$ and $K_{i}$ satisfy $Q_{i}K_{i}=Q_{i}$ on every finite history.

Work under $\mathsf{P}_{k}^{*}$ after any triangular sequence of repeat-at-$k$ histories with $k\to\infty$ and $m_{k}\to 0$. Here $\mathsf{E}_{i}^{*}d_{i}=0$, $|d_{i}|\leq 2b^{-1/2}$, and with $s=a+i\geq b$ and $v_{i}:=\mathsf{E}_{i}^{*}(d_{i}^{2})$,

$$
v_{i}=\frac{b(1-m_{i}^{2})}{(s+1)^{2}}\leq\frac{b}{s(s+1)}=\Delta t_{i}:=t_{i+1}-t_{i},\qquad\Delta t_{i}-v_{i}=\frac{b}{(s+1)^{2}}\left(\frac{1}{s}+m_{i}^{2}\right)\geq 0.
$$

Since $b^{1/2}(m_{\ell+1}-m_{\ell})=\lambda_{\ell}d_{\ell}$ with $\lambda_{\ell}\in[0,1]$, martingale orthogonality and $\mathsf{E}_{k}^{*}m_{i}=m_{k}$ give $b\mathsf{E}_{k}^{*}\{(m_{i}-m_{k})^{2}\}=\sum_{\ell=k}^{i-1}\mathsf{E}_{k}^{*}(\lambda_{\ell}^{2}d_{\ell}^{2})\leq\sum_{\ell=k}^{i-1}\Delta t_{\ell}=t_{i}=1-b/s$, so $1/s$ cancels cleanly:

$$
\frac{1}{s}+\mathsf{E}_{k}^{*}(m_{i}^{2})\leq\frac{1}{s}+m_{k}^{2}+\frac{t_{i}}{b}=m_{k}^{2}+\frac{1}{b}.
$$

Using $b/(s+1)^{2}\leq\Delta t_{i}$, every step obeys $0\leq\mathsf{E}_{k}^{*}(\Delta t_{i}-v_{i})\leq\Delta t_{i}(m_{k}^{2}+1/b)$; summing these nonnegative shortfalls across any finite segment and applying monotone convergence give

$$
0\leq\mathsf{E}_{k}^{*}\sum_{i=k}^{\infty}(\Delta t_{i}-v_{i})\leq m_{k}^{2}+\frac{1}{b}\longrightarrow 0.
$$

Since $\sum_{i=k}^{\infty}v_{i}\leq\sum_{i=k}^{\infty}\Delta t_{i}=1$, $L_{i}$ converges almost surely and in $L^{2}(\mathsf{P}_{k}^{*})$ to $L_{\infty}=\sum_{i=k}^{\infty}d_{i}$. Truncating at $k+k^{2}$ leaves tail second moment at most $\sum_{i\geq k+k^{2}}\Delta t_{i}=b/(b+k^{2})\to 0$, while the finite row $(d_{i})_{k\leq i<k+k^{2}}$ has maximal increment at most $2b^{-1/2}\to 0$ and predictable variance bounded by $1$ and converging to $1$ in $L^{1}(\mathsf{P}_{k}^{*})$ (since $1-\sum_{i=k}^{k+k^{2}-1}v_{i}=(1-t_{k+k^{2}})+\sum_{i=k}^{k+k^{2}-1}(\Delta t_{i}-v_{i})$); hence ([A.10](#A1.E10)) gives $L_{\infty}\Rightarrow Z\sim N(0,1)$.

Fix $\varepsilon\in(0,1/2)$ and let $j=\max\{i\geq k:t_{i}\leq 1-\varepsilon\}$, so $1-t_{j}<\varepsilon+(b+1)^{-1}$. For every $k\leq i<j$, both $t_{i}$ and $t_{i+1}$ lie in $[0,1-\varepsilon]$, where derivatives of $u$ through order three are uniformly bounded by a constant depending only on $\varepsilon$ (and $c$). Expanding $u(t_{i+1},L_{i+1})-u(t_{i},L_{i})$ using $u_{t}=-u_{xx}/2$ and $u_{x}(t_{i},L_{i})=\lambda_{i}$, then summing over $k\leq i<j$ with $u(t_{k},L_{k})=u(0,0)=0$ and $\sum_{i=k}^{j-1}\lambda_{i}d_{i}=b^{1/2}(m_{j}-m_{k})$, gives

$$
\displaystyle b^{1/2}(m_{j}-m_{k})-u(t_{j},L_{j})=-\frac{1}{2}\sum_{i=k}^{j-1}u_{xx}(t_{i},L_{i})\bigl{\{}d_{i}^{2}-\mathsf{E}_{i}^{*}(d_{i}^{2})\bigr{\}}
$$

$$
\displaystyle\quad+\frac{1}{2}\sum_{i=k}^{j-1}u_{xx}(t_{i},L_{i})\bigl{\{}\Delta t_{i}-\mathsf{E}_{i}^{*}(d_{i}^{2})\bigr{\}}-\sum_{i=k}^{j-1}R_{i},
$$

with $|R_{i}|\leq C_{\varepsilon}\{|d_{i}|^{3}+\Delta t_{i}|d_{i}|+(\Delta t_{i})^{2}\}$. The centered quadratic martingale has second moment at most $C_{\varepsilon}^{2}\sum_{i=k}^{j-1}\mathsf{E}_{k}^{*}(d_{i}^{4})\leq C_{\varepsilon}^{2}(4/b)\sum_{i=k}^{\infty}\mathsf{E}_{k}^{*}(d_{i}^{2})\leq 4C_{\varepsilon}^{2}/b\to 0$, and the predictable clock-drift term is bounded in magnitude by $\frac{1}{2}C_{\varepsilon}\sum_{i=k}^{\infty}(\Delta t_{i}-v_{i})$, whose expectation vanishes by the shortfall bound above. Because $d_{i}^{2}\leq 4b/(a+i+1)^{2}\leq 4\Delta t_{i}$, $|d_{i}|\leq 2b^{-1/2}$, and $\Delta t_{i}\leq(b+1)^{-1}$ hold pathwise with $\sum_{i=k}^{j-1}\Delta t_{i}\leq 1$, the remainders obey the pathwise bounds $\sum_{i=k}^{j-1}|d_{i}|^{3}\leq 8b^{-1/2}$, $\sum_{i=k}^{j-1}\Delta t_{i}|d_{i}|\leq 2b^{-1/2}$, and $\sum_{i=k}^{j-1}(\Delta t_{i})^{2}\leq(b+1)^{-1}$, giving $\sum_{i=k}^{j-1}|R_{i}|\leq C_{\varepsilon}\{10b^{-1/2}+(b+1)^{-1}\}\to 0$. Hence $\mathsf{E}_{k}^{*}|b^{1/2}(m_{j}-m_{k})-u(t_{j},L_{j})|\to 0$. Past $j$, $\lambda_{i}\in[0,1]$ gives $\mathsf{E}_{k}^{*}\{b^{1/2}(m_{\infty}-m_{j})\}^{2}\leq 1-t_{j}$ and $\mathsf{E}_{k}^{*}(L_{\infty}-L_{j})^{2}\leq 1-t_{j}$, while $1$-Lipschitz continuity of $F$ gives $\mathsf{E}_{k}^{*}|u(t_{j},L_{j})-F(L_{\infty})|\leq(1-t_{j})^{1/2}(E|Z|+1)$. Sending $k\to\infty$ and then $\varepsilon\downarrow 0$ yields $b^{1/2}(m_{\infty}-m_{k})-F(L_{\infty})\to 0$ in $L^{1}(\mathsf{P}_{k}^{*})$, hence $b^{1/2}(m_{\infty}-m_{k})\Rightarrow F(Z)$. Applying ([A.18](#A1.E18)) at time $k$ and rescaling by $(b/k)^{2}=(1+a/k)^{2}$ yields $\mathsf{E}_{k}^{*}\{b^{1/2}(m_{\infty}-m_{k})\}^{4}\leq 3(1+a/k)^{2}$, giving uniform integrability of squares and hence $\mathsf{W}_{2}[\mathcal{L}_{k}^{*}\{b^{1/2}(m_{\infty}-m_{k})\},\mathcal{L}\{F(Z)\}]\to 0$ along every triangular sequence of repeat-at-$k$ histories with $k\to\infty$ and $m_{k}\to 0$.

Now fix any sequence of distinct external prefixes $x_{1:n}$ with $m_{n}=Q_{n}g\to 0$. Under $\mathsf{P}_{n,x_{1:n}}^{*}$, the next-draw repeat event $A_{n}=\{X_{n+1}\in\{x_{1},\ldots,x_{n}\}\}$ has probability $n/(a+n)\to 1$. On $A_{n}$, $k=n+1$, $b=a+n+1$ satisfies $b/n\to 1$, and each of the $n$ branches $X_{n+1}=x_{r}$ ($1\leq r\leq n$) satisfies $|m_{n+1}(x_{1:n},x_{r})-m_{n}|\leq 2/(a+n+1)$, so $\max_{1\leq r\leq n}|m_{n+1}(x_{1:n},x_{r})|\to 0$. Applying the triangular-sequence limit to a maximizing branch gives $\max_{1\leq r\leq n}\mathsf{W}_{2}[\mathcal{L}_{n+1,x_{1:n}x_{r}}^{*}\{n^{1/2}(m_{\infty}-m_{n})\},\mathcal{L}\{F(Z)\}]\to 0$ after the uniform $O(n^{-1/2})$ recentering and $(n/b)^{1/2}\to 1$ rescaling. On $A_{n}^{c}$ (probability $a/(a+n)$), Cauchy–Schwarz and ([A.18](#A1.E18)) bound $\mathsf{E}_{n}^{*}[\{n^{1/2}(m_{\infty}-m_{n})\}^{2}1_{A_{n}^{c}}]\leq\{3a/(a+n)\}^{1/2}\to 0$. Averaging optimal branch couplings on $A_{n}$ and an independent coupling on $A_{n}^{c}$ by convexity of $\mathsf{W}_{2}^{2}$ gives $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\},\mathcal{L}\{F(Z)\}]\to 0$, and therefore convergence in $P^{\infty}$-probability and in $P_{n,h}^{\otimes n}$-probability for every fixed $h\in\mathbb{R}$.

The clipped law $V=F(Z)$ has standard normal density on $(-c,c)$ and point masses $\alpha_{0}/2$ at $-c$ and $+c$. Its lower quantile function $q_{V}(p)=\inf\{x\in\mathbb{R}:\Pr(V\leq x)\geq p\}$ equals $F\{\Phi_{\mathrm{N}}^{-1}(p)\}$ for every $p\in(0,1)$ and is continuous everywhere on $(0,1)$, including both boundary points $p=\alpha_{0}/2$ and $p=1-\alpha_{0}/2$: at $c$, $\Pr(V\leq c-\varepsilon)\leq\Phi_{\mathrm{N}}(c-\varepsilon)<1-\alpha_{0}/2$ for every $\varepsilon>0$ (with equality for $0<\varepsilon\leq 2c$ and zero for $\varepsilon>2c$) while $\Pr(V\leq c)=1$, so the flat portion at $c$ begins at $1-\alpha_{0}/2$ rather than jumping across it, and symmetrically at $-c$. Under $P^{\infty}$ and each fixed tilt $P_{n,h}^{\otimes n}$, sample prefixes are almost surely distinct, on which $Q_{n}g=n\mathbb{P}_{n}g/(a+n)$ satisfies $n^{1/2}|Q_{n}g-\mathbb{P}_{n}g|\leq an^{1/2}/(a+n)\to 0$ and $\operatorname{Var}_{Q_{n}}(g)=1-(Q_{n}g)^{2}\leq 1$; hence $Q_{n}g\to 0$ and $\operatorname{Var}_{Q_{n}}(g)\to 1$ in $P_{n,h}^{\otimes n}$-probability and $P^{\infty}$-almost surely (verifying Equation (3.12) of the main paper), while $n^{1/2}(Q_{n}g-P_{n,h}g)\Rightarrow N(0,1)$ under $P_{n,h}^{\otimes n}$. Continuity of $q_{V}$ and Slutsky’s theorem therefore give centered scaled interval endpoints $n^{1/2}\{\xi^{*}_{n,\alpha/2}(g)-Q_{n}g\}\to-F(z_{1-\alpha/2})$ and $n^{1/2}\{\xi^{*}_{n,1-\alpha/2}(g)-Q_{n}g\}\to F(z_{1-\alpha/2})$ in $P_{n,h}^{\otimes n}$-probability and limiting coverage

$$
P_{n,h}^{\otimes n}\bigl{\{}P_{n,h}g\in I_{n,\alpha}(g)\bigr{\}}\longrightarrow\Pr\bigl{\{}|Z|\leq F(z_{1-\alpha/2})\bigr{\}}=\min(1-\alpha,\,1-\alpha_{0})
$$

for every fixed $h\in\mathbb{R}$ and every fixed $\alpha\in(0,1)$: exact limiting coverage $1-\alpha$ for every $\alpha\in[\alpha_{0},1)$ (including $\alpha=\alpha_{0}$) and strict undercoverage $1-\alpha_{0}<1-\alpha$ for every $\alpha\in(0,\alpha_{0})$. Finally, $\mathsf{W}_{2}$ convergence and ([A.29](#A1.E29)) yield $\Omega_{n}(g)\to 1-E\{F(Z)^{2}\}=E\{(Z^{2}-c^{2})_{+}\}>0$ in $P^{\infty}$-probability. Thus, whereas Proposition 3.7 of the main paper strictly overcovers below $1-\alpha_{0}$, this single rule achieves exact calibration throughout $(0,1-\alpha_{0}]$ while still carrying strictly positive covariance loss.

##### Bounded tilt ranges fail under both ceilings

On the same diffuse sign setup ($E=[0,1]$, $P=Q_{0}=\operatorname{Unif}[0,1]$, $a>0$, $g(x)=2\,1_{\{x>1/2\}}-1$), fix any $M\geq 0$ and set $c=M+2>0$ and $F(z)=\max\{-c,\min(z,c)\}$. Define one predictable all-history strategy in Equation (2.1) of the main paper (independent of $n$, $h$, and $\alpha$): use $K_{i}=I$ through the first repeated observation at time $k=\tau_{\mathrm{rep}}$ (including the step that absorbs it); from step $k$ onward, run the clipped-normal backward-heat mixture above with cutoff $c=M+2$ if $(k-1)^{1/2}|Q_{k-1}g|\leq 1$, and otherwise keep $K_{i}=I$ for all $i\geq k$. For each fixed $k$ the test uses only $X_{1:k-1}$. Whether the first repeat has occurred by step $i$ and its time if it has are determined by $X_{1:i}$, so every kernel $K_{i}$ is a Borel function of $X_{1:i}$ satisfying $Q_{i}K_{i}=Q_{i}$ on every finite history. Under $P^{\infty}$ and each fixed tilt $P_{n,h}^{\otimes n}$ ($n>h^{2}$), sample prefixes are almost surely distinct, on which $Q_{n}=(aQ_{0}+n\mathbb{P}_{n})/(a+n)$ gives $n^{1/2}|Q_{n}g-\mathbb{P}_{n}g|\leq an^{1/2}/(a+n)\to 0$ and $\operatorname{Var}_{Q_{n}}(g)=1-(Q_{n}g)^{2}\leq 1$ tending to $1$ ($P^{\infty}$-almost surely and in $P_{n,h}^{\otimes n}$-probability), verifying both the predictive-variance ceiling Equation (3.12) of the main paper and the reported-width bound $(W_{n}-1)_{+}\to 0$ via Equation (3.13) of the main paper.

Fix any sequence of distinct prefixes $x_{1:n}$ with $Q_{n}g\to 0$, and put $T_{n}=n^{1/2}Q_{n}g$, $\mu_{n}=\mathcal{L}_{n,x_{1:n}}^{*}\{n^{1/2}(Q_{\infty}-Q_{n})g\}$, and $\nu_{n}=1_{\{|T_{n}|\leq 1\}}\mathcal{L}\{F(Z)\}+1_{\{|T_{n}|>1\}}N(0,1)$ ($Z\sim N(0,1)$). On the next-draw repeat event $A_{n}=\{X_{n+1}\in\{x_{1},\ldots,x_{n}\}\}$ (probability $n/(a+n)\to 1$), every repeating branch $X_{n+1}=x_{r}$ ($1\leq r\leq n$) has $k=n+1$ and the same pre-repeat statistic $(k-1)^{1/2}|Q_{k-1}g|=|T_{n}|$, so all $n$ branches make the identical continuation choice. Along any subsequence with $|T_{n}|\leq 1$, the clipped-normal restart proof above (using ([A.18](#A1.E18)) on the exceptional event $A_{n}^{c}$ of probability $a/(a+n)\to 0$) gives $\mathsf{W}_{2}[\mu_{n},\mathcal{L}\{F(Z)\}]\to 0$. Along any subsequence with $|T_{n}|>1$, every branch in $A_{n}$ continues as an unmodified Pólya urn from $(a+n+1)Q_{n+1}$ with $\max_{1\leq r\leq n}|Q_{n+1}g-Q_{n}g|\leq 2/(a+n+1)\to 0$ and $\operatorname{Var}_{Q_{n+1}}(g)\to 1$, so applying [Lemma A.2](#A1.Thmtheorem2) uniformly across the $n$ branches, recentering by $O(n^{-1/2})$, and bounding $A_{n}^{c}$ by ([A.18](#A1.E18)) and convexity of $\mathsf{W}_{2}^{2}$ yield $\mathsf{W}_{2}\{\mu_{n},N(0,1)\}\to 0$. By the subsequence principle, $\mathsf{W}_{2}(\mu_{n},\nu_{n})\to 0$ along every distinct prefix sequence with $Q_{n}g\to 0$, hence in $P^{\infty}$-probability and in $P_{n,h}^{\otimes n}$-probability for every fixed $h\in\mathbb{R}$.

Fix any $|h|\leq M$ and $\alpha\in(0,1)$, and set $r=z_{1-\alpha/2}>0$. Under $P_{n,h}^{\otimes n}$, $n^{1/2}P_{n,h}g=h$ and $T_{n}=n^{1/2}\mathbb{P}_{n}g+O(n^{-1/2})\Rightarrow T\sim N(h,1)$. Because the lower quantile functions of both $F(Z)$ and $N(0,1)$ are continuous on $(0,1)$, $\mathsf{W}_{2}(\mu_{n},\nu_{n})\to 0$ in $P_{n,h}^{\otimes n}$-probability shows that the centered scaled endpoints $n^{1/2}\{\xi^{*}_{n,\alpha/2}(g)-Q_{n}g\}$ and $n^{1/2}\{\xi^{*}_{n,1-\alpha/2}(g)-Q_{n}g\}$ differ from $-r_{n}$ and $+r_{n}$ by $o_{P_{n,h}^{\otimes n}}(1)$, where $r_{n}=1_{\{|T_{n}|\leq 1\}}\min(r,c)+1_{\{|T_{n}|>1\}}r$. Whenever $|h|\leq M$ and $|t|\leq 1$, we have $|h-t|\leq M+1<M+2=c$, so $|h-t|\leq\min(r,c)$ holds if and only if $|h-t|\leq r$, and every decision boundary has zero probability under the continuous law $T\sim N(h,1)$. Slutsky’s theorem and the Portmanteau theorem therefore yield

$$
\displaystyle P_{n,h}^{\otimes n}\bigl{\{}P_{n,h}g\in I_{n,\alpha}(g)\bigr{\}}\longrightarrow\Pr\bigl{\{}|T|\leq 1,\,|h-T|\leq\min(r,c)\bigr{\}}
$$

$$
\displaystyle\quad+\Pr\bigl{\{}|T|>1,\,|h-T|\leq r\bigr{\}}
$$

$$
\displaystyle=\Pr\bigl{(}|h-T|\leq r\bigr{)}=1-\alpha
$$

for every fixed $\alpha\in(0,1)$ and every $|h|\leq M$. Nevertheless, under $P^{\infty}$ ($h=0$), $T_{n}\Rightarrow T\sim N(0,1)$ and $\mathsf{W}_{2}(\mu_{n},\nu_{n})\to 0$ together with ([A.29](#A1.E29)) give

$$
\displaystyle\Omega_{n}(g)=\frac{n}{a+n+1}\operatorname{Var}_{Q_{n}}(g)-\int_{\mathbb{R}}x^{2}\,\mu_{n}(dx)
$$

$$
\displaystyle=E\bigl{\{}(Z^{2}-c^{2})_{+}\bigr{\}}1_{\{|T_{n}|\leq 1\}}+o_{P^{\infty}}(1)\Longrightarrow E\bigl{\{}(Z^{2}-c^{2})_{+}\bigr{\}}1_{\{|T|\leq 1\}},
$$

which is strictly positive with probability $\Pr(|T|\leq 1)>0$, so $\Omega_{n}(g)\not\to 0$ in $P^{\infty}$-probability and conclusions (ii)–(iv) of Theorem 3.5 of the main paper fail.

<a id="A2"></a>

## Appendix B Finite-interior calibration and the boundary trigger

<a id="A2.SS1"></a>

### B.1 Interior finite-state calibration

We now prove Theorem 4.1 of the main paper. The transfer results of Berti et al. ([2009](#bib.bib11), Theorems 1–2) require absolute continuity on the infinite sequence, together with uniform integrability or control of a conditional density error. Even in a two-color Pólya urn the limiting frequency has a continuous beta law, so the event that it equals the fixed sampling probability has working probability zero and sampling probability one. We transfer events only over a window of length proportional to $n$. The argument has two ingredients. On a finite interior, $n^{1/2}$-tightness of the forecast makes continuation over a relative window mutually contiguous with external sampling ([Lemma B.1](#A2.Thmtheorem1)). Under the hybrid law that samples a prefix externally and then continues it, the kernel displacements are martingale differences, so their vanishing sum forces their vanishing size and, with it, the covariance deficit ([Lemma B.2](#A2.Thmtheorem2)). The second ingredient holds on any standard Borel space; the first relies on the finite interior, and the boundary trigger of [Section B.2](#A2.SS2) shows what happens when it fails.

Let $E=\{1,\ldots,d\}$, write probability vectors as columns, fix $a>0$, any initial probability vector $q_{0}\in\Delta_{d}$, and a full-support sampling probability vector $p\in\Delta_{d}^{\circ}$ with $p_{\min}=\min_{x\in E}p_{x}>0$, and consider any invariant harmonic rule specified on every finite history by predictable row-stochastic matrices $K_{i}$ (with every row $x\in E$ defined as a probability vector on $E$, including at states with $q_{i}(x)=0$, without continuity, reversibility, or convergence assumptions) satisfying $K_{i}^{T}q_{i}=q_{i}$ and

$$
q_{i+1}=q_{i}+\gamma_{i+1}(K_{i}^{T}e_{X_{i+1}}-q_{i}),\qquad\gamma_{i+1}=(a+i+1)^{-1}.
$$

Take the coordinate feature $\Phi(x)=e_{x}$, write $\widehat{p}_{n}$ for the empirical probability vector, $\Sigma_{0}=\operatorname{diag}(p)-pp^{T}$, and let $\mathfrak{d}_{i}$ and $\Omega_{n}$ denote the trace deficit and weighted future covariance deficit in Equations (3.1)–(3.2) of the main paper for $\Phi$.

<a id="A2.Thmtheorem1"></a>

**Lemma B.1 .**

*In the finite-state invariant harmonic setup above ($E=\{1,\ldots,d\}$, $a>0$, $q_{0}\in\Delta_{d}$, $p\in\Delta_{d}^{\circ}$, and predictable row-stochastic $K_{i}$ satisfying $K_{i}^{T}q_{i}=q_{i}$ on every history), fix $\kappa>1$, set $N=\lfloor\kappa n\rfloor$, and let $F_{n}:E^{N}\to[0,b]$ be measurable functions of the first $N$ observations with a deterministic bound $b<\infty$. Under external i.i.d. sampling from $p$, if $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$, then*

<a id="A2.E1"></a>

$$
\mathsf{E}_{n}^{*}F_{n}\longrightarrow 0\quad\text{in }P^{\infty}\text{-probability}\qquad\Longleftrightarrow\qquad E_{P}F_{n}\longrightarrow 0.
\tag{B.1}
$$

**Proof.**

Put $\Delta_{i}=q_{i}-p$ and $V_{i}=\|\Delta_{i}\|_{2}^{2}$. We first establish a conditional $L^{2}$ window bound valid under both laws and on every starting history, without assuming $q_{0}\in\Delta_{d}^{\circ}$. Set $c=1+2d$. Under continuation $\mathsf{P}_{n}^{*}$, $q_{i}$ is a vector martingale with $\|K_{i}^{T}e_{x}\|_{2}^{2}\leq 1$, so $\mathsf{E}_{i}^{*}V_{i+1}=V_{i}+\gamma_{i+1}^{2}\mathsf{E}_{i}^{*}\|K_{i}^{T}e_{X_{i+1}}-q_{i}\|_{2}^{2}\leq V_{i}+\gamma_{i+1}^{2}$. Under external sampling $P^{\infty}$, invariance $K_{i}^{T}q_{i}=q_{i}$ on every history gives the exact recursion

$$
\Delta_{i+1}=(I-\gamma_{i+1}K_{i}^{T})\Delta_{i}+\gamma_{i+1}\zeta_{i+1},\qquad\zeta_{i+1}=K_{i}^{T}(e_{X_{i+1}}-p),
$$

with $E_{P}(\zeta_{i+1}\mid\mathcal{F}_{i})=0$ and $E_{P}(\|\zeta_{i+1}\|_{2}^{2}\mid\mathcal{F}_{i})\leq 1$. Because $\|K_{i}^{T}\|_{2\to 2}\leq\|K_{i}\|_{F}\leq d^{1/2}$, $\gamma_{i+1}<1$, and $2d^{1/2}+d\leq 1+2d=c$, conditional orthogonality gives

$$
E_{P}(V_{i+1}\mid\mathcal{F}_{i})\leq(1+d^{1/2}\gamma_{i+1})^{2}V_{i}+\gamma_{i+1}^{2}\leq(1+c\gamma_{i+1})V_{i}+\gamma_{i+1}^{2}.
$$

Hence, under either conditional expectation $E_{i}\in\{\mathsf{E}_{i}^{*},E_{P}(\cdot\mid\mathcal{F}_{i})\}$, $E_{i}V_{i+1}\leq(1+c\gamma_{i+1})V_{i}+\gamma_{i+1}^{2}$ for all $i\geq 0$. For any integers $1\leq m\leq N^{\prime}$, set $A_{m}=1$ and $A_{i}=\prod_{j=m}^{i-1}(1+c\gamma_{j+1})$ for $m<i\leq N^{\prime}$. Since $\log A_{i}\leq c\sum_{j=m}^{i-1}(j+1)^{-1}\leq c\int_{m}^{i}x^{-1}\,dx\leq c\log(N^{\prime}/m)$ gives $1\leq A_{i}\leq(N^{\prime}/m)^{c}$ and $\sum_{j=m}^{i-1}\gamma_{j+1}^{2}\leq\sum_{j=m}^{i-1}\{j(j+1)\}^{-1}<1/m$, dividing by $A_{j+1}$ and iterating conditional expectations give $E(V_{i}\mid\mathcal{F}_{m})\leq(N^{\prime}/m)^{c}(V_{m}+1/m)$ for all $m\leq i\leq N^{\prime}$. Summing over $m\leq i<N^{\prime}$ yields, under both laws,

$$
E\!\left(\sum_{i=m}^{N^{\prime}-1}V_{i}\Bigm{|}\mathcal{F}_{m}\right)\leq\frac{N^{\prime}-m}{m}\left(\frac{N^{\prime}}{m}\right)^{c}(mV_{m}+1).
$$

Now fix $L>0$, set $G_{n}(L)=\{nV_{n}\leq L\}\in\mathcal{F}_{n}$, and take $n\geq\max\{1,4L/p_{\min}^{2}\}$. On $G_{n}(L)$, every coordinate satisfies $|q_{n}(x)-p_{x}|\leq(L/n)^{1/2}\leq p_{\min}/2$, hence $q_{n}(x)\geq p_{\min}/2$. Because $q_{i+1}\geq(1-\gamma_{i+1})q_{i}$ coordinatewise at every step, telescoping from $n$ to any $i\in\{n,\ldots,N\}$ yields, on every extension of a prefix $x_{1:n}\in G_{n}(L)$,

$$
q_{i}(x)\geq\frac{a+n}{a+i}q_{n}(x)\geq\frac{a+n}{a+\kappa n}\cdot\frac{p_{\min}}{2}>\frac{p_{\min}}{2\kappa}=:\rho>0.
$$

Consequently, for each prefix $x_{1:n}\in G_{n}(L)$, the continuation law $\mathsf{P}_{n,x_{1:n}}^{*}$ and the external law $P^{\otimes(N-n)}$ on $X_{n+1:N}$ are mutually absolutely continuous with strictly positive likelihood ratio $\prod_{i=n}^{N-1}q_{i}(X_{i+1})/p(X_{i+1})>0$ and reciprocal. Since $p_{x}\geq p_{\min}>\rho$ as well, every extension from $x_{1:n}\in G_{n}(L)$ obeys both $\chi^{2}(q_{i}\|p)\leq V_{i}/\rho$ and $\chi^{2}(p\|q_{i})\leq V_{i}/\rho$ for $n\leq i<N$.

Fix $x_{1:n}\in G_{n}(L)$, and let $(\nu,\mu)$ be either $(\mathsf{P}_{n,x_{1:n}}^{*},P^{\otimes(N-n)})$ or $(P^{\otimes(N-n)},\mathsf{P}_{n,x_{1:n}}^{*})$ on $X_{n+1:N}$, with one-step likelihood ratio $r_{i+1}$ and partial product $\Lambda_{j}=\prod_{i=n}^{j-1}r_{i+1}$ ($\Lambda_{n}=1$, $\Lambda_{N}=d\nu/d\mu$). For every $n\leq i<N$, $E_{\mu}(r_{i+1}^{2}\mid\mathcal{F}_{i})\leq 1+V_{i}/\rho$ and $1+u\leq e^{u}$ give $E_{\mu}(r_{i+1}^{2}e^{-V_{i}/\rho}\mid\mathcal{F}_{i})\leq 1$. Iterating conditional expectations over $i=N-1,\ldots,n$ yields the damped second-moment bound

$$
E_{\mu}\!\left\{\left(\frac{d\nu}{d\mu}\right)^{2}\exp\!\left(-\frac{1}{\rho}\sum_{i=n}^{N-1}V_{i}\right)\right\}\leq 1.
$$

Meanwhile, applying the conditional $L^{2}$ window bound at $m=n$ and $N^{\prime}=N$ on $G_{n}(L)$ gives $E_{\nu}(\sum_{i=n}^{N-1}V_{i})\leq(\kappa-1)\kappa^{c}(L+1)=:C(\kappa,L)$. Fix $M>0$ and set $B_{M}=\{\sum_{i=n}^{N-1}V_{i}\leq M\}$. Splitting $E_{\nu}(F_{n})=E_{\mu}\{F_{n}(d\nu/d\mu)1_{B_{M}}\}+E_{\nu}(F_{n}1_{B_{M}^{c}})$, applying Cauchy–Schwarz on $B_{M}$ (using $E_{\mu}(F_{n}^{2})\leq bE_{\mu}(F_{n})$ and $\exp(\rho^{-1}\sum_{i=n}^{N-1}V_{i})\leq e^{M/\rho}$) together with Markov’s inequality on $B_{M}^{c}$, and adding the trivial bound $b\,1\{nV_{n}>L\}$ outside $G_{n}(L)$ yield, for every prefix $x_{1:n}\in E^{n}$ and $n\geq\max\{1,4L/p_{\min}^{2}\}$,

<a id="A2.E2"></a>

$$
\displaystyle\mathsf{E}_{n}^{*}F_{n}\leq e^{M/(2\rho)}\bigl{\{}b\,E_{P}(F_{n}\mid\mathcal{F}_{n})\bigr{\}}^{1/2}+\frac{b\,C(\kappa,L)}{M}+b\,1\{nV_{n}>L\},
$$

$$
\displaystyle E_{P}(F_{n}\mid\mathcal{F}_{n})\leq e^{M/(2\rho)}\bigl{\{}b\,\mathsf{E}_{n}^{*}F_{n}\bigr{\}}^{1/2}+\frac{b\,C(\kappa,L)}{M}+b\,1\{nV_{n}>L\}.
\tag{B.2}
$$

Because $nV_{n}=O_{P^{\infty}}(1)$ and $0\leq E_{P}(F_{n}\mid\mathcal{F}_{n})\leq b$ (so $E_{P}(F_{n}\mid\mathcal{F}_{n})\to 0$ in $P^{\infty}$-probability if and only if $E_{P}F_{n}\to 0$), choosing $L$ so that $\sup_{n\geq 1}P^{\infty}(nV_{n}>L)$ is arbitrarily small, then choosing $M$ so that $b\,C(\kappa,L)/M$ is arbitrarily small, and sending $n\to\infty$ in ([B.2](#A2.E2)) establish both implications in ([B.1](#A2.E1)). ∎

The next lemma is stated on a general space. For $\kappa>1$ and $N=\lfloor\kappa n\rfloor$, let $\mathsf{H}_{n}$ denote the *hybrid law* of $X_{1:N}$ that draws $X_{1:n}$ i.i.d. from $P$ and then draws $X_{n+1:N}$ from the continuation law $\mathsf{P}_{n,X_{1:n}}^{*}$. Thus $E_{\mathsf{H}_{n}}F=E_{P}\mathsf{E}_{n}^{*}F$ for bounded measurable $F$ of the first $N$ observations. We say that *window contiguity* holds at $\kappa$ if $\mathsf{H}_{n}(A_{n})\to 0$ for every sequence of events $A_{n}\in\mathcal{F}_{N}$ with $P^{\infty}(A_{n})\to 0$.

<a id="A2.Thmtheorem2"></a>

**Lemma B.2 .**

*Let $E$ be a standard Borel space, let $\Phi:E\to\mathcal{H}$ be Borel with $\sup_{x}\|\Phi(x)\|\leq B$, and consider any invariant harmonic rule ([A.2](#A1.E2)), with hybrid law $\mathsf{H}_{n}$ as above, kernel residual $R_{i}=K_{i}\Phi-\Phi$, and trace deficit $\mathfrak{d}_{i}$ for $\Phi$.*

- (i) *On every history,* $\mathfrak{d}_{i}\leq 2B\{Q_{i}\|R_{i}\|^{2}\}^{1/2}$.

- (ii) *Fix* $\kappa>1$ *and* $N=\lfloor\kappa n\rfloor$*. If* $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ *in* $P^{\infty}$*-probability and window contiguity holds at* $\kappa$*, then*

  <a id="A2.E3"></a>

  $$
  \frac{1}{n}\sum_{j=n}^{N-1}E_{\mathsf{H}_{n}}\bigl{(}Q_{j}\|R_{j}\|^{2}\bigr{)}\longrightarrow 0,\qquad\frac{1}{n}\sum_{j=n}^{N-1}E_{P}\mathsf{E}_{n}^{*}\mathfrak{d}_{j}\longrightarrow 0.
  \tag{B.3}
  $$

- (iii) *If the second limit in (*[B.3](#A2.E3)*) holds for every* $\kappa>1$*, then* $\Omega_{n}\to 0$ *in* $P^{\infty}$*-probability.*

**Proof.**

For part (i), invariance gives $Q_{i}K_{i}\Phi=Q_{i}\Phi$, so $\Phi$ and $K_{i}\Phi$ have the same $Q_{i}$-mean and

$$
\mathfrak{d}_{i}=\operatorname{tr}C_{\Phi}(Q_{i})-\operatorname{tr}\operatorname{Cov}_{Q_{i}}(K_{i}\Phi)=Q_{i}\|\Phi\|^{2}-Q_{i}\|K_{i}\Phi\|^{2}.
$$

Write $\|\cdot\|_{Q_{i}}$ for the norm of $L^{2}(Q_{i};\mathcal{H})$. Conditional Jensen’s inequality and invariance give $\|K_{i}\Phi\|_{Q_{i}}\leq\|\Phi\|_{Q_{i}}\leq B$, and the triangle inequality gives

$$
\mathfrak{d}_{i}=\bigl{(}\|\Phi\|_{Q_{i}}-\|K_{i}\Phi\|_{Q_{i}}\bigr{)}\bigl{(}\|\Phi\|_{Q_{i}}+\|K_{i}\Phi\|_{Q_{i}}\bigr{)}\leq 2B\,\|\Phi-K_{i}\Phi\|_{Q_{i}}.
$$

For part (ii), consider first a scalar feature $\Phi=g$. For $k=i+1\leq m$ the scaled martingale increment $m^{1/2}Y_{m,k}$ in the proof of Berti, Pratelli and Rigo ([2004](#bib.bib7), Theorem 3.3) is

$$
g(X_{i+1})-(i+1)Q_{i+1}g+iQ_{i}g=-R_{i}(X_{i+1})+a(Q_{i+1}-Q_{i})g
$$

under the harmonic update. The last term sums to a bounded difference. The first part of their theorem assumes almost sure convergence of $\sum_{k=1}^{m}Y_{m,k}^{2}$. Here we transfer convergence of the sum of Hilbert-valued displacements over a finite window and deduce that the normalized quadratic variation tends to zero in mean.

Put $S_{j}=\sum_{i<j}R_{i}(X_{i+1})$. The telescoping in Equation (3.8) of the main paper gives

$$
S_{j}=(a+j)(Q_{j}\Phi-\mathbb{P}_{j}\Phi)+a(\mathbb{P}_{j}\Phi-Q_{0}\Phi),
$$

so the centering hypothesis at times $n$ and $N$, together with $N/n\to\kappa$, gives $n^{-1/2}\|S_{N}-S_{n}\|\to 0$ in $P^{\infty}$-probability. The events $\{\|S_{N}-S_{n}\|>\varepsilon n^{1/2}\}$ belong to $\mathcal{F}_{N}$, so window contiguity transfers this convergence to $\mathsf{H}_{n}$-probability. Under $\mathsf{H}_{n}$ and for $n\leq j<N$, $X_{j+1}$ has conditional law $Q_{j}$ given $\mathcal{F}_{j}$, and invariance gives $Q_{j}R_{j}=0$. The increments $R_{j}(X_{j+1})$ of $S_{j}$ over the window are therefore Hilbert martingale differences of norm at most $2B$. Applying the general fourth-moment bound from ([A.17](#A1.E17)) with deterministic norm bound $2Bn^{-1/2}$ on each of the $N-n\leq(\kappa-1)n$ scaled window increments (total squared bound at most $4B^{2}(\kappa-1)$) gives

$$
E_{\mathsf{H}_{n}}\bigl{\|}n^{-1/2}(S_{N}-S_{n})\bigr{\|}^{4}\leq 48B^{4}(\kappa-1)^{2}.
$$

A sequence that tends to zero in probability and is bounded in $L^{4}$ tends to zero in $L^{2}$. Martingale orthogonality then yields the first limit in ([B.3](#A2.E3)):

$$
\frac{1}{n}\sum_{j=n}^{N-1}E_{\mathsf{H}_{n}}\bigl{(}Q_{j}\|R_{j}\|^{2}\bigr{)}=E_{\mathsf{H}_{n}}\bigl{\|}n^{-1/2}(S_{N}-S_{n})\bigr{\|}^{2}\longrightarrow
0.
$$

Part (i), Jensen’s inequality, and the Cauchy–Schwarz inequality over the window give

$$
\frac{1}{n}\sum_{j=n}^{N-1}E_{\mathsf{H}_{n}}\mathfrak{d}_{j}\leq 2B(\kappa-1)^{1/2}\,\Bigl{\{}\frac{1}{n}\sum_{j=n}^{N-1}E_{\mathsf{H}_{n}}\bigl{(}Q_{j}\|R_{j}\|^{2}\bigr{)}\Bigr{\}}^{1/2}\longrightarrow 0,
$$

and $E_{\mathsf{H}_{n}}\mathfrak{d}_{j}=E_{P}\mathsf{E}_{n}^{*}\mathfrak{d}_{j}$ for $n\leq j<N$.

For part (iii), split the series in Equation (3.2) of the main paper at $N=\lfloor\kappa n\rfloor$ and use $\mathfrak{d}_{i}\leq B^{2}$ beyond it:

$$
\Omega_{n}\leq\frac{1}{n}\sum_{j=n}^{N-1}\mathsf{E}_{n}^{*}\mathfrak{d}_{j}+\frac{B^{2}n}{a+N+1}\leq\frac{1}{n}\sum_{j=n}^{N-1}\mathsf{E}_{n}^{*}\mathfrak{d}_{j}+\frac{B^{2}}{\kappa}.
$$

The first term is nonnegative and its $P^{\infty}$-expectation tends to zero, so $P^{\infty}(\Omega_{n}>2B^{2}/\kappa)\to 0$ for every $\kappa>1$. ∎

**Proof of Theorem 4.1 of the main paper.**

For part (a), the occupation equivalence in [Section A.4](#A1.SS4) uses only $0\leq\mathfrak{d}_{i}\leq 1$ and shows that $\Omega_{n}\to 0$ in $P^{\infty}$-probability if and only if $\mathsf{E}_{n}^{*}F_{n}^{\kappa,t}\to 0$ in $P^{\infty}$-probability for every $\kappa>1$ and $t>0$, where $F_{n}^{\kappa,t}=n^{-1}\sum_{i=n}^{\lfloor\kappa n\rfloor}1\{\mathfrak{d}_{i}>t\}$. Under $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$, [Lemma B.1](#A2.Thmtheorem1) shows that $\mathsf{E}_{n}^{*}F_{n}^{\kappa,t}\to 0$ in $P^{\infty}$-probability if and only if $E_{P}F_{n}^{\kappa,t}\to 0$. If $n^{-1}\sum_{i<n}E_{P}\mathfrak{d}_{i}\to 0$, then, setting $N=\lfloor\kappa n\rfloor$, Markov’s inequality gives

$$
E_{P}F_{n}^{\kappa,t}\leq\frac{1}{nt}\sum_{i=n}^{N}E_{P}\mathfrak{d}_{i}\leq\frac{N+1}{nt}\cdot\frac{1}{N+1}\sum_{i=0}^{N}E_{P}\mathfrak{d}_{i}\longrightarrow
0
$$

for every $\kappa>1$ and $t>0$. Conversely, suppose $E_{P}F_{n}^{2,t}\to 0$ for every $t>0$. Covering $[0,n)$ by $[0,\lfloor n2^{-K}\rfloor)$ and the $K$ dyadic windows $[\lfloor n2^{-k}\rfloor,\lfloor n2^{-k+1}\rfloor)$ ($1\leq k\leq K$) gives

<a id="A2.E4"></a>

$$
\frac{1}{n}E_{P}\sum_{i<n}1\{\mathfrak{d}_{i}>t\}\leq 2^{-K}+\sum_{k=1}^{K}2^{-k}E_{P}F_{\lfloor n2^{-k}\rfloor}^{2,t}+o(1),
\tag{B.4}
$$

so letting $n\to\infty$ and then $K\to\infty$ proves $n^{-1}E_{P}\sum_{i<n}1\{\mathfrak{d}_{i}>t\}\to 0$; using $\mathfrak{d}_{i}\leq t+1\{\mathfrak{d}_{i}>t\}$ and letting $t\downarrow 0$ gives $n^{-1}\sum_{i<n}E_{P}\mathfrak{d}_{i}\to 0$. Since $0\leq n^{-1}\sum_{i<n}\mathfrak{d}_{i}\leq 1$, convergence in expectation to zero is equivalent to convergence to zero in $P^{\infty}$-probability.

For part (b), suppose first that (i) holds, so each coordinate indicator $e_{j}$ ($1\leq j\leq d$) satisfies Equation (3.11) of the main paper along its tilted family in Equation (3.9) of the main paper, where $\sigma_{j}^{2}=p_{j}(1-p_{j})>0$ because $p\in\Delta_{d}^{\circ}$ and $d\geq 2$. Step 1 of [Section A.8](#A1.SS8) at $h=0$ uses only the uniform bound $\operatorname{Var}_{Q_{n}}(e_{j})\leq 1$ to show that $n^{1/2}\{q_{n}(j)-p_{j}\}$ is tight under $P^{\infty}$, which implies $q_{n}(j)\to p_{j}$ and $\operatorname{Var}_{Q_{n}}(e_{j})=q_{n}(j)\{1-q_{n}(j)\}\to\sigma_{j}^{2}$ in $P^{\infty}$-probability. Consequently Equation (3.12) of the main paper holds for each $e_{j}$, and part (b) of Theorem 3.5 of the main paper yields $n^{1/2}\{q_{n}(j)-\widehat{p}_{n}(j)\}\to 0$ in $P^{\infty}$-probability for all $1\leq j\leq d$, proving (i) $\Rightarrow$ (ii).

Next, assume (ii), so $n^{1/2}(q_{n}-\widehat{p}_{n})\to 0$ in $P^{\infty}$-probability. The central limit theorem for $\widehat{p}_{n}$ gives $n^{1/2}(q_{n}-p)\Rightarrow N_{\mathbb{R}^{d}}(0,\Sigma_{0})$; in particular, $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$, and $q_{n}\to p$ in $P^{\infty}$-probability gives trace-norm covariance consistency $\|C_{\Phi}(q_{n})-\Sigma_{0}\|_{1}\to 0$. [Lemma B.1](#A2.Thmtheorem1), applied to indicators $F_{n}=1_{A_{n}}$ and followed by bounded convergence, shows that window contiguity holds at every $\kappa>1$. [Lemma B.2](#A2.Thmtheorem2) with $B=1$ therefore gives $\Omega_{n}\to 0$ in $P^{\infty}$-probability, and the Gaussian equivalences ([A.14](#A1.E14)) yield $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}(q_{\infty}-q_{n})\},N_{\mathbb{R}^{d}}(0,\Sigma_{0})]\to 0$ in $P^{\infty}$-probability. Since $d\geq 2$, $\Sigma_{0}\neq 0$ for interior $p$, so [Lemma A.3](#A1.Thmtheorem3) gives $P^{\infty}\{p\in B_{n,\alpha}\}\to 1-\alpha$, and projecting onto any fixed nonconstant contrast $f\in\mathbb{R}^{d}$ ($f^{T}\Sigma_{0}f>0$) yields $\mathsf{W}_{2}[\mathcal{L}_{n}^{*}\{n^{1/2}f^{T}(q_{\infty}-\widehat{p}_{n})\},N(0,f^{T}\Sigma_{0}f)]\to 0$ in $P^{\infty}$-probability and hence all conclusions of Theorem 3.5 of the main paper (in particular (ii) $\Rightarrow$ (i)).

To establish (ii) $\Rightarrow$ (iii) and the $L^{1}$ Frobenius bound, fix $\kappa>1$ and $N=\lfloor\kappa n\rfloor$. For the coordinate feature, $Q_{j}\|R_{j}\|^{2}=\sum_{x}q_{j}(x)\|K_{j}^{T}e_{x}-e_{x}\|_{2}^{2}\geq\min_{x}q_{j}(x)\,\|K_{j}-I\|_{F}^{2}$. The coordinatewise bound $q_{j+1}\geq(1-\gamma_{j+1})q_{j}$ gives $q_{j}\geq\{(a+n)/(a+j)\}q_{n}\geq q_{n}/\kappa$ for $n\leq j\leq N$. On the event $G_{n}=\{\min_{x}q_{n}(x)\geq p_{\min}/2\}\in\mathcal{F}_{n}$, whose $P^{\infty}$-probability tends to one, $\|K_{j}-I\|_{F}^{2}\leq(2\kappa/p_{\min})Q_{j}\|R_{j}\|^{2}$ throughout the window; always, $\|K_{j}-I\|_{F}^{2}\leq 2d$. With $F_{n}^{\prime}=n^{-1}\sum_{j=n}^{N-1}\|K_{j}-I\|_{F}^{2}\leq 2d(\kappa-1)$, the first limit in ([B.3](#A2.E3)) gives

$$
E_{P}\mathsf{E}_{n}^{*}F_{n}^{\prime}=E_{\mathsf{H}_{n}}F_{n}^{\prime}\leq\frac{2\kappa}{p_{\min}}\cdot\frac{1}{n}\sum_{j=n}^{N-1}E_{\mathsf{H}_{n}}\bigl{(}Q_{j}\|R_{j}\|^{2}\bigr{)}+2d(\kappa-1)P^{\infty}(G_{n}^{c})\longrightarrow 0.
$$

Hence $\mathsf{E}_{n}^{*}F_{n}^{\prime}\to 0$ in $P^{\infty}$-probability, and the reverse implication in ([B.1](#A2.E1)) gives $E_{P}F_{n}^{\prime}\to 0$. Taking $\kappa=2$ and repeating the dyadic cover ([B.4](#A2.E4)) with $\|K_{i}-I\|_{F}^{2}/(2d)$ in place of the indicators proves $n^{-1}\sum_{i<n}E_{P}\|K_{i}-I\|_{F}^{2}\to 0$ and hence (iii).

For (iii) $\Leftrightarrow$ (iv), $n^{1/2}(\widehat{p}_{n}-p)=O_{P^{\infty}}(1)$ makes $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$ equivalent to $n^{1/2}\|q_{n}-\widehat{p}_{n}\|_{2}=O_{P^{\infty}}(1)$. Writing $u_{i}=1-\min_{x}K_{i}(x,x)\in[0,1]$ for row-stochastic $K_{i}$, we have $u_{i}^{2}\leq\|K_{i}-I\|_{F}^{2}\leq 2du_{i}^{2}\leq 2du_{i}$, so $(n^{-1}\sum_{i<n}u_{i})^{2}\leq n^{-1}\sum_{i<n}\|K_{i}-I\|_{F}^{2}\leq 2d\,n^{-1}\sum_{i<n}u_{i}$, equating the two Cesàro conditions.

Finally, assume (iii) and put $S_{j}=\sum_{i<j}(K_{i}-I)^{T}e_{X_{i+1}}=(a+j)(q_{j}-\widehat{p}_{j})+a(\widehat{p}_{j}-q_{0})$, so $j^{-1/2}\|S_{j}\|_{2}=O_{P^{\infty}}(1)$ as $j\to\infty$. Fix $\delta\in(0,1)$ and set $k=\lfloor\delta n\rfloor$. Over $[k,n)$, the martingale sum $n^{-1/2}\sum_{i=k}^{n-1}(K_{i}-I)^{T}(e_{X_{i+1}}-p)$ has conditional second-moment sum bounded by $n^{-1}\sum_{i<n}\|K_{i}-I\|_{F}^{2}\leq 2d$, which tends to zero in $P^{\infty}$-probability and hence in $L^{1}(P^{\infty})$, while invariance $K_{i}^{T}q_{i}=q_{i}$ and Cauchy–Schwarz bound the predictable drift norm by

$$
\Bigl{\|}n^{-1/2}\sum_{i=k}^{n-1}(K_{i}-I)^{T}(p-q_{i})\Bigr{\|}_{2}\leq\left(\frac{1}{n}\sum_{i=0}^{n-1}\|K_{i}-I\|_{F}^{2}\right)^{1/2}\left(\sum_{i=k}^{n-1}\|q_{i}-p\|_{2}^{2}\right)^{1/2}.
$$

For $n$ large enough that $k\geq 1$ and $n/k\leq 2/\delta$, the conditional $L^{2}$ window bound from the proof of [Lemma B.1](#A2.Thmtheorem1) applied under $P^{\infty}$ from $m=k$ to $N^{\prime}=n$ gives

$$
E_{P}\!\left(\sum_{i=k}^{n-1}\|q_{i}-p\|_{2}^{2}\Bigm{|}\mathcal{F}_{k}\right)\leq\frac{n-k}{k}\left(\frac{n}{k}\right)^{1+2d}\bigl{(}k\|q_{k}-p\|_{2}^{2}+1\bigr{)}\leq\left(\frac{2}{\delta}\right)^{2+2d}\bigl{(}k\|q_{k}-p\|_{2}^{2}+1\bigr{)}.
$$

Because $k\|q_{k}-p\|_{2}^{2}=O_{P^{\infty}}(1)$, conditional Markov’s inequality on $\{k\|q_{k}-p\|_{2}^{2}\leq L\}$ gives $\sum_{i=k}^{n-1}\|q_{i}-p\|_{2}^{2}=O_{P^{\infty}}(1)$ at each fixed $\delta\in(0,1)$, so $n^{-1/2}\|S_{n}-S_{k}\|_{2}\to 0$ in $P^{\infty}$-probability. Since $n^{-1/2}\|S_{k}\|_{2}\leq\delta^{1/2}(k^{-1/2}\|S_{k}\|_{2})$, sending $n\to\infty$ and then $\delta\downarrow 0$ gives $n^{-1/2}\|S_{n}\|_{2}\to 0$ and hence $n^{1/2}\|q_{n}-\widehat{p}_{n}\|_{2}\to 0$ in $P^{\infty}$-probability, proving (iii) $\Rightarrow$ (ii).

For part (c), apply the same argument to the scalar feature $f$, with $B=\max_{x}|f(x)|$ and $Q_{n}\Phi-\mathbb{P}_{n}\Phi=f^{T}(q_{n}-\widehat{p}_{n})$. Window contiguity again follows from $n^{1/2}\|q_{n}-p\|_{2}=O_{P^{\infty}}(1)$, which also gives $C_{f}(q_{n})\to f^{T}\Sigma_{0}f$ in $P^{\infty}$-probability. [Lemma B.2](#A2.Thmtheorem2) shows that the weighted future covariance deficit of $f$ tends to zero in $P^{\infty}$-probability, and ([A.14](#A1.E14)) gives the conditional limit $N(0,f^{T}\Sigma_{0}f)$ for $n^{1/2}f^{T}(q_{\infty}-q_{n})$ in quadratic Wasserstein distance. The limit has a continuous, strictly increasing distribution function, so the scaled conditional quantiles of $f^{T}q_{\infty}$ at levels $\alpha/2$ and $1-\alpha/2$ converge in $P^{\infty}$-probability to the corresponding normal quantiles. Since $n^{1/2}f^{T}(q_{n}-p)=n^{1/2}f^{T}(\widehat{p}_{n}-p)+o_{P^{\infty}}(1)\Rightarrow N(0,f^{T}\Sigma_{0}f)$, Slutsky’s theorem gives equal-tailed coverage $1-\alpha$. ∎

##### The role of window contiguity

[Lemma B.2](#A2.Thmtheorem2) shows, on any standard Borel space and for any bounded feature, that empirical centering in $P^{\infty}$-probability forces $\Omega_{n}\to 0$ in $P^{\infty}$-probability whenever window contiguity holds at every $\kappa>1$. The finite interior enters Theorem 4.1 of the main paper by supplying this contiguity from $n^{1/2}$-tightness of the full forecast vector; the Frobenius conclusion also uses the reverse direction of [Lemma B.1](#A2.Thmtheorem1) and the coordinate lower bound. The boundary trigger in [Section B.2](#A2.SS2) breaks contiguity through a state of zero external probability. In part (c), tightness of the full vector likewise cannot be replaced by centering of the contrast alone, even at $p\in\Delta_{d}^{\circ}$.

##### Contrast centering without full-vector tightness

On $E=\{1,2,3\}$, fix $q_{0}\in\Delta_{3}^{\circ}$, put $\pi_{0}=q_{0}(2)/\{q_{0}(2)+q_{0}(3)\}$, and let $K^{\mathrm{b}}$ fix state $1$ and redraw states $2$ and $3$ from $\pi_{0}\delta_{2}+(1-\pi_{0})\delta_{3}$. Fix integers $n_{1}\geq 3$ and $n_{k+1}=n_{k}^{3}$ ($k\geq 1$), with $L_{k}=\lceil n_{k}^{3/4}\rceil$, $T_{k}=n_{k}+L_{k}$, and $U_{k}=T_{k}+n_{k}^{2}<n_{k+1}$ so the windows $[n_{k},U_{k})$ are disjoint. Let $\mathcal{E}_{k}\in\mathcal{F}_{T_{k}}$ be the event that at least one test observation among $X_{n_{k}+1},\ldots,X_{T_{k}}$ falls in $\{2,3\}$ and the fraction of those $\{2,3\}$-observations equal to $2$ lies within $n_{k}^{-1/4}$ of $\pi_{0}$. Apply complete refresh $K_{i}(x,\cdot)=Q_{i}$ for $T_{k}\leq i<U_{k}$ on $\mathcal{E}_{k}$, and apply $K^{\mathrm{b}}$ at all other steps. Both kernels preserve $q_{i}(2)/\{q_{i}(2)+q_{i}(3)\}=\pi_{0}$, so exact invariance $Q_{i}K_{i}=Q_{i}$ holds on every history. Let $p\in\Delta_{3}^{\circ}$ satisfy $p(2)/\{p(2)+p(3)\}\neq\pi_{0}$, and take $f=1_{\{1\}}$.

Under $P^{\infty}$, a binomial number of the $L_{k}$ test observations, with success probability $1-p(1)>0$, falls in $\{2,3\}$, and each such draw equals $2$ independently with probability $p(2)/\{p(2)+p(3)\}\neq\pi_{0}$. By Hoeffding’s inequality, $P^{\infty}(\mathcal{E}_{k})\leq C\exp(-cL_{k})$ for all large $k$, so the total external refresh count $F^{\prime}=\sum_{k=1}^{\infty}n_{k}^{2}1_{\mathcal{E}_{k}}$ satisfies $E_{P}(F^{\prime 2})<\infty$. Because $K^{\mathrm{b}}f=f$, Equation (3.8) of the main paper gives $|f^{T}(q_{n}-\widehat{p}_{n})|\leq(a+F^{\prime})/(a+n)$, whence $nE_{P}|f^{T}(q_{n}-\widehat{p}_{n})|^{2}\to 0$, $f^{T}q_{n}\to p(1)$ $P^{\infty}$-almost surely, and $n^{1/2}f^{T}(q_{n}-p)\Rightarrow N[0,p(1)\{1-p(1)\}]$. Full-vector tightness fails because $q_{n}(2)\to\{1-p(1)\}\pi_{0}\neq p(2)$ almost surely.

Under continuation $\mathsf{P}_{n_{k}}^{*}$ from an observed path along which $f^{T}q_{n}\to p(1)$, $|q_{i}(1)-q_{n_{k}}(1)|\leq L_{k}/(a+n_{k})\to 0$ across $n_{k}\leq i<T_{k}$, so each test draw enters $\{2,3\}$ with conditional probability at least $\{1-p(1)\}/2$ for all large $k$ and then equals $2$ with conditional probability $\pi_{0}$; Hoeffding’s inequality gives $\mathsf{P}_{n_{k}}^{*}(\mathcal{E}_{k}^{c})\to 0$. By martingale orthogonality at $T_{k}$, $q_{U_{k}}=q_{T_{k}}$ on $\mathcal{E}_{k}$, and the variance ceiling $\mathsf{E}_{j}^{*}|f^{T}(q_{\infty}-q_{j})|^{2}\leq(a+j+1)^{-1}$ from Equation (3.4) of the main paper,

$$
n_{k}\mathsf{E}_{n_{k}}^{*}\bigl{|}f^{T}(q_{\infty}-q_{n_{k}})\bigr{|}^{2}\leq\frac{n_{k}L_{k}}{(a+n_{k})^{2}}+\frac{n_{k}}{a+U_{k}+1}+\frac{n_{k}}{a+T_{k}+1}\mathsf{P}_{n_{k}}^{*}(\mathcal{E}_{k}^{c})\longrightarrow 0.
$$

Hence $v_{k}:=\mathsf{E}_{n_{k}}^{*}|f^{T}(q_{\infty}-q_{n_{k}})|^{2}=o(n_{k}^{-1})$ $P^{\infty}$-almost surely. By the exact covariance-loss identity Equation (3.4) of the main paper,

$$
\Omega_{n_{k}}(f)=\frac{n_{k}\,q_{n_{k}}(1)\{1-q_{n_{k}}(1)\}}{a+n_{k}+1}-n_{k}v_{k}\longrightarrow p(1)\{1-p(1)\}>0
$$

$P^{\infty}$-almost surely. Equivalently, the scaled centered continuation law $\mathcal{L}_{n_{k}}^{*}\{n_{k}^{1/2}f^{T}(q_{\infty}-q_{n_{k}})\}$ collapses to $\delta_{0}$ in $\mathsf{W}_{2}$, so its $\mathsf{W}_{2}$ distance to $N[0,p(1)\{1-p(1)\}]$ converges $P^{\infty}$-almost surely to $[p(1)\{1-p(1)\}]^{1/2}>0$. Chebyshev’s inequality places the equal-tailed continuation interval for $f^{T}p$ inside $f^{T}q_{n_{k}}\pm(4v_{k}/\alpha)^{1/2}$, driving coverage to zero along $n_{k}$ by the continuous nondegenerate sampling limit and defeating all three conclusions of part (c) of Theorem 4.1 of the main paper despite $p\in\Delta_{3}^{\circ}$ and mean-square centering of $f$.

The next proposition shows that the $n^{1/2}$-tightness requirement in parts (b)(iii) and (b)(iv) of Theorem 4.1 of the main paper is likewise indispensable even on a binary interior simplex.

<a id="A2.Thmtheorem3"></a>

**Proposition B.3 .**

*On $E=\{1,2\}$ with $p=q_{0}=(1/2,1/2)^{T}$ and $a>0$, put $N_{0}=1$ and $N_{k}=2^{16k4^{k}}$ ($k\geq 1$). For each $k\geq 1$, let $J_{k}=1+\{\sum_{m=1}^{k}2^{m-1}1_{\{X_{m}=1\}}\bmod k\}\in\{1,\ldots,k\}$, $r_{k}=k4^{J_{k}}$, and $[A_{k},B_{k})=[N_{k}2^{-3r_{k}},N_{k}2^{-r_{k}})$, and update Equation (2.1) of the main paper with $K_{i}(x,\cdot)=Q_{i}$ whenever $i\in[A_{k},B_{k})$ for some $k\geq 1$ and $K_{i}=I$ otherwise. Then $(K_{i})_{i\geq 0}$ is a predictable invariant strategy satisfying $P^{\infty}\{K_{i}\neq I\}\to 0$, $E_{P}[n^{-1}\sum_{i<n}\{1-\min_{x}K_{i}(x,x)\}]\to 0$, $q_{n}\to p$ in $P^{\infty}$-probability, and $\Omega_{N_{k}}\to 0$ pathwise, yet for every $\alpha\in(0,1)$, $P^{\infty}(p\in B_{N_{k},\alpha})\to 0$ and $P^{\infty}\{p_{1}\in I_{N_{k},\alpha}(e_{1})\}\to 0$ as $k\to\infty$.*

**Proof.**

For every $k\geq 1$ and $j\in\{1,\ldots,k\}$, $3k4^{j}\leq 3k4^{k}<16k4^{k}-16(k-1)4^{k-1}$, so $A_{k}>\max(k,N_{k-1})$ and $J_{k}$ is $\mathcal{F}_{k}$-measurable and hence $\mathcal{F}_{i}$-measurable for all $i\geq A_{k}$, making $(K_{i})_{i\geq 0}$ predictable and $Q_{i}$-invariant on every history. Moreover, for $1\leq j<j^{\prime}\leq k$, $3k4^{j}<k4^{j^{\prime}}$, so the $k$ candidate intervals $[N_{k}2^{-3k4^{j}},N_{k}2^{-k4^{j}})$ are pairwise disjoint. Under $P^{\infty}$, $\sum_{m=1}^{k}2^{m-1}1_{\{X_{m}=1\}}$ is uniform on $\{0,\ldots,2^{k}-1\}$, so $\max_{1\leq j\leq k}P^{\infty}(J_{k}=j)\leq 2^{-k}\lceil 2^{k}/k\rceil\leq 2/k$. Disjointness implies $P^{\infty}(u_{i}=1)\leq 2/k$ for all $N_{k-1}\leq i<N_{k}$ (where $u_{i}=1_{\{K_{i}\neq I\}}$ and $0\leq 1-\min_{x}K_{i}(x,x)\leq u_{i}$), whence $P^{\infty}(u_{i}=1)\to 0$, $E_{P}(n^{-1}\sum_{i<n}u_{i})\to 0$, and $\operatorname{TV}(q_{n},\widehat{p}_{n})\leq(a+\sum_{i<n}u_{i})/(a+n)\to 0$ in $P^{\infty}$-probability. Because $A_{k+1}/N_{k}\to\infty$, we also have $\Omega_{N_{k}}\leq N_{k}/(a+A_{k+1}+1)\to 0$ on every history.

Write $q_{i}$ for $q_{i}(1)$ and $Y_{m}=1_{\{X_{m}=1\}}-1/2$. Since updates on $[N_{k-1},A_{k})$ and $[B_{k},N_{k})$ are identity steps while $q_{B_{k}}=q_{A_{k}}$,

$$
(a+N_{k})\bigl{(}q_{N_{k}}-1/2\bigr{)}=\frac{a+B_{k}}{a+A_{k}}\left\{(a+N_{k-1})\bigl{(}q_{N_{k-1}}-1/2\bigr{)}+\sum_{m=N_{k-1}+1}^{A_{k}}Y_{m}\right\}+\sum_{m=B_{k}+1}^{N_{k}}Y_{m}.
$$

Condition on the $\sigma$-field $\mathcal{G}_{k}$ generated by $(X_{m})_{1\leq m\leq N_{k-1}}$ and $(X_{m})_{B_{k}<m\leq N_{k}}$, which fixes $J_{k}$, $A_{k}$, and $B_{k}$ ($k\geq 2$, so $N_{k-1}\geq k$ and $A_{k}-N_{k-1}\geq A_{k}/2$). Conditionally, $\sum_{m=N_{k-1}+1}^{A_{k}}Y_{m}$ is a shifted $\operatorname{Binomial}(A_{k}-N_{k-1},1/2)$ whose point masses are bounded by $CA_{k}^{-1/2}$, while the event $\{N_{k}^{1/2}|q_{N_{k}}-1/2|\leq R\}$ restricts that sum to an interval of length $2R\{(a+N_{k})/N_{k}^{1/2}\}\{(a+A_{k})/(a+B_{k})\}\leq C^{\prime}_{R}N_{k}^{1/2}A_{k}/B_{k}$. Hence, for every $R<\infty$,

$$
P^{\infty}\bigl{(}N_{k}^{1/2}|q_{N_{k}}-1/2|\leq R\mid\mathcal{G}_{k}\bigr{)}\leq C^{\prime\prime}_{R}\bigl{(}A_{k}^{-1/2}+N_{k}^{1/2}A_{k}^{1/2}/B_{k}\bigr{)}=C^{\prime\prime}_{R}\bigl{(}A_{k}^{-1/2}+2^{-r_{k}/2}\bigr{)}\longrightarrow
0
$$

uniformly in $J_{k}$ as $k\to\infty$, so the unconditional probability also tends to zero. Meanwhile, Equation (3.4) of the main paper bounds $\operatorname{Var}_{N_{k}}^{*}(q_{\infty})\leq\{4(a+N_{k}+1)\}^{-1}$ on every history, so Chebyshev’s inequality bounds $N_{k}^{1/2}R_{N_{k},\alpha}$ and the $N_{k}^{1/2}$-scaled distances of both endpoints of $I_{N_{k},\alpha}(e_{1})$ from $q_{N_{k}}$ by deterministic constants $R_{\alpha}<\infty$, sending both $P^{\infty}(p\in B_{N_{k},\alpha})$ and $P^{\infty}\{p_{1}\in I_{N_{k},\alpha}(e_{1})\}$ to zero. ∎

<a id="A2.SS2"></a>

### B.2 The trigger clock and stopped continuation law

We first prove a general null-trigger mixture proposition on any standard Borel space and then deduce Proposition 4.3 of the main paper and the accompanying deficit and variance assertions of main paper, Section 4.2, together with a supplementary Hellinger consistency estimate.

<a id="A2.Thmtheorem4"></a>

**Proposition B.4 .**

*Let $E$ be a standard Borel space, fix $a>0$, an initial opinion $Q_{0}$, an integer $k\geq 1$, and a Borel set $A\subseteq E$ with $0<Q_{0}(A)<1$, put $\eta=aQ_{0}(A)>0$, and update Equation (2.1) of the main paper with $K_{i}=I$ while $\sum_{m=1}^{i}1_{A}(X_{m})<k$ and $K_{i}(x,\cdot)=Q_{i}$ once $\sum_{m=1}^{i}1_{A}(X_{m})\geq k$. Let $P$ be any distribution on $E$ with $P(A)=0$, and let $\Phi:E\to\mathcal{H}$ satisfy $\sup_{x}\|\Phi(x)\|\leq B<\infty$. Along $P^{\infty}$-almost every observed sequence,*

<a id="A2.E5"></a>

$$
\mathsf{W}_{2,\mathcal{H}}\!\left\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}\bigl{(}V_{k,\eta}^{1/2}G\bigr{)}\right\}\longrightarrow 0,\qquad\Omega_{n}\longrightarrow\frac{\eta}{k+\eta}\operatorname{tr}C_{\Phi}(P),
\tag{B.5}
$$

*where $V_{k,\eta}\sim\operatorname{Beta}(k,\eta)$ and $G\sim N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ are independent. For every $\alpha\in(0,1)$, $P^{\infty}(P\Phi\in B_{n,\alpha})\to\Pr(\|G\|\leq q_{k,\eta,\alpha})<1-\alpha$ whenever $C_{\Phi}(P)\neq 0$ (with $q_{k,\eta,\alpha}$ the $(1-\alpha)$-quantile of $V_{k,\eta}^{1/2}\|G\|$), and $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 2\Phi_{\mathrm{N}}(c_{k,\eta,\alpha})-1<1-\alpha$ whenever $\sigma_{\ell}^{2}=\langle\ell,C_{\Phi}(P)\ell\rangle>0$ (where $\Pr(V_{k,\eta}^{1/2}Z\leq c_{k,\eta,\alpha})=1-\alpha/2$ for $Z\sim N(0,1)$ independent of $V_{k,\eta}$).*

**Proof.**

Both $I$ and $Q_{i}$ preserve $Q_{i}$, and $\{\sum_{m=1}^{i}1_{A}(X_{m})\geq k\}\in\mathcal{F}_{i}$, defining an invariant harmonic strategy on every history. Under $P^{\infty}$ with $P(A)=0$, $A$ never occurs externally almost surely; on every $A$-free prefix $x_{1:n}$, $Q_{n}=(aQ_{0}+n\mathbb{P}_{n})/(a+n)$, $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\leq 2aBn^{1/2}/(a+n)\to 0$, and along $P^{\infty}$-almost every history, $\|C_{\Phi}(R_{n,0})-C_{\Phi}(P)\|_{1}\to 0$ and $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ by the Bochner strong law on $\Phi$ and $\Phi\otimes\Phi$, where $R_{n,0}:=Q_{n}(\cdot\mid A^{c})=\{aQ_{0}(\cdot\cap A^{c})+n\mathbb{P}_{n}\}/s_{n}$ and $s_{n}=a+n-\eta$.

Fix any deterministic sequence of $A$-free prefixes with $\|C_{\Phi}(R_{n,0})-C_{\Phi}(P)\|_{1}\to 0$. Under continuation $\mathsf{P}_{n}^{*}$, before the $k$-th hit of $A$ the updates are identity steps from $(a+n)Q_{n}=\eta Q_{0}(\cdot\mid A)+s_{n}R_{n,0}$. In the gamma representation (Ferguson, [1973](#bib.bib25), Section 2), the two independent group totals are independent of the proportions within the groups. Applied on finite refinements of $\{A,A^{c}\}$, this gives the following construction up to the $k$-th hit of $A$. Draw $D_{n}\sim\operatorname{Beta}(\eta,s_{n})$, an independent Pólya urn $(R_{n,j})_{j\geq 0}$ on $A^{c}$ of initial mass $s_{n}$ and base $R_{n,0}$, a separate independent Pólya urn on $A$ with mass $\eta$ and base $Q_{0}(\cdot\mid A)$, and conditionally independent $\operatorname{Bernoulli}(D_{n})$ indicators selecting the urn for each draw. Thus conditional on $D_{n}$, the total number $J_{n}$ of $A^{c}$-draws before the $k$-th hit of $A$ is a sum of $k$ independent $\operatorname{Geometric}(D_{n})$ failure counts on $\mathbb{N}_{0}$, and $J_{n}$ is independent of the entire sequence $(R_{n,j})_{j\geq 0}$. When $k=1$, the hazard after $j$ misses is directly $\eta/(s_{n}+\eta+j)$, giving $\mathsf{P}_{n}^{*}(J_{n}\geq\lfloor s_{n}x\rfloor)=\prod_{j<\lfloor s_{n}x\rfloor}\{1-\eta/(s_{n}+\eta+j)\}\to(1+x)^{-\eta}$ for $x\geq 0$. More generally, for any $k\geq 1$, $s_{n}D_{n}\Rightarrow\Gamma_{\eta}\sim\operatorname{Gamma}(\eta,1)$, and for fixed $t>0$, $\mathsf{E}_{n}^{*}\{\exp(-tJ_{n}/s_{n})\mid D_{n}\}=[D_{n}/\{1-(1-D_{n})e^{-t/s_{n}}\}]^{k}\Rightarrow\{\Gamma_{\eta}/(\Gamma_{\eta}+t)\}^{k}=E\{\exp(-t\Gamma_{k}/\Gamma_{\eta})\mid\Gamma_{\eta}\}$ with independent $\Gamma_{k}\sim\operatorname{Gamma}(k,1)$, so convergence of expectations of these bounded transforms gives $J_{n}/s_{n}\Rightarrow\Gamma_{k}/\Gamma_{\eta}$ and $J_{n}/(s_{n}+J_{n})\Rightarrow\Gamma_{k}/(\Gamma_{k}+\Gamma_{\eta})=:V_{k,\eta}\sim\operatorname{Beta}(k,\eta)$.

At stopping step $\tau_{n}=n+J_{n}+k$, $(a+\tau_{n})Q_{\tau_{n}}=(s_{n}+J_{n})R_{n,J_{n}}+(\eta+k)\widetilde{\nu}_{n}$ for a probability measure $\widetilde{\nu}_{n}$ on $A$, so $\Theta_{\infty}=Q_{\tau_{n}}\Phi$ satisfies $\sup_{J_{n}\geq 0}n^{1/2}\|(\Theta_{\infty}-Q_{n}\Phi)-(R_{n,J_{n}}-R_{n,0})\Phi\|\leq 2B(2\eta+k)n^{1/2}/s_{n}\to 0$. For any deterministic integer sequence $j_{n}\geq 0$ with $j_{n}/(s_{n}+j_{n})\to v\in(0,1)$, applying ([A.24](#A1.E24)) to the identity urn $(R_{n,j})_{j\geq 0}$ started at mass $s_{n}\sim n$ and horizon $s_{n}+j_{n}\sim s_{n}/(1-v)$ gives $d_{\mathrm{BL},\mathcal{H}}[\mathcal{L}\{n^{1/2}(R_{n,j_{n}}-R_{n,0})\Phi\},\mathcal{L}(v^{1/2}G)]\to 0$. By compactness of $[\varepsilon,1-\varepsilon]$ ($\varepsilon\in(0,1/2)$), this convergence is uniform over $j$ with $j/(s_{n}+j)\in[\varepsilon,1-\varepsilon]$; conditioning on the independent clock $J_{n}$, letting $n\to\infty$, and sending $\varepsilon\downarrow 0$ via $\Pr(V_{k,\eta}\in(0,1))=1$ give $\mathcal{L}_{n}^{*}(Z_{n})\Rightarrow\mathcal{L}(V_{k,\eta}^{1/2}G)$. The uniform fourth-moment bound ([A.18](#A1.E18)) upgrades weak convergence to $\mathsf{W}_{2,\mathcal{H}}$, and taking second moments in Equation (3.4) of the main paper with $E(V_{k,\eta})=k/(k+\eta)$ gives $\Omega_{n}\to\{\eta/(k+\eta)\}\operatorname{tr}C_{\Phi}(P)$. Finally, because $0<V_{k,\eta}<1$ almost surely and $\|G\|$ ($C_{\Phi}(P)\neq 0$) and $|Z|$ have strictly increasing continuous distribution functions on $[0,\infty)$ ([Lemma A.3](#A1.Thmtheorem3)), $\Pr(V_{k,\eta}^{1/2}\|G\|\leq r)>\Pr(\|G\|\leq r)$ and $\Pr(|V_{k,\eta}^{1/2}Z|\leq r)>\Pr(|Z|\leq r)$ for every $r>0$, forcing $q_{k,\eta,\alpha}$ and $c_{k,\eta,\alpha}$ strictly below the corresponding quantiles of $\|G\|$ and $|Z|$ and proving strict undercoverage via $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow G$ and Slutsky’s theorem. ∎

**Proof of Proposition 4.3 of the main paper.**

Take $E=\{1,2,3\}$, $A=\{3\}$, $k=1$, $q_{0}\in\Delta_{3}^{\circ}$ with $\eta=aq_{0}(3)>0$, $p=(1/2,1/2,0)^{T}$, and $f=(1,-1,0)^{T}$, so $Pf=0$ and $\operatorname{Var}_{P}(f)=1$. Along $P^{\infty}$-almost every history, state $3$ never occurs, $q_{n}=(aq_{0}+n\widehat{p}_{n})/(a+n)$, $nE_{P}\|q_{n}-\widehat{p}_{n}\|_{2}^{2}=a^{2}E_{P}\|q_{0}-\widehat{p}_{n}\|_{2}^{2}\cdot n/(a+n)^{2}\to 0$, and $h^{2}(p,q_{n})\leq\{q_{n}(1)-1/2\}^{2}+\{q_{n}(2)-1/2\}^{2}+q_{n}(3)/2$ with $q_{n}(3)=\eta/(a+n)$ gives $E_{P}h^{4}(p,q_{n})\leq C(n+1)^{-2}$ and $\sum_{n=0}^{\infty}P^{\infty}\{h(p,q_{n})>\varepsilon\}\leq\sum_{n=0}^{\infty}\min\{1,C\varepsilon^{-4}(n+1)^{-2}\}\leq C^{\prime}\varepsilon^{-2}$. By contrast, if $p(3)>0$, state $3$ first appears at a finite step $\tau<\infty$ $P^{\infty}$-almost surely, freezing $q_{n}=q_{\tau}$ for all $n\geq\tau$; if $p(3)=1$, $q_{1}(3)<1$ because $q_{0}\in\Delta_{3}^{\circ}$, while if $0<p(3)<1$, $q_{\tau}(3)=(\eta+1)/(a+\tau)$ takes distinct values on $\{\tau=1\}$ and $\{\tau=2\}$ with positive $P^{\infty}$-probability, so $q_{n}$ is inconsistent for $p$.

Under $p=(1/2,1/2,0)^{T}$, [Proposition B.4](#A2.Thmtheorem4) with $k=1$ gives $\tau_{n}=n+J_{n}+1$, Equation (4.1) of the main paper ($\mathsf{P}_{n}^{*}(\tau_{n}/n>t)=\mathsf{P}_{n}^{*}\{J_{n}\geq\lfloor n(t-1)\rfloor\}\to t^{-\eta}$ for $t\geq 1$), Equations (4.2)–(4.3) of the main paper, and Equations (4.4)–(4.6) of the main paper, with $E(V_{\eta}^{1/2}Z)^{2}=(1+\eta)^{-1}$ and $E(V_{\eta}^{1/2}Z)^{4}=E(V_{\eta}^{2})E(Z^{4})=6/\{(1+\eta)(2+\eta)\}>3/(1+\eta)^{2}$. ∎

<a id="A2.SS3"></a>

### B.3 Diffuse repeat triggers, countable identity noncontiguity, and countable full-support collapse

We now establish the three infinite-space comparisons summarized in Remark 4.2 of the main paper.

<a id="A2.Thmtheorem5"></a>

**Proposition B.5 .**

*Let $E$ be a Polish space, let $P=Q_{0}$ be a diffuse Borel probability measure on $E$, fix $a>0$, and define $\tau(x_{1},x_{2},\ldots)=\inf\{m\geq 2:x_{m}\in\{x_{1},\ldots,x_{m-1}\}\}$ ($\inf\varnothing=\infty$). Update Equation (2.1) of the main paper by $K_{i}=I$ when $\tau(x_{1:i})>i$ and $K_{i}(x,\cdot)=Q_{i}$ when $\tau(x_{1:i})\leq i$. Then $Q_{i}K_{i}=Q_{i}$ on every history, window contiguity fails at every $\kappa>1$, and for every Borel map $\Phi:E\to\mathcal{H}$ with $\sup_{x}\|\Phi(x)\|\leq B<\infty$, $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ $P^{\infty}$-almost surely, yet for every $\alpha\in(0,1)$,*

$$
\displaystyle P^{\infty}(P\Phi\in B_{n,\alpha})\longrightarrow 0\quad\text{whenever }C_{\Phi}(P)\neq 0,
$$

$$
\displaystyle P^{\infty}\bigl{\{}\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\bigr{\}}\longrightarrow 0\quad\text{whenever }\langle\ell,C_{\Phi}(P)\ell\rangle>0.
$$

**Proof.**

Because the diagonal of $E\times E$ is closed, $\{x_{1:i}\in E^{i}:\tau(x_{1:i})\leq i\}$ is Borel for every $i\geq 0$, and both $I$ and $Q_{i}$ preserve $Q_{i}$, defining a measurable invariant harmonic rule on every history. Since $P$ is diffuse, $P^{\infty}(\tau<\infty)=0$: along $P^{\infty}$-almost every trajectory, all observations are pairwise distinct, $Q_{n}=(aQ_{0}+n\mathbb{P}_{n})/(a+n)$ coincides with the Pólya–Dirichlet forecast, $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\leq 2aBn^{1/2}/(a+n)\to 0$, and $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$. For the event $A_{n}=\{X_{n+1}\in\{X_{1},\ldots,X_{n}\}\}\in\mathcal{F}_{\lfloor\kappa n\rfloor}$ ($\kappa>1$), diffuseness gives $P^{\infty}(A_{n})=0$. From any prefix $h=x_{1:n}$ with pairwise distinct coordinates, however, $Q_{n}(h)=(aQ_{0}+n\mathbb{P}_{n})/(a+n)$ assigns mass $n/(a+n)$ to $\{x_{1},\ldots,x_{n}\}$, so $\mathsf{P}_{n,h}^{*}(A_{n})=n/(a+n)\to 1$ and $\mathsf{H}_{n}(A_{n})=n/(a+n)\to 1$, refuting window contiguity.

On $A_{n}$ from such a distinct prefix $h$, step $n$ still has $\tau(h)>n$ and applies $K_{n}=I$, whereas every step $i\geq n+1$ has $\tau(h,X_{n+1:i})=n+1\leq i$ and applies $K_{i}(x,\cdot)=Q_{i}$, freezing $Q_{i}=Q_{n+1}$ for all $i\geq n+1$. Thus $\Theta_{\infty}=Q_{n+1}\Phi$ $\mathsf{P}_{n,h}^{*}$-almost surely on $A_{n}$, with $\|\Theta_{\infty}-Q_{n}\Phi\|=\|\Phi(X_{n+1})-Q_{n}\Phi\|/(a+n+1)\leq 2B/(a+n+1)$. Fix $\alpha\in(0,1)$ and take $n$ large enough that $a/(a+n)<\alpha/2$ (hence $n/(a+n)>1-\alpha/2>1-\alpha$). Then $\mathsf{P}_{n,h}^{*}\{\|\Theta_{\infty}-Q_{n}\Phi\|\leq 2B/(a+n+1)\}\geq\mathsf{P}_{n,h}^{*}(A_{n})>1-\alpha$, so $R_{n,\alpha}\leq 2B/(a+n+1)$. Similarly, for $\ell\in\mathcal{H}$ and $\varepsilon_{n}=2\|\ell\|B/(a+n+1)$, $\mathsf{P}_{n,h}^{*}\{\langle\ell,\Theta_{\infty}\rangle\leq\langle\ell,Q_{n}\Phi\rangle+\varepsilon_{n}\}\geq n/(a+n)>1-\alpha/2$ and $\mathsf{P}_{n,h}^{*}\{\langle\ell,\Theta_{\infty}\rangle<\langle\ell,Q_{n}\Phi\rangle-\varepsilon_{n}\}\leq a/(a+n)<\alpha/2$, trapping $I_{n,\alpha}(\ell)\subseteq[\langle\ell,Q_{n}\Phi\rangle-\varepsilon_{n},\langle\ell,Q_{n}\Phi\rangle+\varepsilon_{n}]$. Because $n^{1/2}R_{n,\alpha}\to 0$ and $n^{1/2}\varepsilon_{n}\to 0$ $P^{\infty}$-almost surely while $\|G\|$ ($C_{\Phi}(P)\neq 0$) and $\langle\ell,G\rangle$ ($\langle\ell,C_{\Phi}(P)\ell\rangle>0$) for $G\sim N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$ have atomless distributions at zero ([Lemma A.3](#A1.Thmtheorem3)), both external coverage probabilities converge to zero. ∎

<a id="A2.Thmtheorem6"></a>

**Proposition B.6 .**

*Let $E=\mathbb{N}_{0}$, let $P$ be any probability measure on $\mathbb{N}_{0}$ with infinite support, let $Q_{0}$ be any probability measure on $\mathbb{N}_{0}$ (including $Q_{0}=P$), fix $a>0$, and run the identity rule $K_{i}(x,\cdot)=\delta_{x}$ ($i\geq 0$). Then there exist events $A_{n}\in\mathcal{F}_{2n}$ such that $P^{\infty}(A_{n})\to 0$ and $\mathsf{H}_{n}(A_{n})\to 1$, so window contiguity fails at $\kappa=2$; nevertheless, for every Borel map $\Phi:\mathbb{N}_{0}\to\mathcal{H}$ with $\sup_{x}\|\Phi(x)\|<\infty$ (including $\Phi(x)=e_{x}\in\ell^{2}(\mathbb{N}_{0})$) and every $\alpha\in(0,1)$, $P^{\infty}(P\Phi\in B_{n,\alpha})\to 1-\alpha$ whenever $C_{\Phi}(P)\neq 0$ and $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 1-\alpha$ whenever $\langle\ell,C_{\Phi}(P)\ell\rangle>0$.*

**Proof.**

Enumerate $\operatorname{supp}(P)=\{x_{0},x_{1},\ldots\}$ in increasing order. For each integer $J\geq 1$, partition $\mathbb{N}_{0}$ into $\mathcal{B}^{(J)}=(B^{(J)}_{0},\ldots,B^{(J)}_{J})$ by setting $B^{(J)}_{j}=\{x_{j}\}$ for $0\leq j\leq J-1$ and $B^{(J)}_{J}=\mathbb{N}_{0}\setminus\{x_{0},\ldots,x_{J-1}\}$, so $p^{(J)}_{j}:=P(B^{(J)}_{j})>0$ for every $0\leq j\leq J$. Fix $J\geq 1$, suppress the superscript $(J)$ on $B_{j}$ and $p=(p_{0},\ldots,p_{J})^{T}\in\Delta_{J+1}^{\circ}$, write $\widehat{p}_{n}$, $r_{n}$, and $q_{0,\mathcal{B}}$ for the $(J+1)$-dimensional cell-frequency vectors of $X_{1:n}$, $X_{n+1:2n}$, and $Q_{0}$ on $\mathcal{B}^{(J)}$, and define the window Pearson statistic

$$
T_{n,J}=n\sum_{j=0}^{J}\frac{(r_{n,j}-p_{j})^{2}}{p_{j}}.
$$

Under $P^{\infty}$, $X_{n+1:2n}\sim P^{\otimes n}$ gives $T_{n,J}\Rightarrow\chi_{J}^{2}$ as $n\to\infty$. Under $\mathsf{H}_{n}$, finite-partition aggregation of $\operatorname{DP}(aQ_{0}+n\mathbb{P}_{n})$ generates the cell counts $nr_{n}$ of $X_{n+1:2n}$ given $X_{1:n}$ by drawing $W_{n}\mid X_{1:n}\sim\operatorname{Dirichlet}(aq_{0,\mathcal{B}}+n\widehat{p}_{n})$ and then sampling $nr_{n}\mid(X_{1:n},W_{n})\sim\operatorname{Multinomial}(n,W_{n})$. Putting $q_{n,\mathcal{B}}=(aq_{0,\mathcal{B}}+n\widehat{p}_{n})/(a+n)$, we have $n^{1/2}\|q_{n,\mathcal{B}}-\widehat{p}_{n}\|_{2}\leq 2^{1/2}an^{1/2}/(a+n)\to 0$ and

$$
n^{1/2}(r_{n}-p)=U_{n,1}+U_{n,2}+U_{n,3}+o(1),
$$

where $U_{n,1}=n^{1/2}(\widehat{p}_{n}-p)$, $U_{n,2}=n^{1/2}(W_{n}-q_{n,\mathcal{B}})$, and $U_{n,3}=n^{1/2}(r_{n}-W_{n})$. Put $\Sigma_{\mathcal{B}}=\operatorname{diag}(p)-pp^{T}$. Under $\mathsf{H}_{n}$, $U_{n,1}\Rightarrow N(0,\Sigma_{\mathcal{B}})$ and $q_{n,\mathcal{B}}\to p$ almost surely; along each path with $q_{n,\mathcal{B}}\to p$, the Dirichlet central limit theorem gives $E_{\mathsf{H}_{n}}\{\exp(iu^{T}U_{n,2})\mid X_{1:n}\}\to\exp(-\frac{1}{2}u^{T}\Sigma_{\mathcal{B}}u)$ for every $u\in\mathbb{R}^{J+1}$. Consequently $W_{n}\to p$ in $\mathsf{H}_{n}$-probability, and applying the multinomial Lindeberg central limit theorem along almost surely convergent subsequences gives $E_{\mathsf{H}_{n}}\{\exp(iv^{T}U_{n,3})\mid X_{1:n},W_{n}\}\to\exp(-\frac{1}{2}v^{T}\Sigma_{\mathcal{B}}v)$ in $\mathsf{H}_{n}$-probability for every $v\in\mathbb{R}^{J+1}$. Conditioning successively on $(X_{1:n},W_{n})$ and $X_{1:n}$ with bounded convergence yields $(U_{n,1},U_{n,2},U_{n,3})\Rightarrow(G_{1},G_{2},G_{3})$ for independent $G_{1},G_{2},G_{3}\sim N(0,\Sigma_{\mathcal{B}})$, so $n^{1/2}(r_{n}-p)\Rightarrow N(0,3\Sigma_{\mathcal{B}})$ and $T_{n,J}\Rightarrow 3\chi_{J}^{2}$ under $\mathsf{H}_{n}$.

Set $\alpha_{J}=\Pr(\chi_{J}^{2}>2J)$ and $\beta_{J}=\Pr(3\chi_{J}^{2}>2J)=\Pr(\chi_{J}^{2}>\frac{2}{3}J)$. Since $E(\chi_{J}^{2})=J$ and $\operatorname{Var}(\chi_{J}^{2})=2J$, Chebyshev’s inequality gives $\alpha_{J}\to 0$ and $\beta_{J}\to 1$ as $J\to\infty$. Because $2J$ is a continuity point of both $\chi_{J}^{2}$ and $3\chi_{J}^{2}$, there exist strictly increasing integers $1\leq n_{1}<n_{2}<\cdots$ such that $|P^{\infty}(T_{n,J}>2J)-\alpha_{J}|\leq 1/J$ and $|\mathsf{H}_{n}(T_{n,J}>2J)-\beta_{J}|\leq 1/J$ for all $n\geq n_{J}$. Setting $J(n)=\max\{J\geq 1:n_{J}\leq n\}$ for $n\geq n_{1}$ gives $J(n)\to\infty$, $n\geq n_{J(n)}$, and events $A_{n}=\{T_{n,J(n)}>2J(n)\}\in\mathcal{F}_{2n}$ satisfying $P^{\infty}(A_{n})\leq\alpha_{J(n)}+1/J(n)\to 0$ and $\mathsf{H}_{n}(A_{n})\geq\beta_{J(n)}-1/J(n)\to 1$. Meanwhile, for $K_{i}=I$, $\Omega_{n}=0$ identically on every history, $n^{1/2}\|Q_{n}\Phi-\mathbb{P}_{n}\Phi\|\to 0$ pathwise, and $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\leq 6B^{2}\operatorname{TV}(Q_{n},P)\to 0$ $P^{\infty}$-almost surely by $\ell^{1}$ convergence of empirical count frequencies, so Lemma 3.2 of the main paper, [Lemma A.3](#A1.Thmtheorem3), and linear projection establish nominal coverage of $B_{n,\alpha}$ and $I_{n,\alpha}(\ell)$. ∎

<a id="A2.Thmtheorem7"></a>

**Proposition B.7 .**

*On $E=\mathbb{N}_{0}$, fix $a>0$, let $P\{x\}=Q_{0}\{x\}=c_{0}(x+1)^{-17/16}$ ($x\in\mathbb{N}_{0}$) with normalizing constant $c_{0}>0$, set $E_{j}=\{X_{j}+1>j^{8},\,X_{j}\in\{X_{1},\ldots,X_{j-1}\}\}$ ($j\geq 1$), and update Equation (2.1) of the main paper with $K_{i}(x,\cdot)=Q_{i}$ whenever some $1\leq j\leq i<j^{2}$ satisfies $E_{j}$ and $K_{i}=I$ otherwise. Then $Q_{i}K_{i}=Q_{i}$ on every finite history, every finite history has strictly positive $P^{\otimes n}$-probability, and $n^{1/2}\operatorname{TV}(Q_{n},\mathbb{P}_{n})\to 0$ both $P^{\infty}$-almost surely and in $L^{2}(P^{\infty})$; nevertheless, for every Borel map $\Phi:\mathbb{N}_{0}\to\mathcal{H}$ with $\sup_{x}\|\Phi(x)\|\leq B<\infty$ (including $\Phi(x)=e_{x}\in\ell^{2}(\mathbb{N}_{0})$) and every $\alpha\in(0,1)$, $\Omega_{n}(\Phi)\to\operatorname{tr}C_{\Phi}(P)$ $P^{\infty}$-almost surely, $P^{\infty}(P\Phi\in B_{n,\alpha})\to 0$ whenever $C_{\Phi}(P)\neq 0$, and $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 0$ whenever $\langle\ell,C_{\Phi}(P)\ell\rangle>0$.*

**Proof.**

At step $i\geq 0$, $E_{j}\in\mathcal{F}_{j}\subseteq\mathcal{F}_{i}$ for every $1\leq j\leq i$, so $(K_{i})_{i\geq 0}$ is predictable and preserves $Q_{i}$ on every history, and $P^{\otimes n}(\{x_{1:n}\})=\prod_{m=1}^{n}P\{x_{m}\}>0$ for every $x_{1:n}\in\mathbb{N}_{0}^{n}$. Under $P^{\infty}$,

$$
P^{\infty}(E_{j})\leq(j-1)\sum_{x+1>j^{8}}P\{x\}^{2}=O\bigl{\{}j(j^{8})^{-18/16}\bigr{\}}=O(j^{-8}),
$$

so $F:=\sum_{j=1}^{\infty}j^{2}1_{E_{j}}$ satisfies $\|F\|_{L^{2}(P^{\infty})}\leq\sum_{j=1}^{\infty}j^{2}\{P^{\infty}(E_{j})\}^{1/2}<\infty$ by Minkowski’s inequality. Because at most $F$ updates ever use $K_{i}\neq I$, telescoping $(a+n)(Q_{n}-\mathbb{P}_{n})$ bounds $\operatorname{TV}(Q_{n},\mathbb{P}_{n})\leq(a+F)/(a+n)$, giving $n^{1/2}\operatorname{TV}(Q_{n},\mathbb{P}_{n})\to 0$ $P^{\infty}$-almost surely and in $L^{2}(P^{\infty})$, $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$, and $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\leq 6B^{2}\operatorname{TV}(Q_{n},P)\to 0$ $P^{\infty}$-almost surely.

For $n\geq 2$, let $S_{n}=\{X_{m}:1\leq m\leq n,\,X_{m}+1>(2n)^{8}\}$ and $M_{n}=\sum_{m=1}^{n}1\{X_{m}+1>(2n)^{8}\}$. Because $\sum_{x+1>(2n)^{8}}P\{x\}\sim 16c_{0}\{(2n)^{8}\}^{-1/16}=c_{1}n^{-1/2}$ ($c_{1}>0$), $M_{n}$ is binomial with mean asymptotic to $c_{1}n^{1/2}$; the multiplicative Chernoff bound $P^{\infty}\{M_{n}\leq\frac{1}{2}E_{P}(M_{n})\}\leq\exp\{-\frac{1}{8}E_{P}(M_{n})\}$ and the Borel–Cantelli lemma give $M_{n}\geq\frac{1}{3}c_{1}n^{1/2}$ eventually $P^{\infty}$-almost surely. Every nonfrozen update at an index with $X_{m}+1>(2n)^{8}$ adds unit mass on $S_{n}$ to $(a+n)Q_{n}$ and frozen updates add nonnegative mass, so $(a+n)Q_{n}(S_{n})\geq M_{n}-F\geq c_{2}n^{1/2}$ eventually $P^{\infty}$-almost surely for $c_{2}=c_{1}/4>0$.

Put $r_{n}=\lceil n^{3/4}\rceil$ and take $n$ large enough that $n+r_{n}<\min(2n,n^{2})$ and $Q_{n}(S_{n})\geq\frac{1}{2}c_{2}n^{-1/2}$. Along any continuation from $X_{1:n}$, $(a+i)Q_{i}(S_{n})\geq(a+n)Q_{n}(S_{n})$ gives $Q_{i}(S_{n})\geq c_{3}n^{-1/2}$ ($c_{3}>0$) throughout $n\leq i<n+r_{n}$, so the event $H_{n}=\{\text{some }j\in\{n+1,\ldots,n+r_{n}\}\text{ has }X_{j}\in S_{n}\}\in\mathcal{F}_{n+r_{n}}$ satisfies $\mathsf{P}_{n}^{*}(H_{n}^{c})\leq(1-c_{3}n^{-1/2})^{r_{n}}\leq\exp(-c_{3}n^{1/4})$. Whenever $X_{j}\in S_{n}$ for such a $j$, we have $X_{j}\in\{X_{1},\ldots,X_{n}\}\subseteq\{X_{1},\ldots,X_{j-1}\}$ and $X_{j}+1>(2n)^{8}>j^{8}$, so $E_{j}$ holds and freezes $K_{i}(x,\cdot)=Q_{i}$ across $j\leq i<j^{2}$, which covers all $i\in[n+r_{n},n^{2})$ because $j^{2}\geq(n+1)^{2}>n^{2}$. Splitting $\Theta_{\infty}-Q_{n}\Phi$ at $n+r_{n}$ and $n^{2}$ and applying martingale orthogonality and Equation (3.4) of the main paper on $H_{n}^{c}$ and after $n^{2}$ yield, eventually $P^{\infty}$-almost surely,

$$
n\mathsf{E}_{n}^{*}\|\Theta_{\infty}-Q_{n}\Phi\|^{2}\leq\frac{4B^{2}nr_{n}}{(a+n+1)^{2}}+\frac{B^{2}n\exp(-c_{3}n^{1/4})}{a+n+r_{n}+1}+\frac{B^{2}n}{a+n^{2}+1}\longrightarrow 0.
$$

Thus $\Omega_{n}(\Phi)=\sigma_{n}^{2}-\mathsf{E}_{n}^{*}\|Z_{n}\|^{2}\to\operatorname{tr}C_{\Phi}(P)$ $P^{\infty}$-almost surely, and Chebyshev quantile trapping as in [Proposition B.5](#A2.Thmtheorem5) sends $P^{\infty}(P\Phi\in B_{n,\alpha})\to 0$ ($C_{\Phi}(P)\neq 0$) and $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 0$ ($\langle\ell,C_{\Phi}(P)\ell\rangle>0$). ∎

<a id="A3"></a>

## Appendix C Sampling and resampling covariance under persistent smoothing

<a id="A3.SS1"></a>

### C.1 Setup and tangent coordinates

Let $E=\{1,\ldots,d\}$, with $d\geq 2$, and write probability vectors as columns. Let $\Delta_{d}^{\circ}$ denote the open simplex. Suppose $K(q)$ is a measurable row-stochastic matrix for every $q\in\Delta_{d}^{\circ}$, satisfying

<a id="A3.E1"></a>

$$
K(q)^{T}q=q.
\tag{C.1}
$$

Fix $a>0$ and $q_{0}\in\Delta_{d}^{\circ}$. The recursion in Theorem 5.2 of the main paper is

<a id="A3.E2"></a>

$$
q_{n+1}=q_{n}+\frac{K(q_{n})^{T}e_{X_{n+1}}-q_{n}}{a+n+1},
\tag{C.2}
$$

where $e_{x}$ is the $x$-th coordinate vector. Because $q_{n+1}\geq\{1-(a+n+1)^{-1}\}q_{n}$ coordinatewise, we have $q_{n}\in\Delta_{d}^{\circ}$ for every $n\geq 0$ and on every finite history. Along a simulated continuation where $X_{n+1}\mid\mathcal{F}_{n}\sim q_{n}$, ([C.1](#A3.E1)) makes $(q_{n})$ a bounded vector martingale. Its terminal vector therefore exists almost surely and in $L^{2}$.

On the open simplex the multinomial natural score is $e_{x}-q$, since its Fisher inner product with any tangent vector $v$ is $\sum_{j}(1_{\{j=x\}}-q_{j})v_{j}/q_{j}=v_{x}/q_{x}$. Thus invariance gives the score update with gain $K(q)^{T}$ on the tangent space. The gain can vary with $q$ and need not be symmetric, whereas Fong and Yiu ([2026a](#bib.bib27), Section 5.3) discuss a fixed scalar or positive definite matrix gain.

Under the external law $P_{p}^{\infty}$ (with expectation $E_{p}$), suppose $X_{1},X_{2},\ldots$ are i.i.d. with an interior probability vector $p$, and assume

<a id="A3.E3"></a>

$$
q_{n}\longrightarrow p\quad\text{almost surely}.
\tag{C.3}
$$

Assume also that $K$ is continuous at $p$. Let

$$
T=\{v\in\mathbb{R}^{d}:\mathbf{1}^{T}v=0\},\qquad d_{T}=d-1,
$$

and choose a $d\times d_{T}$ matrix $U$ whose columns form an orthonormal basis of $T$. Put

<a id="A3.E4"></a>

$$
\begin{split}\Sigma_{0}&=\operatorname{diag}(p)-pp^{T},\\
A&=U^{T}K(p)^{T}U,\qquad\Sigma=U^{T}\Sigma_{0}U,\\
\Gamma&=U^{T}K(p)^{T}\Sigma_{0}K(p)U.\end{split}
\tag{C.4}
$$

The matrix $K(p)^{T}$ maps $T$ into itself, because $K(p)\mathbf{1}=\mathbf{1}$. Since $\Sigma_{0}$ has range $T$,

<a id="A3.E5"></a>

$$
\Gamma=A\Sigma A^{T}.
\tag{C.5}
$$

The matrix $\Sigma$ is positive definite: for $u\neq 0$, the function represented by $Uu$ is nonconstant and has positive variance under the interior vector $p$. The stability assumption in Theorem 5.2 of the main paper is

<a id="A3.E6"></a>

$$
\min\{\operatorname{Re}\beta:\beta\in\operatorname{spec}(A)\}>\frac{1}{2}.
\tag{C.6}
$$

It implies that $A$ is invertible and hence that $\Gamma$ is positive definite. All covariance comparisons below are in these orthonormal tangent coordinates; in the coordinate-free notation of Theorem 5.2 of the main paper, $A$, $A^{T}=U^{T}K(p)U$, $\Sigma$, and $\Gamma$ represent $K(p)^{T}|_{T}$, its Euclidean adjoint $A^{*}=\Pi_{T}K(p)|_{T}$, $\Sigma_{0}|_{T}$, and $A\Sigma A^{*}$ in the orthonormal basis $U$, so their meaning is independent of the choice of $U$.

<a id="A3.SS2"></a>

### C.2 The external stochastic-approximation limit

The external conditional mean of the unscaled increment in ([C.2](#A3.E2)) is

<a id="A3.E7"></a>

$$
F(q)=K(q)^{T}p-q=-K(q)^{T}(q-p),
\tag{C.7}
$$

where the second equality follows from every-history invariance $K(q)^{T}q=q$. Because $F(q)$ is linear in $q-p$ once $K(q)^{T}$ is fixed, no Taylor expansion of $K$ is needed. Define $\theta_{n}=U^{T}(q_{n}-p)$ and $\gamma_{n+1}=(a+n+1)^{-1}$. Since $p-q_{n}\in T$ and $UU^{T}$ is the identity on $T$, ([C.2](#A3.E2)) and ([C.7](#A3.E7)) give the exact tangent recursion

<a id="A3.E8"></a>

$$
\theta_{n+1}=(I_{d_{T}}-\gamma_{n+1}A_{n})\theta_{n}+\gamma_{n+1}\xi_{n+1},
\tag{C.8}
$$

where

<a id="A3.E9"></a>

$$
A_{n}=U^{T}K(q_{n})^{T}U,\qquad\xi_{n+1}=U^{T}K(q_{n})^{T}(e_{X_{n+1}}-p).
\tag{C.9}
$$

The predictable matrices $A_{n}$ are uniformly bounded, and the innovation $\xi_{n+1}$ is an external martingale difference of Euclidean norm at most two, since $K(q_{n})^{T}e_{x}$ and $K(q_{n})^{T}p$ are probability vectors. By ([C.3](#A3.E3)) and continuity of $K$ at the single point $p$, $A_{n}\to A=U^{T}K(p)^{T}U$ almost surely, and the conditional noise covariance satisfies

<a id="A3.E10"></a>

$$
\Gamma_{n}:=E_{p}(\xi_{n+1}\xi_{n+1}^{T}\mid\mathcal{F}_{n})=U^{T}K(q_{n})^{T}\Sigma_{0}K(q_{n})U\longrightarrow\Gamma\quad\text{almost surely},
\tag{C.10}
$$

with deterministic limits $A$ and $\Gamma\succ 0$.

We now prove the sampling central limit theorem from ([C.8](#A3.E8))–([C.10](#A3.E10)) and ([C.6](#A3.E6)) using only continuity of $K$ at $p$ and $A_{n}\to A$ almost surely.

##### Contracting norm and localization

Fix $1/2<\rho<\rho^{\prime}<\min\{1,\min\operatorname{Re}\operatorname{spec}(A)\}$. Because every eigenvalue of $-(A-\rho^{\prime}I_{d_{T}})$ has strictly negative real part, Lyapunov’s theorem supplies a symmetric positive definite matrix $G$ such that $\langle x,Ax\rangle_{G}\geq\rho^{\prime}|x|_{G}^{2}$ for all $x\in\mathbb{R}^{d_{T}}$, where $\langle x,y\rangle_{G}=x^{T}Gy$ and $|x|_{G}=\langle x,x\rangle_{G}^{1/2}$. Choose $\varepsilon>0$ with $\rho^{\prime}-\varepsilon>\rho$. Expanding the square shows that there is a deterministic integer $k_{0}\geq 1$ such that

$$
|(I_{d_{T}}-\gamma_{k+1}A^{\prime})x|_{G}\leq(1-\rho\gamma_{k+1})|x|_{G}\quad\text{for all }k\geq k_{0}\text{ and }\|A^{\prime}-A\|_{G}\leq\varepsilon.
$$

For each integer $N\geq k_{0}$, define the stopping time $\sigma_{N}=\inf\{k\geq N:\|A_{k}-A\|_{G}>\varepsilon\}$, put $\widetilde{A}_{k}=A_{k}1\{k<\sigma_{N}\}+A1\{k\geq\sigma_{N}\}$, and let $(\widetilde{\theta}_{k})_{k\geq N}$ solve $\widetilde{\theta}_{k+1}=(I_{d_{T}}-\gamma_{k+1}\widetilde{A}_{k})\widetilde{\theta}_{k}+\gamma_{k+1}\xi_{k+1}$ from the bounded initial state $\widetilde{\theta}_{N}=\theta_{N}$. Then $\widetilde{A}_{k}$ is predictable, $\|\widetilde{A}_{k}-A\|_{G}\leq\varepsilon$ for all $k\geq N$, $\widetilde{A}_{k}\to A$ almost surely as $k\to\infty$, $\widetilde{\theta}_{n}=\theta_{n}$ on $\{\sigma_{N}=\infty\}$, and $P_{p}^{\infty}(\sigma_{N}<\infty)\to 0$ as $N\to\infty$.

##### Second-moment bound and constant-matrix comparison

By the contraction bound and martingale-difference orthogonality,

$$
E_{p}|\widetilde{\theta}_{k+1}|_{G}^{2}\leq(1-\rho\gamma_{k+1})^{2}E_{p}|\widetilde{\theta}_{k}|_{G}^{2}+C\gamma_{k+1}^{2},\qquad k\geq N.
$$

For $1<d^{\prime}<2\rho$ the coefficient is eventually at most $1-d^{\prime}/k$. Thus, as in Chung ([1954](#bib.bib20), Lemma 1), induction gives $E_{p}|\widetilde{\theta}_{k}|_{G}^{2}\leq C_{N}/k$ for all $k\geq N$.

For symmetric $A$ the original recursion also fits Fabian ([1968](#bib.bib24), Theorem 2.2) directly. With $j=k+1\geq 1$ take $U_{j}=\theta_{j-1}$, filtration $\mathcal{F}_{j-1}$, $\alpha=\beta=1$, predictable drift matrix $jA_{j-1}/(a+j)$, innovation $V_{j}=j\xi_{j}/(a+j)$, identity multiplier and zero remainder. The innovations are bounded and their conditional covariance converges almost surely to $\Gamma$.

Even for nonsymmetric $A$, the same indexing puts ([C.8](#A3.E8)) into (0.2.C0) of Berger ([1986](#bib.bib6), Remark 0.2) with $\beta=1$, $\delta=0$ and $T_{j}=T=0$ in his notation. The drift matrices converge almost surely to $A$, and $\|e^{-tA}\|_{G}\leq e^{-\rho^{\prime}t}<e^{-\rho t}$ for $t>0$. No rate of convergence or moment bound on the iterates is needed. For $X_{n,i}=n^{-1/2}V_{i}$ with filtration $\mathcal{F}_{i}$, conditional centering and boundedness give (5.1) and the Lindeberg condition (5.3) of his Theorem 5.1. Cesàro convergence of the conditional covariances in the new coordinates gives both the trace and projection limits (5.2) and (5.4). Boundedness also gives his (2.23).

By his Corollary 2.7 and Remarks 2.5 and 2.8, the limit of $n^{1/2}U_{n+1}$ is given by (2.25) at time one. Back in Euclidean coordinates, let $W$ be Brownian motion with covariance $\Gamma$ at time one. Integration by parts gives the limit $\int_{0}^{1}s^{A-I_{d_{T}}}\,dW(s)$ since $s^{A-I_{d_{T}}}W(s)$ has $L^{2}$ norm $O(s^{\rho-1/2})$ at zero. Its covariance $\int_{0}^{1}s^{A-I_{d_{T}}}\Gamma s^{A^{T}-I_{d_{T}}}\,ds$ equals $V$ in ([C.12](#A3.E12)) by $s=e^{-t}$. Our direct proof adapts the localization and constant-drift comparison of Fabian ([1968](#bib.bib24), pp. 1329–1330) to the norm $|\cdot|_{G}$.

The second-moment bound also suffices to apply Fort ([2015](#bib.bib29), Theorem 2.1). In (2.1) of that paper take the linear drift $-A\theta$, leaving $(A-A_{k})\theta_{k}$ as the first remainder and the second zero. This gives the smoothness in C1 even at a tie in a Metropolis acceptance probability. For C2 use the bounded martingale differences $\xi_{k+1}$ with conditional covariance tending to $\Gamma\succ 0$ and the events $\{\sigma_{N}>k\}$, which decrease to $\{\sigma_{N}=\infty\}$ for fixed $N$. These limiting events have probability tending to one as $N\to\infty$ by $A_{k}\to A$ almost surely. For C3, Cauchy–Schwarz gives

$$
\gamma_{k+1}^{-1/2}E_{p}\bigl{\{}1_{\{\sigma_{N}=\infty\}}\|(A-A_{k})\theta_{k}\|\bigr{\}}\leq C_{N}\bigl{(}E_{p}\|A-\widetilde{A}_{k}\|_{G}^{2}\bigr{)}^{1/2}\longrightarrow 0.
$$

The harmonic step satisfies C4(b) with unit multiplier since $\min\operatorname{Re}\operatorname{spec}(A)>1/2$.

For a direct proof, set $\Pi_{j,n}=\prod_{i=j}^{n-1}(I_{d_{T}}-\gamma_{i+1}A)$ for $n\geq j\geq N$; these products are deterministic and satisfy $\|\Pi_{j,n}\|_{G}\leq C(j/n)^{\rho}$. Variation of constants gives

$$
\widetilde{\theta}_{n}=\Pi_{N,n}\theta_{N}+\sum_{k=N}^{n-1}\gamma_{k+1}\Pi_{k+1,n}\xi_{k+1}+\sum_{k=N}^{n-1}\gamma_{k+1}\Pi_{k+1,n}(A-\widetilde{A}_{k})\widetilde{\theta}_{k}.
$$

Since $\rho>1/2$, the initial term satisfies $\|\Pi_{N,n}\theta_{N}\|_{G}=O(n^{-\rho})=o(n^{-1/2})$. By Cauchy–Schwarz and the second-moment bound for $\widetilde{\theta}_{k}$, the perturbation sum has $L^{1}$ norm at most

$$
C_{N}n^{-\rho}\sum_{k=N}^{n-1}k^{\rho-3/2}\varepsilon_{k},\qquad\varepsilon_{k}:=\bigl{(}E_{p}\|A-\widetilde{A}_{k}\|_{G}^{2}\bigr{)}^{1/2}\longrightarrow 0,
$$

where $\varepsilon_{k}\to 0$ by bounded convergence. If we split the sum at a fixed index $L\geq N$, send $n\to\infty$, and then send $L\to\infty$, we see that the perturbation sum is $o(n^{-1/2})$ in $L^{1}$.

##### Deterministic products and martingale limit

Increasing $N$ if necessary so that $\gamma_{i+1}\|A\|_{G}<1/2$ for all $i\geq N$, the commuting matrix logarithms yield

$$
\Pi_{j,n}=(j/n)^{A}\{I_{d_{T}}+O(1/j)\}\quad\text{uniformly for }n\geq j\geq N.
$$

After multiplication by $n^{1/2}$, the martingale array $\sum_{k=N}^{n-1}n^{1/2}\gamma_{k+1}\Pi_{k+1,n}\xi_{k+1}$ has increments bounded in norm by $Cn^{1/2-\rho}N^{\rho-1}\to 0$, and its predictable covariance is deterministically bounded. Replacing $\Gamma_{k}$ by $\Gamma$ creates an error bounded in norm by

$$
Cn^{1-2\rho}\sum_{k=N}^{n-1}k^{2\rho-2}\|\Gamma_{k}-\Gamma\|\longrightarrow 0\quad\text{almost surely}.
$$

For the remaining deterministic covariance sum $n\sum_{k=N}^{n-1}\gamma_{k+1}^{2}\Pi_{k+1,n}\Gamma\Pi_{k+1,n}^{T}$, the initial slice with $k/n<\delta$ has norm at most $C\delta^{2\rho-1}+o(1)$. On $k/n\geq\delta$, the expansion $\Pi_{k+1,n}=(k/n)^{A}\{I_{d_{T}}+O(1/k)\}$ gives a Riemann sum converging, as $n\to\infty$ and then $\delta\downarrow 0$, to

$$
\int_{0}^{1}x^{A-I_{d_{T}}}\Gamma x^{A^{T}-I_{d_{T}}}\,dx=\int_{0}^{\infty}e^{-Bt}\Gamma e^{-B^{T}t}\,dt,\qquad B=A-\frac{1}{2}I_{d_{T}}.
$$

Applying ([A.10](#A1.E10)) in [Section A.3](#A1.SS3) along each unit vector in $\mathbb{R}^{d_{T}}$ and invoking the Cramér–Wold device gives $n^{1/2}\widetilde{\theta}_{n}\Rightarrow N_{d_{T}}(0,V)$ for each fixed $N$. Finally, for any bounded Lipschitz function $g$, $|E_{p}g(n^{1/2}\theta_{n})-E_{p}g(n^{1/2}\widetilde{\theta}_{n})|\leq 2\|g\|_{\infty}P_{p}^{\infty}(\sigma_{N}<\infty)$; letting $n\to\infty$ at fixed $N$ and then $N\to\infty$ establishes

<a id="A3.E11"></a>

$$
n^{1/2}\theta_{n}\Rightarrow N_{d_{T}}(0,V),\qquad BV+VB^{T}=\Gamma,\qquad B=A-\frac{1}{2}I_{d_{T}},
\tag{C.11}
$$

where, since the eigenvalues of $B$ have positive real parts, the unique solution is the positive definite matrix

<a id="A3.E12"></a>

$$
V=\int_{0}^{\infty}e^{-Bt}\Gamma e^{-B^{T}t}\,dt.
\tag{C.12}
$$

In the covariance formula of Benveniste, Métivier and Priouret ([1990](#bib.bib5), Part II, Theorem 13(2) and remark, p. 334), the harmonic step contributes the shift $I_{d_{T}}/2$. With drift derivative $-A$ and noise covariance $\Gamma$, their matrix in the exponential is $-B$, giving ([C.12](#A3.E12)). We next calculate the uncertainty generated by the same rule along a simulated continuation.

<a id="A3.SS3"></a>

### C.3 The conditional continuation limit

For discrete Metropolis–Hastings updates, Agnoletto, Rigon and Dunson ([2026b](#bib.bib2), arXiv:2507.08629v2, Propositions 1–2 and Section 6) obtain a conditional normal limit with smoothed-feature covariance along working-law paths and ask about coverage under repeated sampling. To compare the two covariances we need this limit along observed paths generated by $P_{p}^{\infty}$.

As in the parametric argument of Fong and Yiu ([2026a](#bib.bib27), Theorems 2–3), we first prove a limit for deterministic starting points and then use consistency of the fitted center. Here the innovations are bounded and their covariance is determined by the invariant kernel. Consider deterministic initial states $u_{n}\in\Delta_{d}^{\circ}$ with $u_{n}\to p$. Start the predictive continuation at calendar time $n$, writing its states as $Z_{n,0}=u_{n},Z_{n,1},\ldots$. Thus

<a id="A3.E13"></a>

$$
\begin{split}Y_{n,j}\mid Z_{n,0},\ldots,Z_{n,j-1}&\sim Z_{n,j-1},\\
Z_{n,j}-Z_{n,j-1}&=\frac{K(Z_{n,j-1})^{T}e_{Y_{n,j}}-Z_{n,j-1}}{a+n+j}.\end{split}
\tag{C.13}
$$

Let $Z_{n,\infty}$ be its almost-sure terminal vector. The process is a bounded martingale, and its increments have norm at most $2/(a+n+j)$. Orthogonality of increments, followed by Doob’s inequality, gives

<a id="A3.E14"></a>

$$
E\sup_{j\geq 0}\|Z_{n,j}-u_{n}\|^{2}\leq 16\sum_{j\geq 1}(a+n+j)^{-2}\leq\frac{C_{a}}{n}.
\tag{C.14}
$$

To justify the infinite supremum, first apply these inequalities up to a finite horizon and then use monotone convergence. Since $u_{n}\to p$, equation ([C.14](#A3.E14)) implies

<a id="A3.E15"></a>

$$
\sup_{j\geq 0}\|Z_{n,j}-p\|\longrightarrow 0\quad\text{in probability}.
\tag{C.15}
$$

Define the tangent covariance map

<a id="A3.E16"></a>

$$
G(q)=U^{T}K(q)^{T}\{\operatorname{diag}(q)-qq^{T}\}K(q)U.
\tag{C.16}
$$

The map $G$ is bounded on $\Delta_{d}^{\circ}$ and continuous at $p$, with $G(p)=\Gamma$. For the scaled terminal martingale $n^{1/2}U^{T}(Z_{n,\infty}-u_{n})$, the predictable quadratic variation is

<a id="A3.E17"></a>

$$
W_{n}=n\sum_{j\geq 1}(a+n+j)^{-2}G(Z_{n,j-1}).
\tag{C.17}
$$

Since $n\sum_{j\geq 1}(a+n+j)^{-2}\to 1$, continuity of $G$ at $p$ and ([C.15](#A3.E15)) yield

<a id="A3.E18"></a>

$$
W_{n}\longrightarrow\Gamma\quad\text{in probability}.
\tag{C.18}
$$

Specifically, on the event $\{\sup_{j\geq 0}\|Z_{n,j}-p\|\leq\delta\}$, we can bound $\|W_{n}-\Gamma n\sum_{j\geq 1}(a+n+j)^{-2}\|$ by $n\sum_{j\geq 1}(a+n+j)^{-2}\sup_{\|q-p\|\leq\delta}\|G(q)-\Gamma\|$, while the complementary event has probability tending to zero by ([C.15](#A3.E15)), so letting $n\to\infty$ and then $\delta\downarrow 0$ gives ([C.18](#A3.E18)).

Next, we truncate the martingale sum at $j=n^{2}$. Each scaled increment has norm at most $2n^{1/2}/(a+n+1)\to 0$, and the remaining tail after $j=n^{2}$ satisfies

<a id="A3.E19"></a>

$$
nE\|Z_{n,\infty}-Z_{n,n^{2}}\|^{2}\leq 4n\sum_{j>n^{2}}(a+n+j)^{-2}=O(n^{-1}),
\tag{C.19}
$$

so the predictable quadratic variation beyond $j=n^{2}$ also tends to zero in $L^{1}$. Applying ([A.10](#A1.E10)) along every fixed unit vector in $\mathbb{R}^{d_{T}}$ up to $j=n^{2}$ and invoking the Cramér–Wold device gives

<a id="A3.E20"></a>

$$
n^{1/2}U^{T}(Z_{n,\infty}-u_{n})\Rightarrow N_{d_{T}}(0,\Gamma)\quad\text{whenever }u_{n}\to p.
\tag{C.20}
$$

Now consider an observed sample path under $P_{p}^{\infty}$. Because $K(q)$ depends only on the current opinion $q$ and the step weight depends only on $a+n+j$, the continuation law from $X_{1:n}$ depends only on $(n,q_{n})$. Along every observed path satisfying $q_{n}\to p$, we can therefore apply ([C.20](#A3.E20)) with $u_{n}=q_{n}$. Thus, writing $q_{n,\infty}$ (denoted $q_{\infty}$ in the main text when the starting index $n$ is fixed by $\mathcal{L}_{n}^{*}$) for the terminal continuation from the observed history,

<a id="A3.E21"></a>

$$
\mathsf{W}_{2}\!\left[\mathcal{L}_{n}^{*}\{n^{1/2}U^{T}(q_{n,\infty}-q_{n})\},N_{d_{T}}(0,\Gamma)\right]\longrightarrow 0\quad\text{almost surely under }P_{p}^{\infty}.
\tag{C.21}
$$

Here the upgrade from weak convergence in ([C.20](#A3.E20)) to quadratic Wasserstein convergence in ([C.21](#A3.E21)) follows from the history-uniform fourth-moment bound ([A.18](#A1.E18)) applied to $\Phi(x)=e_{x}$, which makes $\|n^{1/2}U^{T}(q_{n,\infty}-q_{n})\|^{2}$ uniformly integrable under $\mathcal{L}_{n}^{*}$ and ensures convergence of second moments along every path with $q_{n}\to p$. By contradiction along a violating sequence $(n_{k},u_{k})$ with $n_{k}\to\infty$ and $u_{k}\to p$, the deterministic-start $\mathsf{W}_{2}$ convergence is uniform over late nearby starts (for every $\varepsilon>0$ there exist $\delta>0$ and $n_{0}$ such that $\mathsf{W}_{2}[\mathcal{L}\{n^{1/2}U^{T}(Z_{n,\infty}-u)\},N_{d_{T}}(0,\Gamma)]<\varepsilon$ whenever $n\geq n_{0}$, $u\in\Delta_{d}^{\circ}$ and $\|u-p\|<\delta$), using no spectral assumption on $A$ and allowing singular $\Gamma$, so it transfers immediately under any external law with $q_{n}\to p$ almost surely or in probability in the matching mode. Convergence in ([C.21](#A3.E21)) holds almost surely under $P_{p}^{\infty}$ because the kernel has the state-dependent form $K(q_{n})$ and $q_{n}\to p$ almost surely by ([C.3](#A3.E3)), whereas the separate external sampling limit ([C.11](#A3.E11)) retains both its spectral and almost-sure consistency hypotheses and is a convergence in distribution under $P_{p}^{\infty}$.

<a id="A3.SS4"></a>

### C.4 Covariance order and equality

Take a stationary pair $(X,Y)$ with $X\sim p$ and $Y\mid X\sim K(p)(X,\cdot)$. For a function vector $f\in\mathbb{R}^{d}$, stationarity and conditional variance decomposition give

<a id="A3.E22"></a>

$$
\begin{split}\operatorname{Var}_{p}\{f(X)\}-\operatorname{Var}_{p}\{K(p)f(X)\}&=E\{\operatorname{Var}(f(Y)\mid X)\}\\
&\geq 0.\end{split}
\tag{C.22}
$$

Applying this to $f=Uu$ proves

<a id="A3.E23"></a>

$$
\Sigma\succeq\Gamma.
\tag{C.23}
$$

For the external comparison we follow Benveniste, Métivier and Priouret ([1990](#bib.bib5), Part I, proof of Proposition 4). The score has mean $U^{T}(p-q)$ and covariance $\Sigma$ in tangent coordinates. With mean derivative $-I_{d_{T}}$, their condition (3.2.5) is ([C.6](#A3.E6)) and the optimal gain is $I_{d_{T}}$ with covariance $\Sigma$. For gain $A$ their (3.2.7) is the covariance equation in ([C.11](#A3.E11)). Subtracting $B\Sigma+\Sigma B^{T}=A\Sigma+\Sigma A^{T}-\Sigma$ from both sides and using ([C.5](#A3.E5)) gives their excess covariance equation,

<a id="A3.E24"></a>

$$
\begin{split}B(V-\Sigma)+(V-\Sigma)B^{T}&=A\Sigma A^{T}-A\Sigma-\Sigma A^{T}+\Sigma\\
&=(A-I_{d_{T}})\Sigma(A^{T}-I_{d_{T}}).\end{split}
\tag{C.24}
$$

Inverting the stable Lyapunov operator yields

<a id="A3.E25"></a>

$$
V-\Sigma=\int_{0}^{\infty}e^{-Bt}(A-I_{d_{T}})\Sigma(A^{T}-I_{d_{T}})e^{-B^{T}t}\,dt\succeq 0.
\tag{C.25}
$$

Together, ([C.23](#A3.E23)) and ([C.25](#A3.E25)) establish

<a id="A3.E26"></a>

$$
V\succeq\Sigma\succeq\Gamma.
\tag{C.26}
$$

If $V=\Gamma$, the order forces $V=\Sigma$. If $V=\Sigma$, equation ([C.24](#A3.E24)) gives $(A-I_{d_{T}})\Sigma(A^{T}-I_{d_{T}})=0$. Positive definiteness of $\Sigma$ then implies $A=I_{d_{T}}$. Conversely, $A=I_{d_{T}}$ gives $\Gamma=\Sigma$, and uniqueness of the Lyapunov solution gives $V=\Sigma$.

Finally, $A=I_{d_{T}}$ means that $K(p)^{T}$ fixes $T$ pointwise. Invariance also gives $K(p)^{T}p=p$. Since $\mathbf{1}^{T}p=1$,

$$
\mathbb{R}^{d}=T\oplus\operatorname{span}(p),
$$

so $K(p)^{T}=I_{d}$. This proves the equivalence

<a id="A3.E27"></a>

$$
V=\Gamma\quad\Longleftrightarrow\quad V=\Sigma\quad\Longleftrightarrow\quad K(p)=I_{d}.
\tag{C.27}
$$

For linear drift $-A$ and noise covariance $\Gamma$ the optimal-gain bound of Devraj and Meyn ([2017](#bib.bib23), Theorem 2.1(iii)) is $A^{-1}\Gamma(A^{-1})^{T}=\Sigma$. Here $V\succeq\Sigma$ compares Gaussian limit covariances for the last iterate without assuming convergence of rescaled second moments. For fixed linear drift, bounded centered i.i.d. innovations of covariance $\Gamma$ and gains $j^{-\alpha}$ with $1/2<\alpha<1$, the arithmetic average attains the same benchmark (Polyak and Juditsky, [1992](#bib.bib55), Theorem 1(a)). For our harmonic gains the ratio of the gain difference to the squared current gain tends to one, whereas their (4) requires zero. The same recursion’s conditional terminal covariance and its Markov contraction supply the other side of ([C.26](#A3.E26)).

<a id="A3.SS5"></a>

### C.5 Credible intervals, reversible modes, and continuation ellipsoids

We prove Corollary 5.3 of the main paper. Fix a nonconstant function vector $f$, and put $u=U^{T}f$. The asymptotic sampling and continuation variances of $f^{T}q_{n}$ are

$$
V_{f}=u^{T}Vu>0,\qquad\Gamma_{f}=u^{T}\Gamma u>0.
$$

We use the two Gaussian limits as in the proof of Wang, Fong and Frazier ([2026](#bib.bib66), Corollary 1(i)), here for the terminal draw. The conditional Gaussian limit in ([C.21](#A3.E21)) implies convergence of each fixed posterior quantile, since its limiting distribution is nondegenerate and continuous. Combining this with the external central limit theorem proves that an equal-tailed nominal $1-\alpha$ credible interval for $f^{T}p$ has limiting coverage

<a id="A3.E28"></a>

$$
2\Phi_{\mathrm{N}}\!\left\{z_{1-\alpha/2}(\Gamma_{f}/V_{f})^{1/2}\right\}-1\leq 1-\alpha,\qquad 0<\alpha<1.
\tag{C.28}
$$

For the exact equality condition, ([C.25](#A3.E25)) gives

$$
u^{T}(V-\Sigma)u=\int_{0}^{\infty}\|\Sigma^{1/2}(A^{T}-I_{d_{T}})e^{-B^{T}t}u\|^{2}\,dt.
$$

If this vanishes, continuity of its nonnegative integrand at zero and positive definiteness of $\Sigma$ imply $A^{T}u=u$. Conversely, that identity gives $e^{-B^{T}t}u=e^{-t/2}u$, so the integral vanishes and $u^{T}\Gamma u=u^{T}\Sigma u$. Since $V-\Gamma=(V-\Sigma)+(\Sigma-\Gamma)$ is a sum of positive semidefinite matrices,

<a id="A3.E29"></a>

$$
\ker(V-\Gamma)=\ker(V-\Sigma)=\ker(A^{T}-I_{d_{T}}).
\tag{C.29}
$$

For $u=U^{T}f$, $A^{T}u=u$ says that $K(p)f-f$ is constant, since $UU^{T}f$ differs from $f$ by a constant and $K(p)\mathbf{1}=\mathbf{1}$. Stationarity makes that constant zero. This proves Equation (5.3) of the main paper. Strict increase of the normal distribution function in ([C.28](#A3.E28)) proves the coverage equality assertion.

If $K(p)$ is irreducible, a real fixed function attains its maximum at every state reachable from a maximizing state, and hence is constant. Thus $V-\Gamma$ is positive definite on $T$ and every nonconstant contrast strictly undercovers. More generally, positive stationary masses exclude transient states: a closed class has no outgoing stationary flux and therefore no incoming flux, and every state of a finite chain reaches a closed class. With $c$ closed communicating classes, fixed functions are precisely the functions constant on each class. Equation ([C.29](#A3.E29)) therefore gives $\operatorname{rank}(V-\Gamma)=\operatorname{rank}(V-\Sigma)=d-c$. A reducible non-identity kernel may preserve nonconstant class indicators and calibrate those contrasts.

Let $f$ be a nonconstant real eigenfunction with $pf=0$ and $K(p)f=\beta f$. Then $\beta$ is real and, under ([C.6](#A3.E6)), $\beta>1/2$. The tangent functional vector $u=U^{T}f$ satisfies $A^{T}u=\beta u$. Indeed, subtracting an arbitrary constant from a function does not affect its tangent functional, and $K(p)$ preserves constants. Evaluating ([C.11](#A3.E11)) in direction $u$ gives

<a id="A3.E30"></a>

$$
\Gamma_{f}=\beta^{2}\operatorname{Var}_{p}(f),\qquad V_{f}=\frac{\beta^{2}}{2\beta-1}\operatorname{Var}_{p}(f).
\tag{C.30}
$$

Hence ([C.28](#A3.E28)) reduces to

<a id="A3.E31"></a>

$$
2\Phi_{\mathrm{N}}\bigl{\{}z_{1-\alpha/2}(2\beta-1)^{1/2}\bigr{\}}-1.
\tag{C.31}
$$

The excess over efficient sampling variance is

<a id="A3.E32"></a>

$$
V_{f}-\operatorname{Var}_{p}(f)=\frac{(1-\beta)^{2}}{2\beta-1}\operatorname{Var}_{p}(f).
\tag{C.32}
$$

##### Coverage of continuation ellipsoids

We next prove Corollary 5.4 of the main paper in the orthonormal tangent coordinates fixed above. The stability assumption makes $A$ invertible, so $\Gamma=A\Sigma A^{T}$ is positive definite. The proposed shape matrix is positive definite for every $n\geq 1$ because of its $n^{-1}I_{d_{T}}$ term, and continuity of $K$ at $p$ makes it converge to $\Gamma$ almost surely. More generally, take any positive definite $\widehat{\Gamma}_{n}\to\Gamma$ in external probability.

Conditional continuation convergence and the continuous mapping theorem give

$$
\mathcal{L}_{n}^{*}\!\left[n\{U^{T}(q_{\infty}-q_{n})\}^{T}\widehat{\Gamma}_{n}^{-1}\{U^{T}(q_{\infty}-q_{n})\}\right]\Rightarrow\chi_{d_{T}}^{2}
$$

along every observed path on which both ([C.21](#A3.E21)) and $\widehat{\Gamma}_{n}\to\Gamma$ hold. Since the $\chi_{d_{T}}^{2}$ distribution function is continuous and strictly increasing on $(0,\infty)$, its values at $c_{d_{T},\alpha}\pm\varepsilon$ bracket $1-\alpha$, so conditional weak convergence yields $c_{n,\alpha}\to c_{d_{T},\alpha}$ $P_{p}^{\infty}$-almost surely whenever $\widehat{\Gamma}_{n}\to\Gamma$ almost surely (in particular, for the plug-in shape by continuity of $K$ at $p$); for a general positive definite shape converging only in $P_{p}^{\infty}$-probability, applying the same pathwise argument along an almost surely convergent further subsequence of any subsequence gives $c_{n,\alpha}\to c_{d_{T},\alpha}$ in $P_{p}^{\infty}$-probability. Right-continuity of the conditional distribution function at its $(1-\alpha)$-quantile $c_{n,\alpha}$ ensures $\mathsf{P}_{n}^{*}(q_{\infty}\in E_{n,\alpha})\geq 1-\alpha$ on every finite history; by Pólya’s theorem, the conditional distribution functions converge uniformly to the continuous $\chi_{d_{T}}^{2}$ distribution function in the matching mode, so $\mathsf{P}_{n}^{*}(q_{\infty}\in E_{n,\alpha})\to 1-\alpha$ in that mode even when the finite-sample continuation law has atoms.

Externally, the central limit theorem and Slutsky’s theorem yield

$$
n\{U^{T}(q_{n}-p)\}^{T}\widehat{\Gamma}_{n}^{-1}\{U^{T}(q_{n}-p)\}\Rightarrow\sum_{j=1}^{d_{T}}\nu_{j}Z_{j}^{2}.
$$

Since $d_{T}\geq 1$ and $\nu_{j}\geq 1$ for all $j$ by ([C.26](#A3.E26)), the distribution of $\sum_{j=1}^{d_{T}}\nu_{j}Z_{j}^{2}$ is continuous, so $c_{n,\alpha}\to c_{d_{T},\alpha}$ in $P_{p}^{\infty}$-probability and Slutsky’s theorem give $P_{p}^{\infty}(p\in E_{n,\alpha})\to\Pr(\sum_{j=1}^{d_{T}}\nu_{j}Z_{j}^{2}\leq
c_{d_{T},\alpha})$ without requiring independence between $q_{n}$ and $c_{n,\alpha}$. Because $\sum_{j=1}^{d_{T}}\nu_{j}Z_{j}^{2}\geq\sum_{j=1}^{d_{T}}Z_{j}^{2}$ pointwise, this limit is at most $\Pr(\sum_{j=1}^{d_{T}}Z_{j}^{2}\leq c_{d_{T},\alpha})=1-\alpha$. Suppose $\nu_{j}>1$ for some $j$. Taking $z_{j}\in((c_{d_{T},\alpha}/\nu_{j})^{1/2},c_{d_{T},\alpha}^{1/2})$ and taking all other coordinates $z_{i}$ ($i\neq j$) sufficiently close to zero gives a nonempty open set in $\mathbb{R}^{d_{T}}$ on which $\sum_{i=1}^{d_{T}}z_{i}^{2}<c_{d_{T},\alpha}<\sum_{i=1}^{d_{T}}\nu_{i}z_{i}^{2}$. That open set has positive standard normal probability, so the inequality is strict. Otherwise $\nu_{1}=\cdots=\nu_{d_{T}}=1$, which holds if and only if $V=\Gamma$, and hence if and only if $K(p)=I_{d}$ by ([C.27](#A3.E27)).

For the ordinary Euclidean credible ball $B_{n,\alpha}$, $\|q-q^{\prime}\|_{2}^{2}=\|U^{T}(q-q^{\prime})\|_{2}^{2}$ for all $q,q^{\prime}\in\Delta_{d}$. Since $\Gamma\succ 0$ on $T$, the distribution function of $\sum_{j=1}^{d_{T}}\lambda_{j}(\Gamma)Z_{j}^{2}$ is continuous and strictly increasing on $(0,\infty)$, so pathwise quantile bracketing from [Lemma A.3](#A1.Thmtheorem3) along the probability-one event ([C.21](#A3.E21)) shows that $nR_{n,\alpha}^{2}$ converges $P_{p}^{\infty}$-almost surely (in particular, in $P_{p}^{\infty}$-probability) to the unique $(1-\alpha)$-quantile $r_{\alpha}^{2}>0$ of $\sum_{j=1}^{d_{T}}\lambda_{j}(\Gamma)Z_{j}^{2}$, and Slutsky’s theorem gives $P_{p}^{\infty}(p\in B_{n,\alpha})\to\Pr\{\sum_{j=1}^{d_{T}}\lambda_{j}(V)Z_{j}^{2}\leq r_{\alpha}^{2}\}$. Because $V\succeq\Gamma\succ 0$, the Courant–Fischer min–max theorem gives $\lambda_{j}(V)\geq\lambda_{j}(\Gamma)>0$ for every $1\leq j\leq d_{T}$. Coupling both sums with the same independent $Z_{1},\ldots,Z_{d_{T}}\sim N(0,1)$ gives $\sum_{j=1}^{d_{T}}\lambda_{j}(V)Z_{j}^{2}\geq\sum_{j=1}^{d_{T}}\lambda_{j}(\Gamma)Z_{j}^{2}$ pointwise and hence limiting coverage at most $1-\alpha$. If $K(p)\neq I_{d}$, then $V\neq\Gamma$ and $\sum_{j=1}^{d_{T}}\{\lambda_{j}(V)-\lambda_{j}(\Gamma)\}=\operatorname{tr}(V-\Gamma)>0$, so $a:=\lambda_{j_{0}}(V)>b:=\lambda_{j_{0}}(\Gamma)>0$ for some $j_{0}$; on the positive-probability event $\{\sum_{j\neq j_{0}}\lambda_{j}(V)Z_{j}^{2}<\varepsilon,\ r_{\alpha}^{2}/a<Z_{j_{0}}^{2}<(r_{\alpha}^{2}-\varepsilon)/b\}$ with $\varepsilon=\{(a-b)/(2a)\}r_{\alpha}^{2}>0$, we have $\sum_{j=1}^{d_{T}}\lambda_{j}(\Gamma)Z_{j}^{2}<r_{\alpha}^{2}<\sum_{j=1}^{d_{T}}\lambda_{j}(V)Z_{j}^{2}$, making the inequality strict.

All matrix inverses in $E_{n,\alpha}$ act on the $(d-1)$-dimensional tangent space $T$, since the ambient simplex covariance vanishes in the constant direction $\mathbf{1}$.

<a id="A3.SS6"></a>

### C.6 Global external consistency

**Proof of Lemma 5.6 of the main paper.**

Put $e_{n}=q_{n}-p$, $Z_{n}=\|e_{n}\|^{2}$, and $\gamma_{n+1}=(a+n+1)^{-1}$. The unscaled increment $\Delta_{n+1}=K(q_{n})^{T}e_{X_{n+1}}-q_{n}$ has Euclidean norm at most two, because both terms are probability vectors. Invariance gives $E_{p}(\Delta_{n+1}\mid\mathcal{F}_{n})=-K(q_{n})^{T}e_{n}$. Expanding the squared error and applying Equation (5.8) of the main paper yields

$$
E_{p}(Z_{n+1}\mid\mathcal{F}_{n})\leq Z_{n}-2\kappa_{0}\gamma_{n+1}Z_{n}+4\gamma_{n+1}^{2}.
$$

The consistency conclusion already follows from Blum ([1954](#bib.bib17), Theorem 1). Use $x=q-p$ and $f(x)=\|x\|^{2}$ as in his Example I, which assumes a particular drift. For $q\in\Delta_{d}^{\circ}$ take $Y_{x}=K(q)^{T}e_{X}-q$ with $X\sim p$. Then $U(x)=2\langle x,E_{p}Y_{x}\rangle\leq-2\kappa_{0}\|x\|^{2}$. Elsewhere in $\mathbb{R}^{d}$ put $Y_{x}=-x/(1+\|x\|)$, so $U(x)=-2\|x\|^{2}/(1+\|x\|)$. Thus $U$ is bounded away from zero on the negative side outside each ball about zero, and $V_{a}(x)=2E_{p}\|Y_{x}\|^{2}\leq 8$ everywhere in his notation. The gains have divergent sum and summable squares, and the iterates stay in $\Delta_{d}^{\circ}$ by convexity. Taking target $p$ and response $-Y_{q-p}$ also gives the vector criterion of Gladyshev ([1965](#bib.bib34), Theorem 1 and its vector extension). Under continuation $X\sim q$ gives zero mean instead.

The displayed bound is the almost-supermartingale inequality of Robbins and Siegmund ([1971](#bib.bib58), Theorem 1), with zero multiplicative error and summable additive error. Indeed, let $b_{n}=4\sum_{k=n+1}^{\infty}(a+k)^{-2}$. Then $b_{n}\to 0$ and $Y_{n}=Z_{n}+b_{n}$ is a nonnegative supermartingale satisfying

$$
E_{p}(Y_{n+1}\mid\mathcal{F}_{n})\leq Y_{n}-2\kappa_{0}\gamma_{n+1}Z_{n}.
$$

Hence $Y_{n}$ converges almost surely, and taking expectations and summing gives $2\kappa_{0}E_{p}\sum_{n\geq 0}\gamma_{n+1}Z_{n}\leq E_{p}Y_{0}<\infty$. Thus $Z_{n}$ has an almost-sure limit and $\sum_{n\geq 0}\gamma_{n+1}Z_{n}<\infty$ almost surely; since $\sum_{n}\gamma_{n+1}=\infty$, that limit must be zero. ∎

##### Symmetric proposals

Consider the Metropolis–Hastings kernel in Equation (5.11) of the main paper with connected symmetric proposal $H$ and maximum off-diagonal row sum $\rho_{\max}$. Since $0\leq K(q)_{i,j}\leq H_{i,j}=H_{j,i}$ for $i\neq j$, both off-diagonal row and column sums of $K(q)$ are at most $\rho_{\max}$, so Gershgorin’s theorem gives $v^{T}\{K(q)+K(q)^{T}\}v\geq 2(1-2\rho_{\max})\|v\|^{2}$ and Lemma 5.6 of the main paper yields $q_{n}\to p$ almost surely whenever $\rho_{\max}<1/2$. Moreover, $q\mapsto K(q)$ is continuous on $\Delta_{d}^{\circ}$, connectedness makes $K(p)$ irreducible, and reversibility places $\operatorname{spec}(A)\subset[1-2\rho_{\max},1)$. Whenever $\rho_{\max}<1/4$ (or $\rho_{\max}<1/2$ with $\min\operatorname{spec}(A)>1/2$), Theorem 5.2 of the main paper, Corollary 5.3 of the main paper, and Corollary 5.4 of the main paper give strict asymptotic undercoverage of $I_{n,\alpha}(f)$ for every nonconstant $f$ and of $E_{n,\alpha}$ and $B_{n,\alpha}$.

<a id="A3.SS7"></a>

### C.7 Persistent within-cell smoothing on a partitioned space

On a general standard Borel space $E$ equipped with a finite Borel partition $(A_{1},\ldots,A_{J})$ satisfying $Q_{0}(A_{j}),P(A_{j})>0$ for every $j$, consider Equation (2.1) of the main paper with the $Q_{i}$-invariant within-cell kernel

<a id="A3.E33"></a>

$$
K_{i}(x,\cdot)=c\delta_{x}+(1-c)Q_{i}(\cdot\mid A_{j})\qquad(x\in A_{j},\ 1\leq j\leq J).
\tag{C.33}
$$

At $c=0$, the cell laws stay fixed at $Q_{0}(\cdot\mid A_{j})$ (Berti et al., [2021](#bib.bib13), Example 11), whereas for $0<c\leq 1$ the full transition follows from their Theorem 4 together with the relaxation in Example 16. For $\Phi:E\to\mathcal{H}$ with $\sup_{x}\|\Phi(x)\|\leq B<\infty$, decompose $C_{\Phi}(P)=\Sigma_{\mathrm{b}}+\Sigma_{\mathrm{w}}$ into $\Sigma_{\mathrm{b}}=\sum_{j=1}^{J}P(A_{j})\{P(\Phi\mid A_{j})-P\Phi\}\otimes\{P(\Phi\mid A_{j})-P\Phi\}$ and $\Sigma_{\mathrm{w}}=\sum_{j=1}^{J}P(A_{j})C_{\Phi}\{P(\cdot\mid A_{j})\}$, and for $\ell\in\mathcal{H}$ put $\sigma_{\mathrm{b},\ell}^{2}=\langle\ell,\Sigma_{\mathrm{b}}\ell\rangle$ and $\sigma_{\mathrm{w},\ell}^{2}=\langle\ell,\Sigma_{\mathrm{w}}\ell\rangle$.

<a id="A3.Thmtheorem1"></a>

**Proposition C.1 .**

*Under independent sampling $P^{\infty}$ with ([C.33](#A3.E33)), for every $0<c\leq 1$ we have $\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}_{n}^{*}(Z_{n}),N_{\mathcal{H}}(0,\Gamma)\}\to 0$ $P^{\infty}$-almost surely with $\Gamma=\Sigma_{\mathrm{b}}+c^{2}\Sigma_{\mathrm{w}}$; whenever $C_{\Phi}(P)\neq 0$, the scaled ball radius satisfies $n^{1/2}R_{n,\alpha}\to q_{\Gamma,\alpha}>0$ $P^{\infty}$-almost surely (and in particular in $P^{\infty}$-probability) for every $\alpha\in(0,1)$, where $q_{\Gamma,\alpha}$ is the $(1-\alpha)$-quantile of $\|G_{\Gamma}\|$ for $G_{\Gamma}\sim N_{\mathcal{H}}(0,\Gamma)$. When $1/2<c\leq 1$, we also have $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}(0,V)$, where*

<a id="A3.E34"></a>

$$
V=\Sigma_{\mathrm{b}}+\frac{c^{2}}{2c-1}\Sigma_{\mathrm{w}}\succeq C_{\Phi}(P)\succeq\Sigma_{\mathrm{b}}+c^{2}\Sigma_{\mathrm{w}}=\Gamma,
\tag{C.34}
$$

*with $V=C_{\Phi}(P)=\Gamma$ at $c=1$. For every $\alpha\in(0,1)$ and $1/2<c\leq 1$, whenever $C_{\Phi}(P)\neq 0$, $P^{\infty}(P\Phi\in B_{n,\alpha})\to\Pr(\|G_{V}\|\leq q_{\Gamma,\alpha})\leq 1-\alpha$ for $G_{V}\sim N_{\mathcal{H}}(0,V)$, with equality at $c=1$ and, for $1/2<c<1$, strict inequality if and only if $\Sigma_{\mathrm{w}}\neq 0$; and whenever $\sigma_{\mathrm{b},\ell}^{2}+\sigma_{\mathrm{w},\ell}^{2}>0$,*

<a id="A3.E35"></a>

$$
P^{\infty}\bigl{\{}\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\bigr{\}}\longrightarrow 2\Phi_{\mathrm{N}}\!\left[z_{1-\alpha/2}\left\{\frac{\sigma_{\mathrm{b},\ell}^{2}+c^{2}\sigma_{\mathrm{w},\ell}^{2}}{\sigma_{\mathrm{b},\ell}^{2}+c^{2}\sigma_{\mathrm{w},\ell}^{2}/(2c-1)}\right\}^{1/2}\right]-1\leq
1-\alpha,
\tag{C.35}
$$

*with equality at $c=1$ and, for $1/2<c<1$, strict inequality if and only if $\sigma_{\mathrm{w},\ell}^{2}>0$.*

**Proof.**

The fixed partition rule of Berti et al. ([2021](#bib.bib13), Example 11) retains only the between-cell variance (Berti, Pratelli and Rigo, [2021](#bib.bib10), Example 2). We keep its Pólya urn for the labels (Berti et al., [2023b](#bib.bib15), Theorem 8) and update the cell laws.

Put $a_{j}=aQ_{0}(A_{j})>0$, $p_{j}=P(A_{j})>0$, $P_{j}=P(\cdot\mid A_{j})$, and $\mu_{j}=P_{j}\Phi$ ($1\leq j\leq J$). By the law of total covariance across $(A_{1},\ldots,A_{J})$, $C_{\Phi}(P)=\sum_{j=1}^{J}p_{j}\{C_{\Phi}(P_{j})+\mu_{j}\otimes\mu_{j}\}-(P\Phi)\otimes(P\Phi)=\Sigma_{\mathrm{b}}+\Sigma_{\mathrm{w}}$. On every finite history $X_{1:n}\in E^{n}$, $K_{i}(x,A_{j})=1_{A_{j}}(x)$ gives $(a+n)Q_{n}(A_{j})=a_{j}+N_{n,j}>0$, where $N_{n,j}=\sum_{i=1}^{n}1_{A_{j}}(X_{i})$. Thus $S_{n,j}:=Q_{n}(\cdot\mid A_{j})$ is well defined and measurable in the history, and integrating ([C.33](#A3.E33)) against $Q_{i}$ on each $A_{j}$ yields $Q_{i}K_{i}=Q_{i}$ on every history. The full update also follows from Berti et al. ([2021](#bib.bib13), Theorem 4 and Example 16). Take their base measure to be $Q_{i}$, their kernel to be the identity, and, with $\gamma=1/(a+i+1)$ and $A(y)$ the cell of $y$, put

$$
f(y,z)=1-\gamma+\gamma(1-c)\frac{1_{A(y)}(z)}{Q_{i}\{A(y)\}}.
$$

This symmetric function can exceed one. The relaxation in Example 16 applies since $0\leq f\leq 1+1/\min_{j}a_{j}$ by the cell mass identity above and $\int f(y,z)Q_{i}(dz)=1-\gamma c$. The resulting measure $f(y,z)Q_{i}(dz)+\gamma c\delta_{y}(dz)$ is nonnegative and is precisely the next forecast after observing $y$.

When $X_{n+1}\notin A_{j}$, $S_{n+1,j}=S_{n,j}$; when $X_{n+1}\in A_{j}$ is the $(m+1)$-st visit to $A_{j}$ ($m=N_{n,j}$), $(a+n+1)Q_{n+1}(\cdot\cap A_{j})=(a_{j}+m+1-c)S_{n,j}+c\delta_{X_{n+1}}$, so dividing by $a_{j}+m+1$ gives the exact local visit recursion

<a id="A3.E36"></a>

$$
S^{(j)}_{m+1}=S^{(j)}_{m}+\eta_{j,m}\bigl{(}\delta_{Y_{j,m+1}}-S^{(j)}_{m}\bigr{)},\qquad\eta_{j,m}=\frac{c}{a_{j}+m+1},\qquad S^{(j)}_{0}=Q_{0}(\cdot\mid A_{j}),
\tag{C.36}
$$

with $S_{n,j}=S^{(j)}_{N_{n,j}}$, where $Y_{j,1},Y_{j,2},\ldots$ denotes the stream of observations falling in $A_{j}$. For a stream drawn from its own predictions, the identity kernel and $m\eta_{j,m}\to c$ give the variance factor $c^{2}$ in the scalar conditional Gaussian limit in probability of Berti, Pratelli and Rigo ([2021](#bib.bib10), Theorem 1 with (10)). We must also combine the streams at their random visit counts and compare with independent sampling.

Under external sampling $P^{\infty}$, let $L_{i}\in\{1,\ldots,J\}$ be the cell index of $X_{i}$. We may realize $X_{i}=Y_{L_{i},N_{i,L_{i}}}$ using an i.i.d. label sequence $(L_{i})_{i\geq 1}$ with $\Pr(L_{i}=j)=p_{j}$ and $J$ mutually independent i.i.d. streams $(Y_{j,m})_{m\geq 1}\sim P_{j}^{\infty}$, independent of $(L_{i})_{i\geq 1}$. Fix $0<c\leq 1$ and $j\in\{1,\ldots,J\}$. Because $0<\eta_{j,m}<1$, $\sum_{m\geq 0}\eta_{j,m}=\infty$, and $\sum_{m\geq 0}\eta_{j,m}^{2}<\infty$, applying the Robbins–Siegmund supermartingale argument of [Section C.6](#A3.SS6) to ([C.36](#A3.E36)) gives $S^{(j)}_{m}\Phi\to\mu_{j}$ and $S^{(j)}_{m}g\to P_{j}g$ almost surely for each fixed bounded Borel $g:E\to\mathbb{R}$ (without requiring $c>1/2$), whence $\|C_{\Phi}(S^{(j)}_{m})-C_{\Phi}(P_{j})\|_{1}\to 0$ almost surely by the finite-rank projection-tail bound of [Section D.5](#A4.SS5). Because $N_{n,j}/n\to p_{j}>0$ and $q_{n,j}:=Q_{n}(A_{j})=(a_{j}+N_{n,j})/(a+n)\to p_{j}$ $P^{\infty}$-almost surely, it follows for all $0<c\leq 1$ that $S_{n,j}\Phi\to\mu_{j}$ and $\|C_{\Phi}(S_{n,j})-C_{\Phi}(P_{j})\|_{1}\to 0$ $P^{\infty}$-almost surely for every $1\leq j\leq J$.

To prove the conditional continuation limit for any $0<c\leq 1$, fix a history $h=X_{1:n}$ at step $n$ and put $m_{n,j}=N_{n,j}$. At each step $i\geq n$, we can generate $X_{i+1}\sim Q_{i}=\sum_{j=1}^{J}Q_{i}(A_{j})S_{i,j}$ by first drawing the cell index $L_{i+1}$ from the $J$-color Pólya urn with weights $(a_{1}+N_{i,1},\ldots,a_{J}+N_{i,J})$ and then, given $L_{i+1}=j$, advancing the $j$-th within-cell martingale $M^{(j)}_{k+1}=M^{(j)}_{k}+\{c/(a_{j}+m_{n,j}+k+1)\}(\delta_{Y^{*}_{j,k+1}}-M^{(j)}_{k})$ ($k\geq 0$, $M^{(j)}_{0}=S_{n,j}$) via a draw $Y^{*}_{j,k+1}\sim M^{(j)}_{k}$. Under $\mathsf{P}_{n,h}^{*}$, the cell-index sequence and the $J$ processes $(M^{(j)}_{k})_{k\geq 0}$ are mutually independent, and the limiting cell weights $W^{*}=(W^{*}_{1},\ldots,W^{*}_{J})\sim\operatorname{Dirichlet}\{(a+n)q_{n,1},\ldots,(a+n)q_{n,J}\}$ satisfy $W^{*}_{j}>0$ almost surely, so every cell is visited infinitely often and $\Theta_{\infty}=\sum_{j=1}^{J}W^{*}_{j}\Theta^{*}_{j,\infty}$ $\mathsf{P}_{n,h}^{*}$-almost surely, where $\Theta^{*}_{j,\infty}=\lim_{k\to\infty}M^{(j)}_{k}\Phi$, giving the decomposition $n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)=\sum_{j=1}^{J}n^{1/2}(W^{*}_{j}-q_{n,j})S_{n,j}\Phi+\sum_{j=1}^{J}n^{1/2}W^{*}_{j}(\Theta^{*}_{j,\infty}-S_{n,j}\Phi)$ on every history. Now take any observed sample path along which $m_{n,j}/n\to p_{j}>0$ (so $m_{n,j}>0$ for all $j$ at all large $n$), $q_{n,j}\to p_{j}$, $S_{n,j}\Phi\to\mu_{j}$, and $\|C_{\Phi}(S_{n,j})-C_{\Phi}(P_{j})\|_{1}\to 0$ for all $1\leq j\leq J$, an event of $P^{\infty}$-probability one. Along that path, $n^{1/2}(W^{*}-q_{n})\Rightarrow N_{\mathbb{R}^{J}}\{0,\operatorname{diag}(p)-pp^{T}\}$, so $W^{*}_{j}\to p_{j}$ in $\mathsf{P}_{n,h}^{*}$-probability and $\sum_{j=1}^{J}n^{1/2}(W^{*}_{j}-q_{n,j})S_{n,j}\Phi\Rightarrow N_{\mathcal{H}}(0,\Sigma_{\mathrm{b}})$. In cell $j$, Doob’s inequality gives $\mathsf{E}_{n,h}^{*}\sup_{k\geq 0}|M^{(j)}_{k}g-S_{n,j}g|^{2}\leq 16c^{2}/(a_{j}+m_{n,j})\to 0$ for bounded $|g|\leq 1$, so $\sup_{k\geq 0}\|C_{\Phi}(M^{(j)}_{k})-C_{\Phi}(P_{j})\|_{1}\to 0$ in $\mathsf{P}_{n,h}^{*}$-probability, while $m_{n,j}\sum_{k=0}^{\infty}\{c/(a_{j}+m_{n,j}+k+1)\}^{2}\to c^{2}$. Truncating at $k=m_{n,j}^{2}$ as in ([C.19](#A3.E19)) and applying the bounded-increment martingale central limit theorem on finite-rank projections (with projection-tail second moments controlled by $\operatorname{tr}\{(I-P_{r})C_{\Phi}(S_{n,j})\}\to\operatorname{tr}\{(I-P_{r})C_{\Phi}(P_{j})\}$) gives $m_{n,j}^{1/2}(\Theta^{*}_{j,\infty}-S_{n,j}\Phi)\Rightarrow N_{\mathcal{H}}\{0,c^{2}C_{\Phi}(P_{j})\}$. For $n$ large enough that every $m_{n,j}>0$, factoring $n^{1/2}W^{*}_{j}=W^{*}_{j}(n/m_{n,j})^{1/2}m_{n,j}^{1/2}$ in

$$
n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)=\sum_{j=1}^{J}n^{1/2}(W^{*}_{j}-q_{n,j})S_{n,j}\Phi+\sum_{j=1}^{J}W^{*}_{j}\left(\frac{n}{m_{n,j}}\right)^{1/2}m_{n,j}^{1/2}\bigl{(}\Theta^{*}_{j,\infty}-S_{n,j}\Phi\bigr{)},
$$

mutual independence and Slutsky’s theorem give conditional weak convergence to $N_{\mathcal{H}}(0,\Gamma)$ with $\Gamma=\Sigma_{\mathrm{b}}+c^{2}\Sigma_{\mathrm{w}}$, and ([A.18](#A1.E18)) upgrades this to $\mathsf{W}_{2,\mathcal{H}}$ convergence $P^{\infty}$-almost surely. Whenever $C_{\Phi}(P)\neq 0$, $c>0$ gives $\Gamma\neq 0$, so $\|G_{\Gamma}\|$ has a continuous, strictly increasing distribution function on $[0,\infty)$ (by the proof of [Lemma A.3](#A1.Thmtheorem3)), and pathwise quantile bracketing at $q_{\Gamma,\alpha}\pm\varepsilon$ along the probability-one event yields $n^{1/2}R_{n,\alpha}\to q_{\Gamma,\alpha}>0$ $P^{\infty}$-almost surely.

Assume now that $1/2<c\leq 1$ for the external sampling limit and coverage comparison. Fix $j\in\{1,\ldots,J\}$ and unroll ([C.36](#A3.E36)) as

$$
S^{(j)}_{m}\Phi-\mu_{j}=w_{j,m,0}\bigl{(}S^{(j)}_{0}\Phi-\mu_{j}\bigr{)}+\sum_{l=1}^{m}w_{j,m,l}\bigl{\{}\Phi(Y_{j,l})-\mu_{j}\bigr{\}},
$$

where $w_{j,m,0}=\prod_{r=0}^{m-1}(1-\eta_{j,r})=O(m^{-c})=o(m^{-1/2})$ (using $c>1/2$) and $w_{j,m,l}=\eta_{j,l-1}\prod_{r=l}^{m-1}(1-\eta_{j,r})=O(m^{-c}l^{c-1})$. At a deterministic visit count the sampling limit for each scalar projection of positive variance under $P_{j}$ is the one in Chung ([1954](#bib.bib20), Theorem 9), with the offset $a_{j}$ treated in [Section D.8](#A4.SS8). The Hilbert-space limit at a fixed count also follows from Berger ([1986](#bib.bib6), Corollary 2.7 and Remark 2.8), with drift operator $cI$ and limiting noise covariance $c^{2}C_{\Phi}(P_{j})$. Apply the argument of [Section C.2](#A3.SS2) on the closure of the range of $C_{\Phi}(P_{j})$. The orthogonal component consists only of the initial error multiplied by $w_{j,m,0}=o(m^{-1/2})$.

To obtain the limit directly, note that $s^{(j)}_{m}=\sum_{l=1}^{m}w_{j,m,l}^{2}$ satisfies $s^{(j)}_{0}=0$, $s^{(j)}_{m+1}=(1-\eta_{j,m})^{2}s^{(j)}_{m}+\eta_{j,m}^{2}$, and $ms^{(j)}_{m}\to c^{2}/(2c-1)$, while $\max_{1\leq l\leq m}m^{1/2}w_{j,m,l}\to 0$. Applying the Lindeberg central limit theorem on finite-rank projections $P_{r}\mathcal{H}$, together with $\sup_{m\geq 1}E_{P}\|(I-P_{r})m^{1/2}(S^{(j)}_{m}\Phi-\mu_{j})\|^{2}\leq C[\|(I-P_{r})(S^{(j)}_{0}\Phi-\mu_{j})\|^{2}+\operatorname{tr}\{(I-P_{r})C_{\Phi}(P_{j})\}]\to 0$ as $r\to\infty$, yields $m^{1/2}(S^{(j)}_{m}\Phi-\mu_{j})\Rightarrow G^{(j)}\sim N_{\mathcal{H}}\{0,c^{2}C_{\Phi}(P_{j})/(2c-1)\}$ as $m\to\infty$. Writing $Q_{n}\Phi-P\Phi=\sum_{j=1}^{J}(q_{n,j}-p_{j})\mu_{j}+\sum_{j=1}^{J}q_{n,j}(S^{(j)}_{N_{n,j}}\Phi-\mu_{j})$ and $W_{n}=\sum_{j=1}^{J}n^{1/2}q_{n,j}(S^{(j)}_{N_{n,j}}\Phi-\mu_{j})$ (well defined even when $N_{n,j}=0$), condition on $\mathcal{G}_{\mathrm{lab}}=\sigma(L_{1},L_{2},\ldots)$. Along $P^{\infty}$-almost every label trajectory, $N_{n,j}\to\infty$, $N_{n,j}/n\to p_{j}>0$, and $q_{n,j}\to p_{j}$ for each $j$; once $N_{n,j}>0$ for all $1\leq j\leq J$, we may factor $W_{n}=\sum_{j=1}^{J}q_{n,j}(n/N_{n,j})^{1/2}\cdot N_{n,j}^{1/2}(S^{(j)}_{N_{n,j}}\Phi-\mu_{j})$, and because $(S^{(1)}_{m}),\ldots,(S^{(J)}_{m})$ are mutually independent and independent of $\mathcal{G}_{\mathrm{lab}}$, along each such label trajectory the conditional law of $W_{n}$ given $\mathcal{G}_{\mathrm{lab}}$ converges weakly to $\sum_{j=1}^{J}p_{j}^{1/2}G^{(j)}\sim N_{\mathcal{H}}\{0,c^{2}\Sigma_{\mathrm{w}}/(2c-1)\}$. Meanwhile, $n^{1/2}\sum_{j=1}^{J}(q_{n,j}-p_{j})\mu_{j}=n^{1/2}\sum_{j=1}^{J}(N_{n,j}/n-p_{j})\mu_{j}+O(n^{-1/2})$ is $\mathcal{G}_{\mathrm{lab}}$-measurable and converges in law to $N_{\mathcal{H}}(0,\Sigma_{\mathrm{b}})$. Conditioning characteristic functions on $\mathcal{G}_{\mathrm{lab}}$ and applying bounded convergence therefore gives $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}(0,V)$ with $V$ in ([C.34](#A3.E34)).

Because $V-C_{\Phi}(P)=\{(1-c)^{2}/(2c-1)\}\Sigma_{\mathrm{w}}\succeq 0$ and $C_{\Phi}(P)-\Gamma=(1-c^{2})\Sigma_{\mathrm{w}}\succeq 0$ for $1/2<c\leq 1$ (with equality at $c=1$), ([C.34](#A3.E34)) holds, and quantile transfer as in ([C.28](#A3.E28)) yields ([C.35](#A3.E35)), with equality at $c=1$ and, for $1/2<c<1$, strict inequality if and only if $\sigma_{\mathrm{w},\ell}^{2}>0$. Finally, suppose $C_{\Phi}(P)\neq 0$, so $V\succeq\Gamma\neq 0$. Combining $n^{1/2}R_{n,\alpha}\to q_{\Gamma,\alpha}>0$ $P^{\infty}$-almost surely with $n^{1/2}\|Q_{n}\Phi-P\Phi\|\Rightarrow\|G_{V}\|$ (the distribution function of $\|G_{V}\|$ is continuous on $[0,\infty)$) via Slutsky’s theorem and the Portmanteau theorem yields $P^{\infty}(P\Phi\in B_{n,\alpha})\to\Pr(\|G_{V}\|\leq q_{\Gamma,\alpha})$. Ordering the eigenvalues $\lambda_{1}(M)\geq\lambda_{2}(M)\geq\cdots\geq 0$ of $M\in\{V,\Gamma\}$ decreasingly, min–max gives $\lambda_{j}(V)\geq\lambda_{j}(\Gamma)$ for all $j\geq 1$, so coupling $\|G_{V}\|^{2}=\sum_{j\geq 1}\lambda_{j}(V)Z_{j}^{2}$ and $\|G_{\Gamma}\|^{2}=\sum_{j\geq 1}\lambda_{j}(\Gamma)Z_{j}^{2}$ with independent $Z_{j}\sim N(0,1)$ gives $\Pr(\|G_{V}\|\leq q_{\Gamma,\alpha})\leq 1-\alpha$, with equality when $c=1$ or $\Sigma_{\mathrm{w}}=0$ ($V=\Gamma$). If $1/2<c<1$ and $\Sigma_{\mathrm{w}}\neq 0$, then $\operatorname{tr}(V-\Gamma)=\{2c^{2}(1-c)/(2c-1)\}\operatorname{tr}\Sigma_{\mathrm{w}}>0$, so $a:=\lambda_{j_{0}}(V)>b:=\lambda_{j_{0}}(\Gamma)\geq 0$ for some $j_{0}\geq 1$. Set $\varepsilon=\{(a-b)/(2a)\}q_{\Gamma,\alpha}^{2}>0$ and $S_{-j_{0}}=\sum_{j\neq j_{0}}\lambda_{j}(V)Z_{j}^{2}$; choosing $M>j_{0}$ with $\sum_{j>M}\lambda_{j}(V)<\varepsilon/4$, Markov’s inequality on the tail $j>M$ and small values of $Z_{j}^{2}$ for $j\leq M$ ($j\neq j_{0}$) give $\Pr(S_{-j_{0}}<\varepsilon)>0$, and intersecting with the independent event $\{q_{\Gamma,\alpha}^{2}/a<Z_{j_{0}}^{2}<(q_{\Gamma,\alpha}^{2}-\varepsilon)/b\}$ (with $(q_{\Gamma,\alpha}^{2}-\varepsilon)/0=+\infty$) yields $\|G_{\Gamma}\|^{2}<q_{\Gamma,\alpha}^{2}<\|G_{V}\|^{2}$ with positive probability, proving $\Pr(\|G_{V}\|\leq q_{\Gamma,\alpha})<1-\alpha$. ∎

<a id="A3.SS8"></a>

### C.8 Critical and subcritical spectral collapse and binary product proposals

Consider first the scalar refresh rule in Equation (5.9) of the main paper extended to $0<c\leq 1/2$. For a nonconstant contrast $u$, put $x_{i}=u^{T}q_{i-1}$, $\theta=u^{T}p$ and $\epsilon_{i}=\theta-u^{T}e_{X_{i}}$. Under $P_{p}^{\infty}$ these errors are independent, centered and bounded, with common variance $\sigma^{2}=u^{T}\Sigma_{0}u>0$ by interiority. Then

$$
x_{i+1}=x_{i}-\{x_{i}-\theta+\epsilon_{i}\}/(ib_{i}),\qquad b_{i}=(a+i)/(ci).
$$

For the unshifted recursion ($a=0$), take drift $x\mapsto cx$ after centering and errors $c\epsilon_{i}$ in Major and Révész ([1973](#bib.bib51), Theorems 1–2) to obtain the critical normal limit and the slower almost sure convergence. Their representation (6) is discussed by Lai and Robbins ([1979](#bib.bib46), pp. 1201–1202) for constant $b_{i}$, here $1/c$. For every $a>0$ we can use Lai and Robbins ([1979](#bib.bib46), Theorem 4(ii)–(iii)) with slope one since $b_{i}-1/c=O(i^{-1})$ satisfies their (2.6). At $c=1/2$ their (1.21) gives $(n/\log n)^{1/2}u^{T}(q_{n}-p)\Rightarrow N(0,\sigma^{2}/4)$. For $R>0$ the event in Equation (5.7) of the main paper confines this variable to an interval of radius $R\|u\|/(\log n)^{1/2}$, whose probability tends to zero.

For $0<c<1/2$, it suffices to show that the almost sure limit at scale $n^{c}$ has no atom at zero. Write $\pi_{n}=\prod_{i=1}^{n}\{1-c/(a+i)\}\sim Dn^{-c}$ with $D>0$, since the remainders in the logarithmic expansion are summable. Then

$$
\frac{u^{T}(q_{n}-p)}{\pi_{n}}=u^{T}(q_{0}-p)-\sum_{i=1}^{n}\frac{c\epsilon_{i}}{(a+i)\pi_{i}}\longrightarrow S\quad\text{almost surely}.
$$

Indeed, the independent centered summands have square-summable weights of order $i^{c-1}$. Since each weight is nonzero, the largest atom of every summand has mass $r=\max_{t}P_{p}^{\infty}(\epsilon_{1}=t)<1$. For any sequence of constants the probabilities that the summands differ from the corresponding constants sum to infinity. Hence $S$ has no atoms (Lévy, [1931](#bib.bib49), Theorem XIII). To see this directly, fix $z\in\mathbb{R}$. Given all observations except $X_{n+1}$, the event $S=z$ specifies at most one value of $\epsilon_{n+1}$. Hence $P_{p}^{\infty}(S=z\mid\mathcal{F}_{n})\leq r$ by iterated conditioning. These probabilities converge almost surely to $1_{\{S=z\}}$, which must therefore vanish. It follows that $n^{1/2}|u^{T}(q_{n}-p)|\to\infty$ almost surely. Divergence of the scaled second moment (Devraj and Meyn, [2017](#bib.bib23), Appendix A.1) alone cannot establish escape in probability.

This reduction uses a fixed real projection that obeys the scalar recursion at every state. A possibly complex left eigenvector $w^{*}A=\lambda w^{*}$ at $p$ need not yield a closed recursion away from $p$. With only continuity of $K$ at $p$ and no assumption that $q_{n}\to p$, we localize backward over $[\lfloor n/L\rfloor,n)$ on the event that $n^{1/2}\|q_{n}-p\|$ is bounded.

**Proof of Theorem 5.5 of the main paper.**

In the orthonormal tangent coordinates of [Section C.1](#A3.SS1), write $\theta_{i}=U^{T}(q_{i}-p)$ ($i\geq 0$), so $\|\theta_{i}\|_{2}=\|q_{i}-p\|_{2}$, and put $\zeta_{i+1}=U^{T}(e_{X_{i+1}}-p)$ and $B_{i}=\{(i+1)/(a+i+1)\}U^{T}K(q_{i})^{T}U$. Under $P_{p}^{\infty}$, $(\zeta_{i})_{i\geq 1}$ are bounded i.i.d. centered vectors in $\mathbb{R}^{d_{T}}$ with positive definite covariance $\Sigma=U^{T}\Sigma_{0}U\succ 0$, $\|B_{i}\|_{2\to 2}\leq C_{0}<\infty$ for all $i\geq 0$, and invariance $K(q_{i})^{T}q_{i}=q_{i}$ gives

<a id="A3.E37"></a>

$$
\theta_{i+1}=\theta_{i}+\frac{B_{i}}{i+1}(\zeta_{i+1}-\theta_{i}).
\tag{C.37}
$$

Fix $R<\infty$ and $L>1$, set $k=\lfloor n/L\rfloor$, and put $E_{n}=\{n^{1/2}\|\theta_{n}\|_{2}\leq R\}$. On $[k,n)$, the forward martingale sums $\sum_{i=k}^{j-1}(i+1)^{-1}B_{i}\zeta_{i+1}$ have $L^{2}$-maximal norm $O(n^{-1/2})$ by Doob’s inequality, hence so do the backward noise tails $\sum_{i=j}^{n-1}(i+1)^{-1}B_{i}\zeta_{i+1}$. Summing ([C.37](#A3.E37)) backward from $n$ to $j\in[k,n]$ bounds $\|\theta_{j}\|_{2}\leq\|\theta_{n}\|_{2}+\max_{k\leq r\leq n}\|\sum_{i=r}^{n-1}(i+1)^{-1}B_{i}\zeta_{i+1}\|_{2}+\sum_{i=j}^{n-1}C_{0}(i+1)^{-1}\|\theta_{i}\|_{2}$; absorbing the $i=j$ term once $k+1>2C_{0}$ and iterating backward across $j\in[k,n)$ with $\prod_{i=k}^{n-1}\{1-C_{0}/(i+1)\}^{-1}=O_{L}(1)$ yield

<a id="A3.E38"></a>

$$
1_{E_{n}}\max_{k\leq j\leq n}n^{1/2}\|\theta_{j}\|_{2}=O_{P_{p}^{\infty}}(1).
\tag{C.38}
$$

Set $\Pi_{j,n}=\prod_{i=j}^{n-1}\{I_{d_{T}}-A/(i+1)\}$ for $k\leq j\leq n$, so $\sup_{k\leq j\leq n}\|\Pi_{j,n}\|_{2\to 2}=O_{L}(1)$ and $\Pi_{j,n}=(j/n)^{A}+o(1)$ uniformly on $k\leq j\leq n$ as $n\to\infty$. Unrolling ([C.37](#A3.E37)) from $k$ to $n$ gives $n^{1/2}\theta_{n}=H_{n,L}+W_{n,L}+\Delta^{\mathrm{dr}}_{n,L}+\Delta^{\mathrm{no}}_{n,L}$, where $H_{n,L}=n^{1/2}\Pi_{k,n}\theta_{k}$, $W_{n,L}=n^{1/2}\sum_{i=k}^{n-1}(i+1)^{-1}\Pi_{i+1,n}A\zeta_{i+1}$, $\Delta^{\mathrm{dr}}_{n,L}=n^{1/2}\sum_{i=k}^{n-1}(i+1)^{-1}\Pi_{i+1,n}(A-B_{i})\theta_{i}$, and $\Delta^{\mathrm{no}}_{n,L}=n^{1/2}\sum_{i=k}^{n-1}(i+1)^{-1}\Pi_{i+1,n}(B_{i}-A)\zeta_{i+1}$. For any $M<\infty$, define the stopping time $\tau_{M}=\inf\{i\geq k:n^{1/2}\|\theta_{i}\|_{2}>M\}$. Because $K$ is continuous at $p$ and $(i+1)/(a+i+1)\to 1$, the deterministic bound

$$
\varepsilon_{n,M}:=\sup_{\begin{subarray}{c}k\leq i<n,\ q\in\Delta_{d}^{\circ}\\
\|q-p\|_{2}\leq Mn^{-1/2}\end{subarray}}\left\|\frac{i+1}{a+i+1}U^{T}K(q)^{T}U-A\right\|_{2\to 2}\longrightarrow 0
$$

holds as $n\to\infty$ at each fixed $M$. On $\{\tau_{M}\geq n\}$, $\|\Delta^{\mathrm{dr}}_{n,L}\|_{2}\leq C_{L}M\varepsilon_{n,M}\to 0$, while the stopped martingale sum $\Delta^{\mathrm{no}}_{n,L,M}:=n^{1/2}\sum_{i=k}^{n-1}1_{\{i<\tau_{M}\}}(i+1)^{-1}\Pi_{i+1,n}(B_{i}-A)\zeta_{i+1}$ agrees with $\Delta^{\mathrm{no}}_{n,L}$ on $\{\tau_{M}\geq n\}$ and satisfies $E_{p}\|\Delta^{\mathrm{no}}_{n,L,M}\|_{2}^{2}\leq C^{\prime}_{L}\varepsilon_{n,M}^{2}\to 0$ unconditionally without conditioning on $E_{n}$. By ([C.38](#A3.E38)), $\lim_{M\to\infty}\limsup_{n\to\infty}P_{p}^{\infty}(E_{n}\cap\{\tau_{M}<n\})=0$, so $1_{E_{n}}(\|\Delta^{\mathrm{dr}}_{n,L}\|_{2}+\|\Delta^{\mathrm{no}}_{n,L}\|_{2})\to 0$ in $P_{p}^{\infty}$-probability.

Because the matrices $\Pi_{i+1,n}A$ are deterministic, $W_{n,L}$ is independent of $\mathcal{F}_{k}$ and hence independent of $H_{n,L}$. For fixed $L$ the summands have norm $O_{L}(n^{-1/2})$ and their covariance sum converges by a Riemann sum. Thus the Lindeberg central limit theorem gives $W_{n,L}\Rightarrow N_{d_{T}}(0,V_{L})$ as $n\to\infty$, where

$$
V_{L}=\int_{1/L}^{1}x^{A-I_{d_{T}}}A\Sigma A^{T}x^{A^{T}-I_{d_{T}}}\,dx.
$$

Choose a complex left eigenvector $w^{*}A=\lambda w^{*}$ ($w\in\mathbb{C}^{d_{T}}\setminus\{0\}$) for the assumed eigenvalue $\lambda\neq 0$ with $\operatorname{Re}\lambda\leq 1/2$. Then $w^{*}\Sigma w>0$ and

$$
w^{*}V_{L}w=|\lambda|^{2}(w^{*}\Sigma w)\int_{1/L}^{1}x^{2\operatorname{Re}\lambda-2}\,dx\longrightarrow\infty\qquad(L\to\infty),
$$

diverging as $\log L$ at the critical threshold $\operatorname{Re}\lambda=1/2$ and algebraically as $L^{1-2\operatorname{Re}\lambda}$ when $\operatorname{Re}\lambda<1/2$ (fixing $L$ and letting $n\to\infty$ first, then sending $L\to\infty$, which yields no general rate in $n$). Hence $\lambda_{\max}(V_{L})\to\infty$ as $L\to\infty$. Projecting onto a real unit eigenvector $u_{L}\in\mathbb{R}^{d_{T}}$ with $u_{L}^{T}V_{L}u_{L}=\lambda_{\max}(V_{L})$, uniform convergence of the distribution functions of $u_{L}^{T}W_{n,L}$ to $N\{0,\lambda_{\max}(V_{L})\}$ and independence of $W_{n,L}$ from $H_{n,L}$ yield

$$
\limsup_{n\to\infty}P_{p}^{\infty}(E_{n})\leq\limsup_{n\to\infty}P_{p}^{\infty}\bigl{(}|u_{L}^{T}H_{n,L}+u_{L}^{T}W_{n,L}|\leq R+1\bigr{)}\leq 2\Phi_{\mathrm{N}}\!\left\{\frac{R+1}{\lambda_{\max}(V_{L})^{1/2}}\right\}-1.
$$

Sending $L\to\infty$ proves Equation (5.7) of the main paper. Finally, continuation orthogonality bounds $n\mathsf{E}_{n}^{*}\|q_{\infty}-q_{n}\|_{2}^{2}\leq 4n\sum_{i=n}^{\infty}(a+i+1)^{-2}\leq C_{a}$ on every history, so Markov’s inequality gives $n^{1/2}R_{n,\alpha}\leq(C_{a}/\alpha)^{1/2}$ pathwise and $P_{p}^{\infty}(p\in B_{n,\alpha})\leq P_{p}^{\infty}\{n^{1/2}\|q_{n}-p\|_{2}\leq(C_{a}/\alpha)^{1/2}\}\to 0$. ∎

##### Independent coordinate flips on fixed-dimension binary tables

In the supplementary code of Agnoletto, Rigon and Dunson ([2026b](#bib.bib2)) (`classification/Functions_Class.cpp` and `classification/class_lambda.R`), binary proposals multiply independent coordinate flips, flipping ten covariates at probability $1/4$ alongside a tuned response flip rate, step exponent $2/3$, and averaging over ten data permutations. Here we keep the independent flips but use a common rate, the unit harmonic step, one observation order and infinite continuation. The tuned response, power step and permutation averaging are outside this calculation.

On $E=\{0,1\}^{k}$ ($d=2^{k}$, fixed $k\geq 1$) with $0<\delta<1/2$, the independent coordinate-flip proposal $H_{\mathrm{prod}}(x,y)=\delta^{\|x-y\|_{1}}(1-\delta)^{k-\|x-y\|_{1}}$ is symmetric with strictly positive entries and off-diagonal row sum $\rho_{\max}=1-(1-\delta)^{k}$. At $p=2^{-k}\mathbf{1}$, $p_{y}/p_{x}=1$ for all $x,y\in\{0,1\}^{k}$, so $K(p)=H_{\mathrm{prod}}$. Because $H_{\mathrm{prod}}$ is the $k$-fold tensor power of $\bigl{(}\begin{smallmatrix}1-\delta&\delta\\
\delta&1-\delta\end{smallmatrix}\bigr{)}$, whose eigenvectors $(1,1)^{T}$ and $(1,-1)^{T}$ have eigenvalues $1$ and $1-2\delta$, the Walsh characters $\chi_{S}(x)=(-1)^{\sum_{m\in S}x_{m}}$ ($S\subseteq\{1,\ldots,k\}$) form an orthogonal eigenbasis of $K(p)$, with $T=\operatorname{span}\{\chi_{S}:S\neq\varnothing\}$ and eigenvalues $\beta_{|S|}=(1-2\delta)^{|S|}\in(0,1)$ of multiplicity $\binom{k}{|S|}$ ($1\leq|S|\leq k$). Thus $\min\operatorname{spec}(A)=(1-2\delta)^{k}>0$: when $(1-2\delta)^{k}\leq 1/2$ (including $\delta=1/4$ for all $k\geq 1$, critical at $k=1$ and subcritical for $k\geq 2$), Theorem 5.5 of the main paper yields $P_{p}^{\infty}(p\in B_{n,\alpha})\to 0$; when $(1-2\delta)^{k}>1/2$, $(1-\delta)^{k}>(1-2\delta)^{k}>1/2$ gives $\rho_{\max}<1/2$, so Lemma 5.6 of the main paper gives $q_{n}\to p$ $P_{p}^{\infty}$-almost surely and Theorem 5.2 of the main paper, Corollary 5.3 of the main paper, and Corollary 5.4 of the main paper give positive limiting coverage strictly below $1-\alpha$ for $B_{n,\alpha}$, $E_{n,\alpha}$, and every nonconstant contrast. For $k=1$, each nonconstant contrast is an invertible affine function of the first coordinate. In the collapse regime its equal-tailed interval also has vanishing coverage, since both endpoints differ from the predictive mean by $O(n^{-1/2})$ by the same conditional second-moment bound. At $p=2^{-k}\mathbf{1}$, $\min_{x,y}K(p)(x,y)/p_{y}=2^{k}\delta^{k}=(2\delta)^{k}$, giving the minorization threshold $(2\delta)^{k}\geq 1-g^{-1}$ in Remark 5.7 of the main paper.

<a id="A4"></a>

## Appendix D Predictive inference under an adaptive intervention budget

<a id="A4.SS1"></a>

### D.1 Bounded feature operators and coherent intervention families

Throughout this appendix, we set $\gamma_{n+1}=(a+n+1)^{-1}$ with $a>0$, and fix a deterministic nondecreasing budget $m:\mathbb{N}_{0}\to[0,\infty)$ satisfying $m(n)=o(n)$. On a standard Borel space $E$, we consider $K_{i}=(1-u_{i})I+u_{i}M_{i}$, where $M_{i}$ is a predictable $Q_{i}$-invariant Markov kernel ($Q_{i}M_{i}=Q_{i}$) and the predictable weights $u_{i}$ obey

<a id="A4.E1"></a>

$$
0\leq u_{i}\leq 1,\qquad S_{n}^{\mathrm{int}}:=\sum_{i<n}u_{i}\leq m(n)\quad\text{on every history and for every }n.
\tag{D.1}
$$

Suppose $\Psi:E\to\mathcal{H}_{0}$ is a Borel map into a separable real Hilbert space $\mathcal{H}_{0}$ with $\sup_{x}\|\Psi(x)\|_{\mathcal{H}_{0}}\leq B<\infty$, and suppose Equation (6.5) of the main paper holds, so that $(\nu M_{i})\Psi=L_{i}(\nu\Psi)$ with $\|L_{i}(h)\|_{\mathcal{H}_{0}\to\mathcal{H}_{0}}\leq L<\infty$ for every finite history $h\in E^{i}$ ($i\geq 0$) and every finite signed Borel measure $\nu$ on $E$ with $\nu(E)=0$. Testing Equation (6.5) of the main paper on $\nu=\delta_{y}-\delta_{z}$ ($y,z\in E$) and integrating back against any zero-mass finite signed Borel measure $\nu$ shows that this condition is equivalent to the row criterion that $M_{i}\Psi(y)-L_{i}\Psi(y)$ is constant in $y\in E$ (for all $y\in E$, including $Q_{i}$-null rows), with $Q_{i}$-invariance fixing the constant as $(I-L_{i})Q_{i}\Psi$. Moreover, the drift norm bound below uses only pointwise existence of a bounded linear operator $L_{i}$ with $\|L_{i}\|\leq L$ at each history (because the drift $P(K_{i}-I)\Psi=u_{i}P(M_{i}-I)\Psi$ is already measurable from predictability of $K_{i}$, requiring no operator-valued selection theorem). Write $\Phi(x)=c_{0}+T\Psi(x)$ for a fixed $c_{0}\in\mathcal{H}$ and bounded linear map $T:\mathcal{H}_{0}\to\mathcal{H}$ into a separable real Hilbert space $\mathcal{H}$, so $\sup_{x}\|\Phi(x)\|_{\mathcal{H}}\leq B_{\Phi}:=\|c_{0}\|_{\mathcal{H}}+\|T\|B<\infty$ and $(Q-Q^{\prime})\Phi=T(Q\Psi-Q^{\prime}\Psi)$ for all probability measures $Q,Q^{\prime}$ on $E$. Three concrete families satisfy Equation (6.5) of the main paper:

- 1. *General-space refresh.* Take $\mathcal{H}_{0}=\mathcal{H}$, $\Psi=\Phi$, and

  <a id="A4.E2"></a>

  $$
  K_{i}(x,\cdot)=(1-u_{i})\delta_{x}+u_{i}Q_{i},\qquad Q_{i+1}=Q_{i}+\gamma_{i+1}(1-u_{i})(\delta_{X_{i+1}}-Q_{i}).
  \tag{D.2}
  $$

  This is Berti et al. ([2021](#bib.bib13), (1) and (4)) with $\alpha(y)=\delta_{y}$ and predictable weight $q_{i}=1-\gamma_{i+1}(1-u_{i})$ on the previous forecast. Their rule allows $q_{i}=1$, so that $u_{i}=1$ freezes the forecast. Here $M_{i}(x,\cdot)=Q_{i}$, so $(\nu M_{i})\Psi=\nu(E)(Q_{i}\Psi)=0$ whenever $\nu(E)=0$, giving $L_{i}=0$ ($L=0$).

- 2. *Arbitrary finite-state invariant matrices.* Let $E=\{1,\ldots,d\}$, write probabilities as columns, take $\Psi(x)=e_{x}\in\mathbb{R}^{d}$ ($B=1$), and let $M_{i}$ be any predictable row-stochastic matrix satisfying $M_{i}^{T}q_{i}=q_{i}$ (without continuity, reversibility, spectral-gap, or differentiability assumptions), updating by

  <a id="A4.E3"></a>

  $$
  K_{i}=(1-u_{i})I+u_{i}M_{i},\qquad q_{i+1}=q_{i}+\gamma_{i+1}(K_{i}^{T}e_{X_{i+1}}-q_{i}).
  \tag{D.3}
  $$

  Here we have $(\nu M_{i})\Psi=M_{i}^{T}(\nu\Psi)$ for every signed vector $\nu$, with $\|M_{i}^{T}\|_{2\to 2}\leq\|M_{i}\|_{F}\leq d^{1/2}$, so Equation (6.5) of the main paper holds with $L=d^{1/2}$; moreover, if $q_{0}\in\Delta_{d}^{\circ}$, then $q_{i+1}\geq(1-\gamma_{i+1})q_{i}$ keeps $q_{i}\in\Delta_{d}^{\circ}$ on every finite history.

- 3. *Discrete symmetric-proposal Metropolis–Hastings.* Extending the fixed-proposal discrete update of Agnoletto, Rigon and Dunson ([2026b](#bib.bib2), arXiv:2507.08629v2, Definition 1) to history-dependent proposals, let $E=\mathbb{N}_{0}$ (or a finite set), take $\Psi(x)=e_{x}\in\ell^{2}(E)$ ($B=1$), and let $H^{(i)}$ be a predictable symmetric row-stochastic proposal ($H^{(i)}_{x,y}=H^{(i)}_{y,x}$). Set $M_{i}(x,y)=H^{(i)}_{x,y}\min\{1,q_{i}(y)/q_{i}(x)\}$ for $y\neq x$ and $M_{i}(x,x)=1-\sum_{y\neq x}M_{i}(x,y)$ when $q_{i}(x)>0$, and set $M_{i}(x,\cdot)=\delta_{x}$ when $q_{i}(x)=0$. On every history, $M_{i}$ is measurable and satisfies $q_{i}(x)M_{i}(x,y)=\min\{q_{i}(x),q_{i}(y)\}H^{(i)}_{x,y}$ for all $x\neq y$, including when $q_{i}(x)=0$ or $q_{i}(y)=0$, so $M_{i}$ is $q_{i}$-reversible. Moreover, $\sum_{y\in E}M_{i}(x,y)=1$, and symmetry of $H^{(i)}$ gives $\sum_{x\in E}M_{i}(x,y)\leq M_{i}(y,y)+\sum_{x\neq y}H^{(i)}_{x,y}=M_{i}(y,y)+\sum_{x\neq y}H^{(i)}_{y,x}\leq 2$. By the Cauchy–Schwarz inequality, every $z\in\ell^{2}(E)$ therefore satisfies

  $$
  \|M_{i}^{T}z\|_{\ell^{2}}^{2}\leq\sum_{y\in E}\left(\sum_{x\in E}M_{i}(x,y)\right)\left(\sum_{x\in E}M_{i}(x,y)|z_{x}|^{2}\right)\leq 2\sum_{x\in E}|z_{x}|^{2}\sum_{y\in E}M_{i}(x,y)=2\|z\|_{\ell^{2}}^{2},
  $$

  which bounds $\|M_{i}^{T}\|_{\ell^{2}\to\ell^{2}}\leq 2^{1/2}$ ($L=2^{1/2}$) regardless of the cardinality of $E$ and without lower bounds on $q_{0}$ or $p$. Since every finite signed measure $\nu$ on $E$ belongs to $\ell^{1}(E)\subseteq\ell^{2}(E)$ and $(\nu M_{i})(y)=\sum_{x\in E}\nu(x)M_{i}(x,y)$ converges absolutely in $\ell^{1}(E)$, we have $(\nu M_{i})\Psi=M_{i}^{T}(\nu\Psi)$ for $L_{i}=M_{i}^{T}$. Moreover, when an unclipped Metropolis–Hastings kernel $K_{i}$ is formed directly from $H^{(i)}$ with supremum off-diagonal mass $r_{i}=\sup_{x\in E}\sum_{y\neq x}H^{(i)}_{x,y}$, setting $u_{i}=r_{i}$ and $\widetilde{H}^{(i)}=r_{i}^{-1}\{H^{(i)}-(1-r_{i})I\}$ when $r_{i}>0$ produces a symmetric stochastic proposal whose Metropolis–Hastings kernel $M_{i}$ satisfies $K_{i}=(1-r_{i})I+r_{i}M_{i}$ and $\|M_{i}^{T}\|_{\ell^{2}\to\ell^{2}}\leq 2^{1/2}$ on every history (and $\|M_{i}^{T}\|_{2\to 2}\leq d^{1/2}$ for asymmetric proposals on $E=\{1,\ldots,d\}$).

The mixture form $K_{i}=(1-u_{i})I+u_{i}M_{i}$ covers every predictable $Q_{i}$-invariant Markov kernel $K_{i}$ on a standard Borel space $E$ (where the diagonal is measurable) that admits a predictable scalar bound $u_{i}\in[0,1]$ satisfying $K_{i}(x,\{x\}^{c})\leq u_{i}$ for every $x\in E$ and $\sum_{i<n}u_{i}\leq m(n)$ (requiring a supplied predictable bound rather than an unqualified supremum over $E$, which need not be measurable in the history): setting $M_{i}=u_{i}^{-1}\{K_{i}-(1-u_{i})I\}$ when $u_{i}>0$ and $M_{i}=I$ when $u_{i}=0$ defines a predictable $Q_{i}$-invariant Markov kernel with $K_{i}=(1-u_{i})I+u_{i}M_{i}$, bringing the rule under Proposition 6.2 of the main paper. For Theorem 6.3 of the main paper, Equation (6.5) of the main paper remains an additional requirement; on a countable discrete space $E$ with $\Psi(x)=e_{x}\in\ell^{2}(E)$, if both off-diagonal row sums $\sum_{y\neq x}K_{i}(x,y)\leq u_{i}$ and off-diagonal column sums $\sum_{x\neq y}K_{i}(x,y)\leq u_{i}$ hold for every $x,y\in E$, then every column sum of $M_{i}$ is at most $2$ (and $1$ when $u_{i}=0$), so the same Cauchy–Schwarz bound yields $\|M_{i}^{T}\|_{\ell^{2}\to\ell^{2}}\leq 2^{1/2}$ ($L=2^{1/2}$) without requiring $K_{i}$ to be of Metropolis–Hastings form.

Comparing $K_{i}$ and $K_{i-1}$ with the identity bounds their uniform total-variation difference by $u_{i}+u_{i-1}$ and cumulative change through step $n$ by $2m(n+1)$. This gives the numerical waning condition in Laitinen and Vihola ([2026](#bib.bib47), Assumption 4.1) at scale $n$, and at scale $n^{1/2}$ when $m(n)=o(n^{1/2})$. Their Theorem 4.4 and Lemma 6.2 and the increasingly rare adaptations of Chimisov, Łatuszyński and Roberts ([2018](#bib.bib18), Algorithm 1 and Theorem 1) concern chains with a common stationary target. Here $K_{i}$ smooths a fresh observation and need neither mix across $E$ nor preserve a fixed target.

All these rules preserve the current forecast, so the stationarity criterion of Berti, Pratelli and Rigo ([2012](#bib.bib8), Theorem 3.1) gives c.i.d. sequences under their working laws, as in main paper, Section 2. For external i.i.d. observations from $P$, define $\Delta_{n}=Q_{n}\Psi-P\Psi\in\mathcal{H}_{0}$, $e_{n}=\|\Delta_{n}\|_{\mathcal{H}_{0}}$, and the lifetime error exceedance count $N_{\varepsilon}(e)=\sum_{n\geq 0}1\{e_{n}>\varepsilon\}$ ($\varepsilon>0$). We prove

<a id="A4.E4"></a>

$$
E_{P}e_{n}^{2}\leq\frac{C}{n+1},\qquad E_{P}e_{n}^{4}\leq\frac{C}{(n+1)^{2}},\qquad E_{P}N_{\varepsilon}(e)\leq C\varepsilon^{-2},\quad\varepsilon>0.
\tag{D.4}
$$

Because $e_{0}\leq 2B$, the constants depend only on $a$, the budget function $m$, the feature bound $B$, and the deterministic operator bound $L$, uniformly over $Q_{0}$, the admissible adaptive intervention policy, and the sampling distribution $P$. In the finite-state model, if $p_{j}\geq b>0$, the same expected lifetime error-exceedance bound holds for Hellinger error, with a constant also depending on $b$.

<a id="A4.SS2"></a>

### D.2 A fourth-moment lemma for adaptive perturbations

The next lemma bounds fourth moments along a dyadic block recursion under any deterministic sublinear budget.

<a id="A4.Thmtheorem1"></a>

**Lemma D.1 .**

*Fix $a>0$, and suppose an $(\mathcal{F}_{n})$-adapted sequence $(U_{n})_{n\geq 0}$ in a separable real Hilbert space $\mathcal{H}_{0}$ satisfies*

<a id="A4.E5"></a>

$$
U_{n+1}=U_{n}+\frac{u_{n}D_{n}U_{n}}{a+n}+\zeta_{n+1},
\tag{D.5}
$$

*where $D_{n}$ is predictable with $\|D_{n}\|\leq L$, $\zeta_{n+1}$ is a martingale difference with a fixed deterministic norm bound, and ([D.1](#A4.E1)) holds. If $U_{0}$ has finite fourth moment, then*

<a id="A4.E6"></a>

$$
E\|U_{n}\|^{4}\leq C(n+1)^{2}.
\tag{D.6}
$$

**Proof.**

Let $N$ be dyadic and set $Z_{j}=\sum_{i=N}^{j-1}\zeta_{i+1}$. Summing ([D.5](#A4.E5)), using the budget, and taking the maximum over the block gives the pathwise inequality

<a id="A4.E7"></a>

$$
\sup_{N\leq j\leq 2N}\|U_{j}\|\leq\|U_{N}\|+\sup_{N\leq j\leq 2N}\|Z_{j}\|+\delta_{N}\sup_{N\leq j\leq 2N}\|U_{j}\|,\qquad\delta_{N}=\frac{Lm(2N)}{a+N}\longrightarrow 0.
\tag{D.7}
$$

A bounded-increment Hilbert martingale has

<a id="A4.E8"></a>

$$
\left\|\sup_{N\leq j\leq 2N}\|Z_{j}\|\right\|_{L^{4}}\leq CN^{1/2}.
\tag{D.8}
$$

Summing the increment bound ([A.17](#A1.E17)) across $N\leq i<2N$ with $E\|Z_{i}\|^{2}\leq C(i-N)$ gives $E\|Z_{2N}\|^{4}\leq CN^{2}$, and Doob’s $L^{4}$ maximal inequality applied to the nonnegative submartingale $\|Z_{j}\|$ yields ([D.8](#A4.E8)).

Since $\delta_{N}\to 0$, we have $\delta_{N}<1$ for all sufficiently large dyadic $N$, and rearranging ([D.7](#A4.E7)) gives $\sup_{N\leq j\leq 2N}\|U_{j}\|\leq(1-\delta_{N})^{-1}(\|U_{N}\|+\sup_{N\leq j\leq 2N}\|Z_{j}\|)$. Setting $v_{k}=\|U_{2^{k}}\|_{L^{4}}/2^{k/2}$, the $L^{4}$ triangle inequality and ([D.8](#A4.E8)) give

<a id="A4.E9"></a>

$$
v_{k+1}\leq\frac{v_{k}+C}{2^{1/2}(1-\delta_{2^{k}})}.
\tag{D.9}
$$

Because $2^{-1/2}(1-\delta_{2^{k}})^{-1}<1$ for all sufficiently large $k$, we obtain $\sup_{k}v_{k}<\infty$, and applying ([D.7](#A4.E7)) within each dyadic block $[2^{k},2^{k+1}]$ establishes ([D.6](#A4.E6)) after absorbing finitely many initial indices into $C$. ∎

<a id="A4.SS3"></a>

### D.3 Learning and lifetime error exceedances

Under the operator criterion in Equation (6.5) of the main paper, set $U_{n}=(a+n)\Delta_{n}$ with $\Delta_{n}=Q_{n}\Psi-P\Psi$ as above, and $\zeta_{n+1}=K_{n}\Psi(X_{n+1})-PK_{n}\Psi$. Because $K_{n}$ is a Markov kernel and $\sup_{x}\|\Psi(x)\|_{\mathcal{H}_{0}}\leq B$, $\zeta_{n+1}$ is an external Hilbert martingale difference of norm at most $2B$. Since $Q_{n}K_{n}=Q_{n}$ and $(P-Q_{n})(E)=0$, applying Equation (6.5) of the main paper to $\nu=P-Q_{n}$ gives

$$
PK_{n}\Psi-Q_{n}\Psi=(P-Q_{n})\{(1-u_{n})I+u_{n}M_{n}\}\Psi=-\bigl{\{}I-u_{n}(I-L_{n})\bigr{\}}\Delta_{n},
$$

and hence $E_{P}(\Delta_{n+1}\mid\mathcal{F}_{n})=\{I-\gamma_{n+1}+\gamma_{n+1}u_{n}(I-L_{n})\}\Delta_{n}$. Multiplying by $a+n+1$ yields the exact perturbation recursion

<a id="A4.E10"></a>

$$
U_{n+1}=U_{n}+\frac{u_{n}(I-L_{n})U_{n}}{a+n}+\zeta_{n+1},
\tag{D.10}
$$

which reduces in the refresh family ([D.2](#A4.E2)) ($L_{n}=0$, $\xi_{n+1}=\Phi(X_{n+1})-P\Phi$) to

<a id="A4.E11"></a>

$$
U_{n+1}=U_{n}+\frac{u_{n}U_{n}}{a+n}+(1-u_{n})\xi_{n+1},
\tag{D.11}
$$

and in the finite-state and countable symmetric Metropolis–Hastings families ($\Psi(x)=e_{x}$, $L_{n}=M_{n}^{T}$) to $\zeta_{n+1}=K_{n}^{T}(e_{X_{n+1}}-p)$. Because $\|I-L_{n}\|_{\mathcal{H}_{0}\to\mathcal{H}_{0}}\leq 1+L$ deterministically on every history and $\|U_{0}\|\leq 2aB$, [Lemma D.1](#A4.Thmtheorem1) applies directly to ([D.10](#A4.E10)). Division by $(a+n)^{4}$ gives the fourth-moment bound in ([D.4](#A4.E4)), and Cauchy–Schwarz gives the second-moment bound.

For scalar sample means, finiteness of the expected count at every positive threshold is complete convergence (Hsu and Robbins, [1947](#bib.bib41), Section 2(iii)). For i.i.d. observations of finite variance, Müller ([1972](#bib.bib53), Corollary 5.7) gives the limit law of $\varepsilon^{2}N_{\varepsilon}(e)$ as $\varepsilon\downarrow 0$ (after scaling for positive variance), and $\varepsilon^{2}E_{P}N_{\varepsilon}(e)$ tends to the variance (Heyde, [1975](#bib.bib37), p. 173). For a fixed estimator satisfying a uniform approximation condition, Hjort and Fenstad ([1992](#bib.bib39), Sections 7A–B) give a limit in distribution for the scaled count (their count is $Q_{\varepsilon}$), compute the mean of that limit, and state without proof that the scaled expected counts converge to that mean under conditions simpler than those of their Section 6. Here we need a bound on the expectation itself at every threshold, uniform over $P$ and the admissible adaptive policies and valid in Hilbert space.

Hutter ([2003](#bib.bib42), Section 2.1) bounds the expected number of deviations above $\varepsilon$ by the sum of mean squared errors divided by $\varepsilon^{2}$. Here the bound on $E_{P}e_{n}^{2}$ is of order $(n+1)^{-1}$ and need not be summable. We recover the same order in $\varepsilon$ by splitting the fourth-moment bound at the time scale $\varepsilon^{-2}$.

Because $e_{n}\leq 2B$, $N_{\varepsilon}(e)=0$ for $\varepsilon\geq 2B$, and for every $\varepsilon>0$,

<a id="A4.E12"></a>

$$
E_{P}N_{\varepsilon}(e)\leq\sum_{n\geq 0}\min\left\{1,\frac{C}{\varepsilon^{4}(n+1)^{2}}\right\}\leq C^{\prime}\varepsilon^{-2}.
\tag{D.12}
$$

Splitting the sum at order $\varepsilon^{-2}$ proves the last inequality. The finite-horizon bound up to time $N$ is $C\min\{N,\varepsilon^{-2}\}$. This argument also proves $e_{n}\to 0$ almost surely (on $E=\mathbb{N}_{0}$ with $\Psi(x)=e_{x}\in\ell^{2}(\mathbb{N}_{0})$, coordinatewise convergence of probability vectors also gives $\|q_{n}-p\|_{1}\to 0$). The fourth moment is needed for this deduction: the second-moment estimate alone would give a divergent harmonic bound for the lifetime error exceedance count.

For finite-state Hellinger distance on $E=\{1,\ldots,d\}$,

<a id="A4.E13"></a>

$$
h^{2}(p,q)=\frac{1}{2}\sum_{j}\frac{(p_{j}-q_{j})^{2}}{(p_{j}^{1/2}+q_{j}^{1/2})^{2}}\leq\frac{\|p-q\|_{2}^{2}}{2b}\quad\text{when }\min_{j}p_{j}\geq b.
\tag{D.13}
$$

Squaring ([D.13](#A4.E13)) when $\min_{j}p_{j}\geq b>0$ gives $E_{P}h^{4}(p,q_{n})\leq(4b^{2})^{-1}E_{P}\|p-q_{n}\|_{2}^{4}\leq C_{b}(n+1)^{-2}$, which proves the stated Hellinger exceedance bound by the summation in ([D.12](#A4.E12)), whereas on general and countable spaces ([D.4](#A4.E4)) controls exceedances in the declared Hilbert feature norm.

##### Small-threshold exceedance limit for a fixed sampling law

The nonasymptotic estimate ([D.12](#A4.E12)) holds at every threshold $\varepsilon>0$ uniformly over $P$, $Q_{0}$, and admissible adaptive policies. At a fixed external i.i.d. sampling law $P$ and $a>0$, the adaptive policies also retain the sample mean’s small-threshold exceedance limit law and exact asymptotic constant. Let $\Phi:E\to\mathcal{H}$ be a bounded Borel feature into a separable real Hilbert space $\mathcal{H}$ ($\sup_{x}\|\Phi(x)\|_{\mathcal{H}}\leq B_{\Phi}<\infty$) and define the lifetime feature-norm exceedance count

$$
N_{\varepsilon}(\Phi)=\sum_{n\geq 0}1\bigl{\{}\|Q_{n}\Phi-P\Phi\|_{\mathcal{H}}>\varepsilon\bigr{\}}\qquad(\varepsilon>0),
$$

which coincides with $N_{\varepsilon}(e)$ when $\Phi=\Psi$. Suppose that predictable $Q_{i}$-invariant mixtures $K_{i}=(1-u_{i})I+u_{i}M_{i}$ obey the every-history budget ([D.1](#A4.E1)) in either of two regimes: (i) Equation (6.5) of the main paper holds for bounded $\Psi:E\to\mathcal{H}_{0}$ with $\Phi=c_{0}+T\Psi$ and $m(n)=o(n)$, or (ii) $(M_{i})$ are arbitrary predictable $Q_{i}$-invariant kernels and $m(n)=o(n^{1/2})$. Let $(B_{t})_{t\geq 0}$ be a continuous centered $\mathcal{H}$-valued Brownian motion with time-one covariance $C_{\Phi}(P)$ (no variance floor is required; when $C_{\Phi}(P)=0$, $B_{t}\equiv 0$). Then, as $\varepsilon\downarrow 0$,

$$
\displaystyle\varepsilon^{2}N_{\varepsilon}(\Phi)\Longrightarrow\int_{0}^{\infty}1\{\|B_{t}\|_{\mathcal{H}}>t\}\,dt,
$$

$$
\displaystyle\varepsilon^{2}E_{P}N_{\varepsilon}(\Phi)\longrightarrow\operatorname{tr}C_{\Phi}(P)=E\int_{0}^{\infty}1\{\|B_{t}\|_{\mathcal{H}}>t\}\,dt.
$$

Including $n=0$ changes $\varepsilon^{2}N_{\varepsilon}(\Phi)$ by at most $\varepsilon^{2}$. For scalar sample means, the nondegenerate limit law is that of Müller ([1972](#bib.bib53), Corollary 5.7), and the limit of $\varepsilon^{2}E_{P}N_{\varepsilon}(\Phi)$ is that of Heyde ([1975](#bib.bib37), p. 173). In regime (ii), the pathwise bound ([D.22](#A4.E22)) verifies the uniform approximation condition of Hjort and Fenstad ([1992](#bib.bib39), (2.6)–(2.7)), so for $\mathcal{H}=\mathbb{R}^{p}$ and nonsingular $C_{\Phi}(P)$ the limiting count law follows from their Section 7B. The proof below uses approximation by the sample mean only at each fixed time, as ([D.17](#A4.E17)) supplies in regime (i). It covers Hilbert-valued features and singular or zero $C_{\Phi}(P)$, and it proves convergence of expectations, which Hjort and Fenstad ([1992](#bib.bib39), Section 7B) state without proof for a fixed estimator, from the fourth-moment tail bound.

To prove both limits, verify first that both regimes supply $n^{1/2}(Q_{n}-\mathbb{P}_{n})\Phi\to 0$ in $P^{\infty}$-probability and a constant $M<\infty$ with $\sup_{n\geq 1}n^{2}E_{P}\|Q_{n}\Phi-P\Phi\|_{\mathcal{H}}^{4}\leq M$. In regime (i), these follow from ([D.17](#A4.E17)) and the fourth-moment bound in ([D.4](#A4.E4)) (using $\|Q_{n}\Phi-P\Phi\|_{\mathcal{H}}\leq\|T\|e_{n}$). In regime (ii), the pathwise displacement bound ([D.22](#A4.E22)) gives $n^{1/2}\|(Q_{n}-\mathbb{P}_{n})\Phi\|_{\mathcal{H}}\leq 2B_{\Phi}n^{1/2}\{a+m(n)\}/(a+n)\to 0$, and combining its fourth power with the i.i.d. empirical fourth-moment bound $E_{P}\|\mathbb{P}_{n}\Phi-P\Phi\|_{\mathcal{H}}^{4}\leq 48B_{\Phi}^{4}n^{-2}$ yields the same uniform $O(n^{-2})$ fourth-moment bound. Both ([D.17](#A4.E17)) and ([D.22](#A4.E22)) are proved below without using the present limits.

Set $n_{\varepsilon}(t)=\lceil t/\varepsilon^{2}\rceil$ for $t>0$, so that

$$
\displaystyle\varepsilon^{2}N_{\varepsilon}(\Phi)=\varepsilon^{2}1\{\|Q_{0}\Phi-P\Phi\|_{\mathcal{H}}>\varepsilon\}
$$

$$
\displaystyle\quad+\int_{0}^{\infty}1\bigl{\{}\|Q_{n_{\varepsilon}(t)}\Phi-P\Phi\|_{\mathcal{H}}>\varepsilon\bigr{\}}\,dt.
$$

Write $A_{\varepsilon,d,D}$ and $A_{d,D}$ for the integrals over $[d,D]$ ($0<d<D<\infty$) of $1\{\|Q_{n_{\varepsilon}(t)}\Phi-P\Phi\|_{\mathcal{H}}>\varepsilon\}$ and $1\{\|B_{t}\|_{\mathcal{H}}>t\}$, respectively, and $A=\int_{0}^{\infty}1\{\|B_{t}\|_{\mathcal{H}}>t\}\,dt$. For each $t>0$, $B_{t}$ has the same law as $t^{1/2}B_{1}$, so $\Pr(\|B_{t}\|_{\mathcal{H}}>t)=\Pr(\|B_{1}\|_{\mathcal{H}}^{2}>t)$ and Tonelli’s theorem gives

$$
EA=\int_{0}^{\infty}\Pr(\|B_{1}\|_{\mathcal{H}}^{2}>t)\,dt=E\|B_{1}\|_{\mathcal{H}}^{2}=\operatorname{tr}C_{\Phi}(P).
$$

Likewise, Fubini’s theorem yields $\int_{d}^{D}\Pr(\|B_{t}\|_{\mathcal{H}}=t)\,dt=\int_{d}^{D}\Pr(\|B_{1}\|_{\mathcal{H}}^{2}=t)\,dt=0$, so $\Pr(\|B_{t}\|_{\mathcal{H}}=t)=0$ for Lebesgue-almost every $t\in[d,D]$ even when $C_{\Phi}(P)$ is singular or zero. Fix an integer $k\geq 1$ and any $t_{1},\ldots,t_{k}\in[d,D]$, and put $n_{j}=n_{\varepsilon}(t_{j})$. Writing

$$
\displaystyle\varepsilon n_{j}(Q_{n_{j}}\Phi-P\Phi)=\varepsilon\sum_{i=1}^{n_{j}}\{\Phi(X_{i})-P\Phi\}
$$

$$
\displaystyle\quad+(\varepsilon^{2}n_{j})^{1/2}n_{j}^{1/2}(Q_{n_{j}}-\mathbb{P}_{n_{j}})\Phi,
$$

decomposing the empirical sums into independent blocks across the ordered distinct values of $\{t_{1},\ldots,t_{k}\}$, and applying the bounded Hilbert central limit theorem together with $\varepsilon^{2}n_{j}\to t_{j}$ and empirical tracking give $(\varepsilon n_{j}\|Q_{n_{j}}\Phi-P\Phi\|_{\mathcal{H}}-\varepsilon^{2}n_{j})_{j=1}^{k}\Rightarrow(\|B_{t_{j}}\|_{\mathcal{H}}-t_{j})_{j=1}^{k}$ in $\mathbb{R}^{k}$. Because the orthant $(0,\infty)^{k}$ has boundary contained in $\bigcup_{j=1}^{k}\{z_{j}=0\}$, the portmanteau theorem implies

$$
P^{\infty}\!\left(\bigcap_{j=1}^{k}\bigl{\{}\|Q_{n_{j}}\Phi-P\Phi\|_{\mathcal{H}}>\varepsilon\bigr{\}}\right)\longrightarrow\Pr\!\left(\bigcap_{j=1}^{k}\bigl{\{}\|B_{t_{j}}\|_{\mathcal{H}}>t_{j}\bigr{\}}\right)
$$

for Lebesgue-almost every $(t_{1},\ldots,t_{k})\in[d,D]^{k}$. Integrating over $[d,D]^{k}$ by Fubini and bounded convergence yields $E_{P}(A_{\varepsilon,d,D}^{k})\to E(A_{d,D}^{k})$ for every integer $k\geq 1$. Since $A_{\varepsilon,d,D}$ and $A_{d,D}$ take values in $[0,D-d]$, polynomial approximation gives $A_{\varepsilon,d,D}\Rightarrow A_{d,D}$ and $E_{P}A_{\varepsilon,d,D}\to EA_{d,D}$ as $\varepsilon\downarrow 0$.

Finally, the omitted lower tail plus $n=0$ contributes at most $d+\varepsilon^{2}$ to $\varepsilon^{2}N_{\varepsilon}(\Phi)$ (and at most $d$ to $A$), while Markov’s inequality and the fourth-moment bound give $P^{\infty}(\|Q_{n_{\varepsilon}(t)}\Phi-P\Phi\|_{\mathcal{H}}>\varepsilon)\leq
M/(\varepsilon^{4}n_{\varepsilon}(t)^{2})\leq M/t^{2}$ for $t>0$ and hence upper-tail expectation at most $\int_{D}^{\infty}Mt^{-2}\,dt=M/D$ (and $E\{(\|B_{1}\|_{\mathcal{H}}^{2}-D)_{+}\}\to 0$ for $A$). Thus

$$
\displaystyle E_{P}\bigl{|}\varepsilon^{2}N_{\varepsilon}(\Phi)-A_{\varepsilon,d,D}\bigr{|}\leq d+\varepsilon^{2}+M/D,
$$

$$
\displaystyle E|A-A_{d,D}|\leq d+E\bigl{\{}(\|B_{1}\|_{\mathcal{H}}^{2}-D)_{+}\bigr{\}}.
$$

Comparing expectations directly, and comparing $E_{P}g\{\varepsilon^{2}N_{\varepsilon}(\Phi)\}$ with $Eg(A)$ for any bounded Lipschitz $g:\mathbb{R}\to\mathbb{R}$, then letting $\varepsilon\downarrow 0$ followed by $d\downarrow 0$ and $D\to\infty$, establishes both $\varepsilon^{2}E_{P}N_{\varepsilon}(\Phi)\to\operatorname{tr}C_{\Phi}(P)$ and $\varepsilon^{2}N_{\varepsilon}(\Phi)\Rightarrow A$.

<a id="A4.SS4"></a>

### D.4 Lifetime error exceedances and adaptive intervention overlap

In converting counts to cumulative loss, Dann, Lattimore and Brunskill ([2017](#bib.bib22), proof of Theorem A.1) split an integral of exceedance counts at a threshold. Here the total weight above each threshold is bounded both by the budget and, since $u_{i}\leq 1$, by the count itself. Thus pathwise

<a id="A4.E14"></a>

$$
S_{n}^{\mathrm{int}}=\int_{0}^{1}\sum_{i<n}1\{u_{i}>t\}\,dt,\qquad\sum_{i<n}u_{i}e_{i}\leq\int_{0}^{\infty}\min\{m(n),N_{t}(e)\}\,dt.
\tag{D.14}
$$

Inequality ([D.12](#A4.E12)) holds for every $t>0$, with $N_{t}(e)=0$ for $t\geq 2B$. Thus Tonelli and the elementary integral of $\min\{m,Ct^{-2}\}$ give

<a id="A4.E15"></a>

$$
E_{P}\sum_{i<n}u_{i}e_{i}\leq 2\{Cm(n)\}^{1/2}.
\tag{D.15}
$$

The bound in ([D.15](#A4.E15)) holds even when the weights $u_{i}$ are chosen adaptively from $\mathcal{F}_{i}$ and concentrate on steps where $e_{i}$ is large.

Multiplying the update by $a+i+1$ and summing yields

<a id="A4.E16"></a>

$$
(a+n)Q_{n}=aQ_{0}+\sum_{i<n}\delta_{X_{i+1}}+\sum_{i<n}\{K_{i}(X_{i+1},\cdot)-\delta_{X_{i+1}}\}.
\tag{D.16}
$$

Integrating $\Psi$ against $K_{i}(X_{i+1},\cdot)-\delta_{X_{i+1}}=u_{i}\{M_{i}(X_{i+1},\cdot)-\delta_{X_{i+1}}\}$, invariance $Q_{i}(M_{i}-I)=0$ and Equation (6.5) of the main paper give conditional drift

$$
u_{i}P(M_{i}-I)\Psi=u_{i}(P-Q_{i})(M_{i}-I)\Psi=u_{i}(I-L_{i})\Delta_{i},
$$

whose norm is at most $\Lambda u_{i}e_{i}$ with $\Lambda=1+L$, while the centered correction $M_{n}^{\mathrm{mart}}:=\sum_{i<n}u_{i}\{(M_{i}-I)\Psi(X_{i+1})-P(M_{i}-I)\Psi\}$ is a sum of bounded Hilbert martingale differences of conditional second moment at most $\beta^{2}u_{i}^{2}\leq\beta^{2}u_{i}$ ($\beta:=2B$). To obtain an explicit $L^{2}$ bound directly from ([D.10](#A4.E10)) with sharp gap dependence (without relying on fourth moments or dyadic maximal blocks), put $t_{i}=a+i$ and for this estimate replace sublinearity by the following condition. Suppose there exist $0\leq\rho<1$ and an integer $N\geq 1$ with $t_{N}=a+N\geq 2$ such that $2\Lambda S_{i}^{\mathrm{int}}\leq\rho t_{i}$ on every history for all $i\geq N$ (which holds for every sublinear budget $m(i)=o(i)$ at any $\rho\in(0,1)$ for large enough $N$, and for any linear budget $m(i)\leq\lambda i$ with $2\Lambda\lambda<1$ at $\rho=2\Lambda\lambda$ and $N=\max\{1,\lceil 2-a\rceil\}$). Set

$$
D:=\max\!\left\{\frac{t_{N}^{2}}{t_{N}-1},\;\frac{1}{1-\rho}\right\},\qquad w_{i}:=\exp\!\left(-\frac{2\Lambda S_{i}^{\mathrm{int}}}{t_{i}}\right),\qquad Y_{i}:=w_{i}\|U_{i}\|^{2}.
$$

For every $i\geq N$, $e^{-\rho}\leq w_{i}\leq 1$, and $S_{i+1}^{\mathrm{int}}=S_{i}^{\mathrm{int}}+u_{i}$ makes $w_{i+1}$ $\mathcal{F}_{i}$-measurable. Applying $\log(1+x)\leq x$ at $x=\Lambda u_{i}/t_{i}$ produces an exact next-prefix cancellation:

$$
\log\!\left\{\frac{w_{i+1}}{w_{i}}\Bigl{(}1+\frac{\Lambda u_{i}}{t_{i}}\Bigr{)}^{2}\right\}\leq-\frac{2\Lambda S_{i+1}^{\mathrm{int}}}{t_{i+1}}+\frac{2\Lambda(S_{i}^{\mathrm{int}}+u_{i})}{t_{i}}=\frac{2\Lambda S_{i+1}^{\mathrm{int}}}{t_{i}t_{i+1}}\leq\frac{\rho}{t_{i}},
$$

using the slope bound at $i+1>N$. Because $U_{i+1}=U_{i}+u_{i}(I-L_{i})U_{i}/t_{i}+\zeta_{i+1}$ with $\|\zeta_{i+1}\|\leq\beta$, conditional orthogonality and $w_{i+1}\leq 1$ give $E_{P}(Y_{i+1}\mid\mathcal{F}_{i})\leq\exp(\rho/t_{i})Y_{i}+\beta^{2}$ for all $i\geq N$. For any $t\geq 2$, $e^{1/t}\leq(1-1/t)^{-1}=t/(t-1)$, so convexity of $\rho\mapsto(t-1)e^{\rho/t}$ on $[0,1]$ yields $(t-1)e^{\rho/t}\leq t-1+\rho$. Since $E_{P}Y_{N}\leq\beta^{2}t_{N}^{2}\leq\beta^{2}D(t_{N}-1)$ and $1\leq D(1-\rho)$, induction yields $E_{P}Y_{i}\leq\beta^{2}D(t_{i}-1)$ for every $i\geq N$.

Fix $n\geq 1$, put $r_{n}=\min\{m(n),n\}$ (so $S_{n}^{\mathrm{int}}\leq r_{n}$ pathwise) and $j=\max(N,\lceil r_{n}\rceil)$, and split $\sum_{i=0}^{n-1}u_{i}e_{i}$ into three ranges. (i) On $0\leq i<\min(n,N)$, $e_{i}\leq\beta$ gives $\sum_{i=0}^{\min(n,N)-1}u_{i}e_{i}\leq\beta\min(N,r_{n})\leq\beta(Nr_{n})^{1/2}$ pathwise. (ii) On $N\leq i<\min(n,j)$ (nonempty only when $j=\lceil r_{n}\rceil>N\geq 1$, so $j-1<r_{n}$), we have $w_{i}\geq e^{-\rho}$ and $(t_{i}-1)/t_{i}^{2}<1/t_{i}<1/i$, so $\|e_{i}\|_{L^{2}(P^{\infty})}\leq\beta(e^{\rho}D/i)^{1/2}$; Minkowski’s inequality and $\sum_{i=N}^{j-1}i^{-1/2}\leq\int_{0}^{j-1}x^{-1/2}\,dx=2(j-1)^{1/2}<2r_{n}^{1/2}$ give $\|\sum_{i=N}^{\min(n,j)-1}u_{i}e_{i}\|_{L^{2}(P^{\infty})}\leq 2\beta(e^{\rho}Dr_{n})^{1/2}$. (iii) On $j\leq i<n$ (when $n>j$), $t_{i}\geq 2$ gives $e^{\rho/t_{i}}\leq e^{1/t_{i}}\leq t_{i}/(t_{i}-1)\leq 1+2/t_{i}<(t_{i+1}/t_{i})^{2}$, so dividing $E_{P}(Y_{i+1}\mid\mathcal{F}_{i})\leq e^{\rho/t_{i}}Y_{i}+\beta^{2}$ by $t_{i+1}^{2}$ yields $E_{P}(Y_{i+1}/t_{i+1}^{2}\mid\mathcal{F}_{i})\leq Y_{i}/t_{i}^{2}+\beta^{2}/t_{i+1}^{2}$. Multiplying by the $\mathcal{F}_{i}$-measurable nonnegative factor $r_{n}-S_{i+1}^{\mathrm{int}}$, taking expectations, and telescoping over $j\leq i<n$ give

$$
\sum_{i=j}^{n-1}E_{P}\!\left(\frac{u_{i}Y_{i}}{t_{i}^{2}}\right)\leq E_{P}\!\left\{\frac{(r_{n}-S_{j}^{\mathrm{int}})Y_{j}}{t_{j}^{2}}\right\}+r_{n}\beta^{2}\sum_{i=j}^{n-1}\frac{1}{t_{i+1}^{2}}\leq\frac{r_{n}\beta^{2}(D+1)}{t_{j}},
$$

using $E_{P}Y_{j}\leq\beta^{2}Dt_{j}$ and $\sum_{i=j}^{n-1}t_{i+1}^{-2}<\sum_{i=j}^{n-1}(t_{i}t_{i+1})^{-1}<t_{j}^{-1}$. Since $w_{i}\geq e^{-\rho}$, $\sum_{i=j}^{n-1}u_{i}\leq r_{n}$, and $t_{j}>j\geq r_{n}$, pathwise Cauchy–Schwarz yields

$$
E_{P}\!\left(\sum_{i=j}^{n-1}u_{i}e_{i}\right)^{2}\leq r_{n}\sum_{i=j}^{n-1}E_{P}(u_{i}e_{i}^{2})\leq e^{\rho}r_{n}\sum_{i=j}^{n-1}E_{P}\!\left(\frac{u_{i}Y_{i}}{t_{i}^{2}}\right)\leq e^{\rho}\beta^{2}(D+1)r_{n}.
$$

Combining the three drift ranges with $\|a(Q_{0}\Psi-\mathbb{P}_{n}\Psi)\|\leq\beta a$ and martingale orthogonality $E_{P}\|M_{n}^{\mathrm{mart}}\|^{2}\leq\beta^{2}E_{P}(S_{n}^{\mathrm{int}})\leq\beta^{2}r_{n}$ in ([D.16](#A4.E16)) by Minkowski’s inequality gives, for every $n\geq 1$ and $\Phi(x)=c_{0}+T\Psi(x)$,

<a id="A4.E17"></a>

$$
\displaystyle\Bigl{[}E_{P}\left\|n^{1/2}\{\mu_{\Phi}(Q_{n})-\mu_{\Phi}(\mathbb{P}_{n})\}\right\|^{2}\Bigr{]}^{1/2}
$$

$$
\displaystyle\quad\leq\frac{2B\|T\|n^{1/2}}{a+n}\Bigl{[}a+\bigl{\{}1+\Lambda\bigl{(}N^{1/2}+2(e^{\rho}D)^{1/2}+\{e^{\rho}(D+1)\}^{1/2}\bigr{)}\bigr{\}}r_{n}^{1/2}\Bigr{]},
\tag{D.17}
$$

uniformly over $Q_{0}$, $P$, and all admissible predictable policies, with explicit scaling of order $(a+N)^{1/2}+(1-\rho)^{-1/2}$.

Under a strict linear slope $2\Lambda m(i)\leq\rho(a+i)$ ($i\geq N$, $0\leq\rho<1$), ([D.17](#A4.E17)) keeps the $n^{1/2}$-scale $L^{2}(P^{\infty})$ centering error uniformly $O(1)$ without forcing it to vanish or producing calibration. Indeed, for constant refresh $u_{i}\equiv u\in(0,1/2)$ ($c=1-u\in(1/2,1)$, $L=0$, $Q_{0}=P$, $\operatorname{Var}_{P}(f)=v>0$), iterating the linear recursion gives $Q_{n}f-Pf=\sum_{i=0}^{n-1}\alpha_{n,i}\{f(X_{i+1})-Pf\}$ with observation weights $\alpha_{n,i}=\{c/(a+i+1)\}\prod_{k=i+1}^{n-1}\{1-c/(a+k+1)\}$ summing to $1-\prod_{i=0}^{n-1}\{1-c/(a+i+1)\}\to 1$; independence therefore gives $n\operatorname{Cov}_{P}(Q_{n}f,\mathbb{P}_{n}f)=v\sum_{i=0}^{n-1}\alpha_{n,i}\to
v$, which together with $n\operatorname{Var}_{P}(Q_{n}f)\to vc^{2}/(2c-1)=v(1-u)^{2}/(1-2u)$ from [Section D.8](#A4.SS8) yields $nE_{P}\{(Q_{n}f-\mathbb{P}_{n}f)^{2}\}\to vu^{2}/(1-2u)>0$ (and $(v/4)\log n+O(1)$ at the boundary $u=1/2$, showing why the bound depends on $(1-\rho)^{-1/2}$).

At the critical linear slope $2(1+L)\lambda=1$, a short binary construction shows that bounded $n^{1/2}$-scale $L^{2}(P^{\infty})$ centering error fails across the entire range $0\leq L\leq 1$ (we make no necessity assertion here for $L>1$). Take $E=\{-1,+1\}$, $P=\operatorname{Unif}\{-1,+1\}$, $\Psi(y)=\Phi(y)=y$ ($B=1$), $a>0$, arbitrary $Q_{0}$, and constant weight $u_{i}\equiv u:=\{2(1+L)\}^{-1}\in[1/4,1/2]$. Writing $q_{i}=Q_{i}\Psi\in[-1,1]$ and $\ell_{i}=\min\{L,(1-|q_{i}|)/(1+|q_{i}|)\}\in[0,L]$, define $M_{i}(y,\cdot)=(1+\ell_{i})Q_{i}-\ell_{i}\delta_{y}$. Because $(1+\ell_{i})(1-|q_{i}|)/2\geq\ell_{i}$, every row of $M_{i}$ is a probability vector on every history, $Q_{i}M_{i}=Q_{i}$, and $(\nu M_{i})\Psi=-\ell_{i}(\nu\Psi)$ gives operator norm $|L_{i}|=\ell_{i}\leq L$. Putting $c_{i}=1-u(1+\ell_{i})\in[1/2,1)$, the mean updates by $q_{i+1}=\alpha_{i}q_{i}+\delta_{i}X_{i+1}$ with $\alpha_{i}=1-c_{i}/(t_{i}+1)$ and $\delta_{i}=c_{i}/(t_{i}+1)$, where $L\leq 1$ implies $0\leq c_{i}-1/2=u(L-\ell_{i})\leq 2u|q_{i}|\leq|q_{i}|$. Independence of $X_{i+1}$ gives

$$
(t_{i}+1)E_{P}(q_{i+1}^{2}\mid\mathcal{F}_{i})-t_{i}q_{i}^{2}=(1-2c_{i})q_{i}^{2}+\frac{c_{i}^{2}(1+q_{i}^{2})}{t_{i}+1}\leq\frac{2}{t_{i}+1},
$$

so summing yields $E_{P}(q_{i}^{2})=O\{t_{i}^{-1}\log(i+2)\}$. For the fourth moment, expanding $E_{P}(q_{i+1}^{4}\mid\mathcal{F}_{i})=\alpha_{i}^{4}q_{i}^{4}+6\alpha_{i}^{2}\delta_{i}^{2}q_{i}^{2}+\delta_{i}^{4}$ and using $(t_{i}+1)^{2}\alpha_{i}^{4}\leq(t_{i}+1/2)^{4}/(t_{i}+1)^{2}<t_{i}^{2}+1/2$ (valid for all $t_{i}>0$ since $c_{i}\geq 1/2$) and $q_{i}^{4}\leq q_{i}^{2}$ give

$$
(t_{i}+1)^{2}E_{P}(q_{i+1}^{4}\mid\mathcal{F}_{i})\leq t_{i}^{2}q_{i}^{4}+7q_{i}^{2}+\frac{1}{(t_{i}+1)^{2}},
$$

whence $E_{P}(q_{i}^{4})=O\{t_{i}^{-2}\log^{2}(i+2)\}$. By Hölder’s inequality, both $E_{P}|q_{i}|^{3}\leq(E_{P}q_{i}^{4})^{3/4}$ and $E_{P}|q_{i}|/(t_{i}+1)\leq(E_{P}q_{i}^{2})^{1/2}/(t_{i}+1)$ are summable over $i\geq 0$. Because $0\leq(2c_{i}-1)q_{i}^{2}\leq 2|q_{i}|^{3}$ and $0\leq c_{i}^{2}(1+q_{i}^{2})-1/4\leq 3|q_{i}|$, the exact second-moment difference satisfies $(t_{i}+1)E_{P}(q_{i+1}^{2})-t_{i}E_{P}(q_{i}^{2})=\{4(t_{i}+1)\}^{-1}+O(E_{P}|q_{i}|^{3}+E_{P}|q_{i}|/(t_{i}+1))$, giving $t_{n}E_{P}(q_{n}^{2})=\frac{1}{4}\log n+O(1)$ and hence unbounded $nE_{P}\{(q_{n}-\mathbb{P}_{n}\Psi)^{2}\}=\frac{1}{4}\log n+O\{(\log n)^{1/2}\}$.

Under the sublinear budget $m(n)=o(n)$, $r_{n}/n\leq m(n)/n\to 0$ in ([D.17](#A4.E17)) sends the $n^{1/2}$-scale $L^{2}(P^{\infty})$ centering error to zero and proves Equation (6.6) of the main paper; sublinearity also remains required below for $\Omega_{n}\to 0$, trace-covariance consistency, and the conditional Gaussian and coverage limits. The bounded Hilbert-valued empirical central limit theorem then establishes $n^{1/2}(Q_{n}\Phi-P\Phi)\Rightarrow N_{\mathcal{H}}\{0,C_{\Phi}(P)\}$.

To see that the $\{m(n)/n\}^{1/2}$ centering rate in ([D.17](#A4.E17)) is sharp even in $L^{1}(P^{\infty})$, let $R(0)=0$ and let $R(n)=o(n)$ be any nondecreasing integer budget with increments $u_{i}=R(i+1)-R(i)\in\{0,1\}$. On $E=\{0,1\}$ take $P=Q_{0}=\operatorname{Bernoulli}(1/2)$, $f(x)=\Psi(x)=\Phi(x)=x$, and $M_{i}(x,\cdot)=Q_{i}$ ($L=0$). The $R(n)$ refresh steps leave the opinion unchanged. Given the observations at all other steps, $Q_{n}f$ is fixed, so

$$
n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)=C_{n}-n^{-1/2}W_{n},\qquad W_{n}=\sum_{i<n:\,u_{i}=1}(X_{i+1}-1/2),
$$

where $C_{n}$ is fixed conditionally and $W_{n}$ is an independent symmetric sum. Symmetry and convexity give $E|W_{n}+c|\geq E|W_{n}|$ for every constant $c$. For $r=R(n)>0$, summing the positive half of the centered binomial law gives $E|W_{n}|=r2^{-r}\binom{r-1}{\lfloor(r-1)/2\rfloor}$. Indeed the sum telescopes by $(2j-r)\binom{r}{j}=r\{\binom{r-1}{j-1}-\binom{r-1}{j}\}$. Using $4^{-k}\binom{2k}{k}\geq(4k)^{-1/2}$ for $k\geq 1$ (by induction) for even and odd $r$, and treating $r=0,1$ directly, gives

$$
\|n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\|_{L^{2}(P^{\infty})}\geq\|n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)\|_{L^{1}(P^{\infty})}\geq n^{-1/2}E|W_{n}|\geq 2^{-3/2}\{R(n)/n\}^{1/2}.
$$

More generally, if a separate learning theorem supplies $EN_{t}(e)\leq At^{-\kappa}$, $\kappa>1$, the same proof gives

<a id="A4.E18"></a>

$$
E\sum_{i<n}u_{i}e_{i}\leq\frac{\kappa}{\kappa-1}A^{1/\kappa}m(n)^{1-1/\kappa}.
\tag{D.18}
$$

This gives the general power-tail form of the exceedance-overlap bound ([D.15](#A4.E15)); for the verified exponent $\kappa=2$, every sublinear intervention budget suffices.

<a id="A4.SS5"></a>

### D.5 Conditional terminal calibration

Under predictive continuation, $\mu_{\Phi}(Q_{n})=Q_{n}\Phi$ is a bounded Hilbert martingale with norm bound $B_{\Phi}=\|c_{0}\|_{\mathcal{H}}+\|T\|B<\infty$ (or $B=\sup_{x}\|\Phi(x)\|$ for a general bounded feature $\Phi$) and has a terminal limit $\Theta_{\infty}=\lim_{i}Q_{i}\Phi$. More generally, for every bounded Hilbert feature $\Psi$ with terminal limit $\Theta_{\Psi,\infty}=\lim_{i}Q_{i}\Psi$, the unit-harmonic-gain variance ceiling gives

<a id="A4.E19"></a>

$$
\mathsf{E}_{n}^{*}\|\Theta_{\Psi,\infty}-Q_{n}\Psi\|^{2}\leq\frac{Q_{n}\|\Psi-Q_{n}\Psi\|^{2}}{a+n+1}.
\tag{D.19}
$$

This follows by taking traces in Equation (3.4) of the main paper and dropping the nonnegative deficit series.

For a current law $Q$ and invariant kernel $K$, let

$$
D_{\Phi}(Q,K)=C_{\Phi}(Q)-\operatorname{Cov}_{X\sim Q}\{K\Phi(X)\}\succeq 0.
$$

For the refresh model, $D_{\Phi}=(2u-u^{2})C_{\Phi}(Q)$. More generally, on any standard Borel space $E$, for any $Q$-invariant Markov kernel $M$ ($QM=Q$), $K=(1-u)I+uM$ with $0\leq u\leq 1$, and any bounded Borel feature $\Phi:E\to\mathcal{H}$ with $\sup_{x}\|\Phi(x)\|\leq B_{\Phi}$, let $Y=\Phi(X)-Q\Phi$ and $Z=M\Phi(X)-Q\Phi$ under $X\sim Q$. Invariance and conditional Jensen’s inequality give $E\|Z\|^{2}\leq E\|Y\|^{2}=\operatorname{tr}C_{\Phi}(Q)$. Therefore

<a id="A4.E20"></a>

$$
\displaystyle\operatorname{tr}D_{\Phi}(Q,K)=E\|Y\|^{2}-E\|Y+u(Z-Y)\|^{2}
$$

$$
\displaystyle\leq 2u\{E\|Y\|^{2}\}^{1/2}\{E\|Z-Y\|^{2}\}^{1/2}\leq 4u\operatorname{tr}C_{\Phi}(Q)\leq 4B_{\Phi}^{2}u.
\tag{D.20}
$$

Thus any general-space $Q_{i}$-invariant mixture intervention $K_{i}=(1-u_{i})I+u_{i}M_{i}$ satisfies $\mathfrak{d}_{i}=\operatorname{tr}D_{\Phi}(Q_{i},K_{i})\leq 4B_{\Phi}^{2}u_{i}$. Summation by parts applied to the every-history budget gives

<a id="A4.E21"></a>

$$
\sup_{\text{histories}}\;n\sum_{i\geq n}\frac{u_{i}}{(a+i+1)(a+i+2)}\longrightarrow 0.
\tag{D.21}
$$

For example, the left side is at most a constant times $\sup_{t\geq n}m(t)/(a+t)$, which tends to zero. The same assertion holds with denominator $(a+i+1)^{2}$.

##### Sharp future-loss envelope and relative covariance retention

More precisely, fix $a>0$, a starting history $x_{1:n}$ ($n\geq 0$, taking $n\geq 1$ when writing $\Omega_{n}$), a Borel feature $\Phi:E\to\mathcal{H}$ with finite starting second moment $Q_{n}\|\Phi\|^{2}<\infty$, and any $\varepsilon\geq 0$ such that the every-history budget satisfies $m(j)/(a+j)\leq\varepsilon$ for all $j\geq n$. Then the terminal continuation covariance obeys the directionwise relative Loewner bound

$$
\{1-F(\varepsilon)\}C_{\Phi}(Q_{n})\preceq(a+n+1)\operatorname{Cov}_{n}^{*}(\Theta_{\infty})\preceq C_{\Phi}(Q_{n}),
$$

and for $n\geq 1$ taking traces yields

$$
\Omega_{n}\leq\frac{n}{a+n+1}F(\varepsilon)\operatorname{tr}C_{\Phi}(Q_{n}),
$$

which gives the bounded-feature corollary $\Omega_{n}\leq B_{\Phi}^{2}\frac{n}{a+n+1}F(\varepsilon)$ whenever $\sup_{x}\|\Phi(x)\|\leq B_{\Phi}<\infty$. Here $F(0)=0$, $F(\varepsilon)=1$ for $\varepsilon\geq 1/2$, and for $0<\varepsilon<1/2$, with $b=1-2\varepsilon$ and $t>1$ the unique root of $b(2t+t^{-2})=3$,

$$
F(\varepsilon)=1-\frac{b^{2}}{3}\left(\frac{4}{t}-\frac{1}{t^{4}}\right).
$$

Expanding $t=1+\delta$ in $2t+t^{-2}=3+3\delta^{2}+O(\delta^{3})=3/b=3+6\varepsilon+O(\varepsilon^{2})$ yields $(t-1)^{2}\sim 2\varepsilon$ and $F(\varepsilon)=1-b^{2}\{1-2\delta^{2}+O(\delta^{3})\}\sim 8\varepsilon$ as $\varepsilon\downarrow 0$. This relative bound needs only $Q_{n}\|\Phi\|^{2}<\infty$ at the fixed starting history (no uniform feature bound or operator condition) and shows directly what fraction $1-F(\varepsilon)$ of starting covariance survives adaptive smoothing in every direction.

To prove the upper bound, set $g(u)=1-(1-2u)_{+}^{2}$ (concave and nondecreasing on $[0,1]$), put $s=a+n+1$ for the loss clock, and define the step weights $w_{i}=sg(u_{i})/\{(a+i+1)(a+i+2)\}$ ($i\geq n$). Along any continuation path, define $v:[1,\infty)\to[0,1]$ by $v(x)=u_{n+k}$ on $[1+k/s,\,1+(k+1)/s)$ ($k\geq 0$). Because $\int_{1+k/s}^{1+(k+1)/s}x^{-2}\,dx=s/\{(s+k)(s+k+1)\}$, we have $\sum_{i=n}^{\infty}w_{i}=\int_{1}^{\infty}g\{v(x)\}x^{-2}\,dx$. At every grid point $x_{k}=1+k/s$ ($k\geq 0$), the budget clock $a+n+k=s+k-1$ yields

$$
\int_{1}^{x_{k}}v(y)\,dy=\frac{S_{n+k}^{\mathrm{int}}-S_{n}^{\mathrm{int}}}{s}\leq\frac{\varepsilon(s+k-1)-S_{n}^{\mathrm{int}}}{s}=\varepsilon x_{k}-\frac{S_{n}^{\mathrm{int}}+\varepsilon}{s}\leq\varepsilon x_{k},
$$

where the nonnegative clock-and-prefix slack $(S_{n}^{\mathrm{int}}+\varepsilon)/s$ is relaxed to zero; linear interpolation on each cell $[x_{k},x_{k+1}]$ extends $\int_{1}^{x}v\leq\varepsilon x$ to all $x\geq 1$. The endpoint cases $\varepsilon=0$ ($v=0$ almost everywhere) and $\varepsilon\geq 1/2$ ($g(v)\leq 1$) give $\sum_{i=n}^{\infty}w_{i}\leq F(\varepsilon)$ immediately. For $0<\varepsilon<1/2$, $2t+t^{-2}$ increases strictly from $3$ to $\infty$ on $[1,\infty)$, giving a unique root $t>1$; set $v^{*}(x)=(1-bx^{2}/t^{2})/2\in[\varepsilon,1/2)$ on $[1,t]$ and $v^{*}(x)=\varepsilon$ on $(t,\infty)$, which obeys $\int_{1}^{t}v^{*}=\varepsilon t$ and $\int_{1}^{x}v^{*}=\varepsilon x$ for $x\geq t$. Put $A(x)=\int_{1}^{x}(v-v^{*})$ (so $A(1)=0$, $|A(x)|\leq x$, and $A(x)\leq 0$ on $[t,\infty)$) and $h(x)=g^{\prime}\{v^{*}(x)\}/x^{2}$, which equals $4b/t^{2}$ on $[1,t]$ and $4b/x^{2}$ on $[t,\infty)$. Concavity of $g$ and integration by parts on $[1,R]$ ($R>t$) yield

$$
\int_{1}^{R}\frac{g\{v(x)\}-g\{v^{*}(x)\}}{x^{2}}\,dx\leq\int_{1}^{R}h(x)A^{\prime}(x)\,dx=\frac{4bA(R)}{R^{2}}+8b\int_{t}^{R}\frac{A(x)}{x^{3}}\,dx\leq\frac{4bA(R)}{R^{2}}\longrightarrow 0
$$

as $R\to\infty$, establishing the pathwise budget bound $\sum_{i=n}^{\infty}w_{i}\leq\int_{1}^{\infty}g\{v^{*}(x)\}x^{-2}\,dx=F(\varepsilon)$.

Now fix any direction $\ell\in\mathcal{H}$, and put $c_{i}=\langle\ell,C_{\Phi}(Q_{i})\ell\rangle$ and $d_{i}=\langle\ell,\mathcal{D}_{i}\ell\rangle$ ($\mathsf{E}_{n}^{*}Q_{i}\|\Phi\|^{2}=Q_{n}\|\Phi\|^{2}<\infty$ keeps $c_{i}<\infty$ $\mathsf{P}_{n}^{*}$-almost surely). For $Y_{\ell}=\langle\ell,\Phi(X)-Q_{i}\Phi\rangle$ and $Z_{\ell}=\langle\ell,M_{i}\Phi(X)-Q_{i}\Phi\rangle$ ($X\sim Q_{i}$), conditional Jensen’s inequality and invariance give $\|Z_{\ell}\|_{L^{2}(Q_{i})}\leq\|Y_{\ell}\|_{L^{2}(Q_{i})}$, so the reverse triangle inequality yields $\|(1-u_{i})Y_{\ell}+u_{i}Z_{\ell}\|_{L^{2}(Q_{i})}\geq(1-2u_{i})_{+}\|Y_{\ell}\|_{L^{2}(Q_{i})}$ and hence $0\leq d_{i}\leq g(u_{i})c_{i}$ $\mathsf{P}_{n}^{*}$-almost surely. Define the predictable remainder $R_{i}=F(\varepsilon)-\sum_{j=n}^{i-1}w_{j}$ ($i\geq n$, with $R_{n}=F(\varepsilon)$). Because $u_{n},\ldots,u_{i}$ are $\mathcal{F}_{i}$-measurable and $\sum_{j=n}^{\infty}w_{j}\leq F(\varepsilon)$ pathwise, both $R_{i}$ and $R_{i+1}=R_{i}-w_{i}$ are $\mathcal{F}_{i}$-measurable and satisfy $R_{i}\geq R_{i+1}\geq 0$ on every path. Combining $\mathsf{E}_{i}^{*}c_{i+1}\leq c_{i}$ from Equation (3.3) of the main paper with $R_{i+1}\geq 0$ gives

$$
\mathsf{E}_{i}^{*}(R_{i+1}c_{i+1})+\frac{sd_{i}}{(a+i+1)(a+i+2)}\leq R_{i+1}\mathsf{E}_{i}^{*}c_{i+1}+w_{i}c_{i}\leq(R_{i+1}+w_{i})c_{i}=R_{i}c_{i}.
$$

Taking $\mathsf{E}_{n}^{*}$, telescoping over $n\leq i<N$ (dropping $\mathsf{E}_{n}^{*}(R_{N}c_{N})\geq 0$), and letting $N\to\infty$ yield $s\sum_{i=n}^{\infty}\mathsf{E}_{n}^{*}d_{i}/\{(a+i+1)(a+i+2)\}\leq F(\varepsilon)c_{n}$. Substituting into Equation (3.4) of the main paper proves the relative Loewner bound, and summing over an orthonormal basis of $\mathcal{H}$ yields the trace bound and bounded-feature corollary.

For fixed $a>0$ and $B_{\Phi}>0$, the constant $F(\varepsilon)$ is sharp as a universal supremum over varying starting sizes $n$, sublinear budgets $m$ satisfying $m(j)/(a+j)\leq\varepsilon$ ($j\geq n$), and admissible policies, and two states suffice (with $\operatorname{tr}C_{\Phi}(Q_{n})=B_{\Phi}^{2}$ on the balanced start below, making both the relative bound and its bounded-feature corollary sharp). Take $E=\{-B_{\Phi},+B_{\Phi}\}$, $\Phi(x)=x$, and balanced $Q_{0}=\frac{1}{2}(\delta_{-B_{\Phi}}+\delta_{+B_{\Phi}})$. The case $\varepsilon=0$ is trivial via $u_{i}\equiv 0$; assume $\varepsilon>0$ and let $v^{*}$ be the optimizer above for $\varepsilon\in(0,1/2)$ and $v^{*}\equiv 1/2$ for $\varepsilon\geq 1/2$. Fix $T>1$ and an even integer $n\geq 2$, take a balanced prefix $x_{1:n}$ with $u_{i}=0$ for $i<n$ (so $S_{n}^{\mathrm{int}}=0$ and $q_{n}:=Q_{n}\{+B_{\Phi}\}=1/2$), and build the lower-bound schedule on the distinct budget clock $a+n$: put $N_{n}=\lfloor(T-1)(a+n)\rfloor$, $J=n+N_{n}$, $I_{k}=[1+k/(a+n),\,1+(k+1)/(a+n))$,

$$
u_{n+k}=(a+n)\int_{I_{k}}v^{*}(x)\,dx\in[0,1/2]\quad(0\leq k<N_{n}),\qquad u_{i}=0\quad(i\geq J).
$$

Then $S_{n+r}^{\mathrm{int}}=(a+n)\int_{1}^{1+r/(a+n)}v^{*}\leq\varepsilon(a+n+r)$ for $1\leq r\leq N_{n}$, so this deterministic policy obeys the nondecreasing sublinear budget $m(j)=0$ ($j\leq n$) and $m(j)=\varepsilon\{a+\min(j,J)\}$ ($j>n$) on every history, with $m(j)/(a+j)\leq\varepsilon$ for all $j\geq n$. At $q=Q\{+B_{\Phi}\}$, let $M_{q}=I$ for $q\in\{0,1\}$ and otherwise transfer mass $\min(q,1-q)$ each way ($M_{q}(+B_{\Phi},-B_{\Phi})=\min(q,1-q)/q$, $M_{q}(-B_{\Phi},+B_{\Phi})=\min(q,1-q)/(1-q)$); then $M_{q}$ is $Q$-reversible and gives trace deficit $\mathfrak{d}_{i}=B_{\Phi}^{2}H(q_{i},u_{i})$ with

$$
H(q,u)=4q(1-q)\left[1-\left\{1-\frac{u}{\max(q,1-q)}\right\}^{2}\right]=8ur-\frac{4u^{2}r}{1-r},\qquad r=\min(q,1-q)\in[0,1/2].
$$

Since $H(1/2,u)=g(u)$ and $0\leq\partial H/\partial r=8u-4u^{2}/(1-r)^{2}\leq 4$ for all $u,r\in[0,1/2]$, we have $0\leq g(u)-H(q,u)\leq 4|q-1/2|$. Under $\mathsf{P}_{n}^{*}$ from $q_{n}=1/2$, ([D.19](#A4.E19)) gives $\mathsf{E}_{n}^{*}|q_{i}-1/2|\leq\frac{1}{2}(a+n+1)^{-1/2}$ for all $i\geq n$. On each cell $I_{k}$, concavity of $g$ gives $g(u_{n+k})\geq(a+n)\int_{I_{k}}g\{v^{*}(x)\}\,dx$, while every $x\in I_{k}$ satisfies $x\geq(a+n+k)/(a+n)$ and hence $(a+n+1)(a+n)x^{2}/\{(a+n+k+1)(a+n+k+2)\}\geq(a+n)/(a+n+2)$. Summing over $0\leq k<N_{n}$ therefore yields

$$
\frac{a+n+1}{nB_{\Phi}^{2}}\Omega_{n}\geq\frac{a+n}{a+n+2}\int_{1}^{1+N_{n}/(a+n)}\frac{g\{v^{*}(x)\}}{x^{2}}\,dx-\frac{2}{(a+n+1)^{1/2}}.
$$

Letting $n\to\infty$ along even integers and then $T\to\infty$ sends the right-hand side to $F(\varepsilon)$. This sharpness is a universal supremum over varying starts, budgets, and policies rather than fixed-$n$ or fixed-budget attainment, and implies no rate for frequentist coverage.

To verify trace-covariance consistency before applying Lemma 3.2 of the main paper (without requiring products of $\Psi$ coordinates to satisfy Equation (6.5) of the main paper), note from the signed-measure telescope ([D.16](#A4.E16)) that, on every history and for every $n\geq 1$,

$$
(a+n)(Q_{n}-\mathbb{P}_{n})=a(Q_{0}-\mathbb{P}_{n})+\sum_{i<n}u_{i}\{M_{i}(X_{i+1},\cdot)-\delta_{X_{i+1}}\},
$$

and hence

<a id="A4.E22"></a>

$$
\operatorname{TV}(Q_{n},\mathbb{P}_{n})\leq\frac{a+m(n)}{a+n},\qquad\|(Q_{n}-\mathbb{P}_{n})\Phi\|\leq\frac{2B_{\Phi}\{a+m(n)\}}{a+n}.
\tag{D.22}
$$

Under $m(n)=o(n)$, each bounded Borel scalar function $g:E\to\mathbb{R}$ satisfies $|Q_{n}g-\mathbb{P}_{n}g|\leq 2\|g\|_{\infty}\operatorname{TV}(Q_{n},\mathbb{P}_{n})\to 0$, so the strong law gives $Q_{n}g\to Pg$ $P^{\infty}$-almost surely separately for each fixed $g$. Let $P_{j}$ be increasing finite-rank orthogonal projections on $\mathcal{H}$ converging strongly to $I$. For any positive covariance operator $C$ with $\operatorname{tr}C\leq B_{\Phi}^{2}$ and $r=\operatorname{tr}\{(I-P_{j})C\}$, factoring the off-diagonal blocks through $C^{1/2}$ and using the Hilbert–Schmidt inequality gives

$$
\|C-P_{j}CP_{j}\|_{1}\leq r+2B_{\Phi}r^{1/2}.
$$

Applying almost-sure scalar convergence $Q_{n}g\to Pg$ to finitely many basis-coordinate products and to $g_{j}(x)=\|(I-P_{j})\Phi(x)\|^{2}$ (with $\operatorname{tr}\{(I-P_{j})C_{\Phi}(Q_{n})\}\leq Q_{n}g_{j}$ and $Pg_{j}\to 0$ as $j\to\infty$) yields $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ $P^{\infty}$-almost surely (on $E=\mathbb{N}_{0}$ with $\Phi(x)=e_{x}\in\ell^{2}(\mathbb{N}_{0})$, $\|q_{n}-p\|_{1}\to 0$ provides a second direct route via $\|\operatorname{diag}(q_{n})-q_{n}q_{n}^{T}-\operatorname{diag}(p)+pp^{T}\|_{1}\leq 3\|q_{n}-p\|_{1}$). Along each observed path on which $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$, combining the deterministic-sequence limit [Lemma A.2](#A1.Thmtheorem2) with the pathwise bound $\mathsf{W}_{2,\mathcal{H}}\{\mathcal{L}_{n}^{*}(Z_{n}),\mathcal{L}_{n}^{*}(\widetilde{Z}_{n})\}\leq\Omega_{n}^{1/2}$ from Equation (3.5) of the main paper and ([D.21](#A4.E21)) gives

<a id="A4.E23"></a>

$$
\mathsf{W}_{2,\mathcal{H}}\!\left[\mathcal{L}_{n}^{*}\bigl{\{}n^{1/2}(\Theta_{\infty}-Q_{n}\Phi)\bigr{\}},N_{\mathcal{H}}\{0,C_{\Phi}(P)\}\right]\longrightarrow
0
\tag{D.23}
$$

$P^{\infty}$-almost surely, matching the external limit from ([D.17](#A4.E17)). Applying part (b) of Theorem 3.3 of the main paper ([Lemma A.3](#A1.Thmtheorem3)) yields $P^{\infty}(P\Phi\in B_{n,\alpha})\to 1-\alpha$ whenever $C_{\Phi}(P)\neq 0$ and $P^{\infty}\{\langle\ell,P\Phi\rangle\in I_{n,\alpha}(\ell)\}\to 1-\alpha$ whenever $\langle\ell,C_{\Phi}(P)\ell\rangle>0$, completing the proof of Theorem 6.3 of the main paper, while [Lemma A.1](#A1.Thmtheorem1) identifies $\Theta_{\infty}=Q_{\infty}\Phi$ $\mathsf{P}_{n,h}^{*}$-almost surely under any Polish realization of $E$.

On $E=\mathbb{N}_{0}$ with $\Psi(x)=e_{x}\in\ell^{2}(\mathbb{N}_{0})$, taking $\mathcal{H}=\mathbb{R}$, $c_{0}=1$, and $Tz=-\langle 1_{A},z\rangle$ for any finite subset $A\subset\mathbb{N}_{0}$ gives $\Phi(x)=1_{A^{c}}(x)$ with $C_{\Phi}(P)=P(A)\{1-P(A)\}$, directly calibrating the equal-tailed continuation interval for the complementary tail probability $P(A^{c})$ whenever $0<P(A)<1$. In the finite-state coordinate specialization $E=\{1,\ldots,d\}$, $I_{n,\alpha}(f)$ coincides with Equation (2.6) of the main paper, and at interior $p$ its calibration also follows from part (c) of Theorem 4.1 of the main paper.

**Proof of Proposition 6.2 of the main paper.**

Suppose we drop Equation (6.5) of the main paper and consider any $Q_{i}$-invariant mixture $K_{i}=(1-u_{i})I+u_{i}M_{i}$ on a standard Borel space $E$. Whenever $m(n)=o(n)$, ([D.21](#A4.E21)) and ([D.22](#A4.E22)) still give $\Omega_{n}\to 0$ uniformly over histories, $\|C_{\Phi}(Q_{n})-C_{\Phi}(P)\|_{1}\to 0$ $P^{\infty}$-almost surely, and ([D.23](#A4.E23)) for every bounded Borel map $\Phi:E\to\mathcal{H}$. If in addition $m(n)=o(n^{1/2})$, then the second inequality in ([D.22](#A4.E22)) gives $n^{1/2}\|(Q_{n}-\mathbb{P}_{n})\Phi\|\leq 2B_{\Phi}n^{1/2}\{a+m(n)\}/(a+n)\to 0$ on every history, so part (b) of Theorem 3.3 of the main paper yields asymptotic coverage $1-\alpha$ under $P^{\infty}$ for $B_{n,\alpha}$ when $C_{\Phi}(P)\neq 0$ and for $I_{n,\alpha}(\ell)$ when $\langle\ell,C_{\Phi}(P)\ell\rangle>0$. ∎

<a id="A4.SS6"></a>

### D.6 A general-space budget boundary

We next show that without Equation (6.5) of the main paper, the budget rate $m(n)=o(n^{1/2})$ cannot be relaxed to $O(n^{1/2})$ across general $Q_{i}$-invariant mixtures, because a kernel that leaves the observed atoms fixed can preserve $Q_{i}$ on every history while redrawing almost every new observation from $Q_{0}$ under a diffuse sampling distribution $P$.

<a id="A4.Thmtheorem2"></a>

**Proposition D.2 .**

*Let $E=[0,1]$, let $Q_{0}=\operatorname{Unif}[0,1]$, and fix $a>0$. For each finite history $x_{1:i}$, set $S_{i}=\{x_{1},\ldots,x_{i}\}$ and define*

$$
M_{i}(x,\cdot)=\begin{cases}\delta_{x},&x\in S_{i},\\
Q_{0},&x\notin S_{i}.\end{cases}
$$

*Let $(u_{i})_{i\geq 0}$ be deterministic weights in $[0,1]$ with $m(n)=\sum_{i<n}u_{i}=o(n)$, and update $Q_{i}$ by Equation (2.1) of the main paper with $K_{i}=(1-u_{i})I+u_{i}M_{i}$. Then $Q_{i}K_{i}=Q_{i}$ on every history. For any diffuse sampling distribution $P$ on $[0,1]$ and bounded Borel $f$ with $\sigma^{2}=\operatorname{Var}_{P}(f)>0$, set $\beta=Q_{0}f-Pf$ and let $\Theta_{\infty}=\lim_{j\to\infty}Q_{j}f$ under continuation. The conditional law of $n^{1/2}(\Theta_{\infty}-Q_{n}f)$ converges to $N(0,\sigma^{2})$ in quadratic Wasserstein distance $P^{\infty}$-almost surely. For $\alpha\in(0,1)$, let $I_{n,\alpha}(f)$ be the interval between the conditional $\alpha/2$ and $1-\alpha/2$ quantiles of $\Theta_{\infty}$. If $m(n)/n^{1/2}\to c\in[0,\infty)$, then $n^{1/2}(Q_{n}f-Pf)\Rightarrow N(c\beta,\sigma^{2})$, and this interval has limiting external coverage*

<a id="A4.E24"></a>

$$
P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\longrightarrow\Phi_{\mathrm{N}}(z_{1-\alpha/2}-c\beta/\sigma)-\Phi_{\mathrm{N}}(-z_{1-\alpha/2}-c\beta/\sigma).
\tag{D.24}
$$

*This limit is below $1-\alpha$ whenever $c\beta\neq 0$. If instead $m(n)/n^{1/2}\to\infty$ and $\beta\neq 0$, the coverage tends to zero.*

**Proof.**

The kernel is Borel measurable in the history and the next state. Inductively, $Q_{i}$ is a mixture of $Q_{0}$ and atoms supported on $S_{i}$: its update adds a multiple of $(1-u_{i})\delta_{x_{i+1}}+u_{i}M_{i}(x_{i+1},\cdot)$. Since $Q_{0}(S_{i})=0$ and $M_{i}$ fixes every point of $S_{i}$, we have $Q_{0}M_{i}=Q_{0}$ and $\delta_{x}M_{i}=\delta_{x}$ for all $x\in S_{i}$, so $Q_{i}M_{i}=Q_{i}$ and hence $Q_{i}K_{i}=Q_{i}$ on every history. Because $(u_{i})$ is deterministic, observed and simulated continuations share the same cumulative budget without reset.

Under $P^{\infty}$, since $P$ is diffuse, we have $X_{i+1}\notin S_{i}$ for every $i\geq 0$ almost surely. Telescoping the recursion therefore gives

<a id="A4.E25"></a>

$$
(a+n)Q_{n}=\{a+m(n)\}Q_{0}+\sum_{i<n}(1-u_{i})\delta_{X_{i+1}}.
\tag{D.25}
$$

Subtracting the empirical feature mean yields

$$
(a+n)(Q_{n}f-\mathbb{P}_{n}f)=a(Q_{0}f-\mathbb{P}_{n}f)+\beta m(n)-\sum_{i<n}u_{i}\{f(X_{i+1})-Pf\}.
$$

The centered sum has variance $\sigma^{2}\sum_{i<n}u_{i}^{2}\leq\sigma^{2}m(n)$. For $B=\|f\|_{\infty}$, it follows that

<a id="A4.E26"></a>

$$
E_{P}\left|n^{1/2}(Q_{n}f-\mathbb{P}_{n}f)-\frac{\beta n^{1/2}m(n)}{a+n}\right|\leq\frac{n^{1/2}\{2aB+\sigma m(n)^{1/2}\}}{a+n}\longrightarrow 0.
\tag{D.26}
$$

The empirical central limit theorem gives the asserted shifted sampling limit when $m(n)/n^{1/2}\to c$.

Since $m(n)=o(n)$, the general-space argument in [Section D.5](#A4.SS5) gives $C_{f}(Q_{n})\to\sigma^{2}$ $P^{\infty}$-almost surely and $\sup_{h}\Omega_{n}(h)\to 0$, hence the stated $P^{\infty}$-almost-sure conditional Gaussian limit. Its positive variance gives convergence of the centered and scaled conditional quantiles to $\sigma z_{u}$ for $u\in(0,1)$. Combining those limits with ([D.26](#A4.E26)) proves ([D.24](#A4.E24)) by Slutsky’s theorem. When $c\beta\neq 0$, shifting a standard normal variable away from zero strictly reduces the probability assigned to $[-z_{1-\alpha/2},z_{1-\alpha/2}]$. If instead $m(n)/n^{1/2}\to\infty$ and $\beta\neq 0$, then $|n^{1/2}(Q_{n}f-Pf)|\to\infty$ in $P^{\infty}$-probability by ([D.26](#A4.E26)) while the scaled endpoints of $I_{n,\alpha}(f)$ around $Q_{n}f$ converge to $\pm\sigma z_{1-\alpha/2}$, so $P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\to 0$. ∎

The same calculation completes [Proposition D.2](#A4.Thmtheorem2) for any deterministic actual sublinear spend $m(n)=\sum_{i<n}u_{i}=o(n)$, including oscillating ratios $r_{n}=m(n)/n^{1/2}$. Because $|\{n^{1/2}/(a+n)-n^{-1/2}\}m(n)|\leq an^{-1/2}\{m(n)/n\}\to 0$, ([D.26](#A4.E26)) gives $n^{1/2}(Q_{n}f-Pf)=n^{1/2}(\mathbb{P}_{n}f-Pf)+\beta r_{n}+o_{P^{\infty}}(1)$, while the scaled conditional endpoints around $Q_{n}f$ still converge $P^{\infty}$-almost surely to $\pm\sigma z$ ($z=z_{1-\alpha/2}$). Set $H(t)=\Phi_{\mathrm{N}}(z-t)-\Phi_{\mathrm{N}}(-z-t)$ for $t\in[0,\infty)$ and $H(\infty)=0$, which is continuous and strictly decreasing from $H(0)=1-\alpha$ to $H(\infty)=0$. Passing from any subsequence of $\mathbb{N}$ to a further subsequence along which $r_{n}$ converges in $[0,\infty]$ and applying ([D.24](#A4.E24)) (or the escape argument at $c=\infty$ when $\beta\neq 0$) give $P^{\infty}\{Pf\in I_{n,\alpha}(f)\}-H(|\beta|r_{n}/\sigma)\to 0$. Consequently, when $\beta=Q_{0}f-Pf\neq 0$,

$$
\displaystyle\liminf_{n\to\infty}P^{\infty}\{Pf\in I_{n,\alpha}(f)\}=H\!\left(\frac{|\beta|}{\sigma}\limsup_{n\to\infty}\frac{m(n)}{n^{1/2}}\right),
$$

$$
\displaystyle\limsup_{n\to\infty}P^{\infty}\{Pf\in I_{n,\alpha}(f)\}=H\!\left(\frac{|\beta|}{\sigma}\liminf_{n\to\infty}\frac{m(n)}{n^{1/2}}\right),
$$

so for unequal means ($Q_{0}f\neq Pf$), attaining asymptotic nominal coverage $P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\to 1-\alpha$ (or $\liminf_{n\to\infty}P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\geq 1-\alpha$) at even a single interior level $\alpha\in(0,1)$ is equivalent to $m(n)=o(n^{1/2})$ (and equivalently gives limiting coverage $1-\alpha$ at every level). In the equal-means exception ($Q_{0}f=Pf$, $\beta=0$), the drift vanishes identically and every sublinear spend $m(n)=o(n)$ yields limiting coverage $1-\alpha$ at every level. Here $m(n)$ denotes the actual cumulative spend $\sum_{i<n}u_{i}$ of this redraw rule; necessity cannot be inferred from a loose upper budget cap alone.

For $P=\operatorname{Beta}(2,1)$ and $f(x)=x$, we have $Pf=2/3$, $\sigma^{2}=1/18$, and $\beta=-1/6$. The weights $u_{i}=(i+1)^{1/2}-i^{1/2}$ give $m(n)=n^{1/2}$, so ([D.24](#A4.E24)) gives limiting coverage of $89.10\%$ at the nominal $95\%$ level. For this particular schedule, the sampling shift also follows from Fabian ([1968](#bib.bib24), Theorem 2.2). The centered recursion has limiting drift coefficient one, bounded innovations and forcing $n^{1/2}u_{n}\beta\to-1/12$, giving the shift $(-1/12)/(1-1/2)=-1/6$. Our calculation needs only the cumulative weight, so it also treats unit interventions at square times. Under the bounded feature-operator condition in Equation (6.5) of the main paper, Theorem 6.3 of the main paper restores asymptotic coverage $1-\alpha$ across all sublinear budgets $m(n)=o(n)$.

<a id="A4.SS7"></a>

### D.7 Recurrent order-one smoothing and adaptive graph kernels

For the long-freeze schedule (main paper, Section 6.2),

<a id="A4.E27"></a>

$$
I_{j}=\{2^{j},\ldots,2^{j}+\lfloor 2^{j}/j\rfloor-1\},\qquad S=\bigcup_{j\geq 3}I_{j},\qquad u_{i}=1_{S}(i),
\tag{D.27}
$$

the prefix count $S_{n}^{\mathrm{int}}=\Theta(n/\log n)$ satisfies ([D.1](#A4.E1)). On $E=\{0,1\}$, the worst-case one-step refresh displacement in normalized total variation (Equation (2.4) of the main paper) satisfies $\sup_{x\in\{0,1\}}\operatorname{TV}(K_{i}(x,\cdot),\delta_{x})=\max(q_{i},1-q_{i})\geq 1/2$ at every step $i\in S$, and $S_{n}^{\mathrm{int}}/n^{1/2}\to\infty$ as $n\to\infty$. However, although the unscaled overlap bound $2\{Cm(n)\}^{1/2}$ in ([D.15](#A4.E15)) grows at order $(n/\log n)^{1/2}$, dividing by $(a+n)/n^{1/2}$ in ([D.17](#A4.E17)) sends the expected $n^{1/2}$-scale centering error to zero at rate $O[\{m(n)/n\}^{1/2}]=O\{(\log n)^{-1/2}\}$.

We can construct an analogous finite-state example under ([D.3](#A4.E3)) by fixing a symmetric lazy proposal matrix $H$ on a connected finite graph with $H_{i,i}\geq 1/2$ and at least one positive off-diagonal entry, and setting, for $q\in\Delta_{d}^{\circ}$,

<a id="A4.E28"></a>

$$
M_{q}(i,j)=H_{i,j}\min\{1,q_{j}/q_{i}\},\quad i\neq j,\qquad M_{q}(i,i)=1-\sum_{j\neq i}M_{q}(i,j).
\tag{D.28}
$$

Then $M_{q}$ is in detailed balance with $q$, so $M_{q}^{T}q=q$. If we run $M_{i}=M_{q_{i}}$ with the schedule ([D.27](#A4.E27)) under $P_{p}^{\infty}$ for $p\in\Delta_{d}^{\circ}$, almost-sure consistency $q_{i}\to p$ implies $M_{q_{i}}\to M_{p}\neq I$ along $i\in S$, and laziness together with a positive off-diagonal entry gives a strictly positive limiting trace deficit along $S$, while Theorem 6.3 of the main paper still yields asymptotic coverage $1-\alpha$. For arbitrary predictable proposals $u_{n}^{\mathrm{raw}}\in[0,1]$, the clipping rule

<a id="A4.E29"></a>

$$
u_{n}=\min\{u_{n}^{\mathrm{raw}},[m(n+1)-S_{n}^{\mathrm{int}}]_{+}\}
\tag{D.29}
$$

enforces ([D.1](#A4.E1)) on every history.

<a id="A4.SS8"></a>

### D.8 An exact covariance interpretation for deterministic interventions

For ([D.2](#A4.E2)), suppose now that $u_{i}$ is deterministic, without imposing a sublinear budget, and set $\omega_{i}=(1-u_{i})/(a+i+1)$ and $v_{n}=1-\prod_{i\geq n}(1-\omega_{i}^{2})$. The same formulas apply to identity updates $Q_{i+1}=Q_{i}+\omega_{i}(\delta_{X_{i+1}}-Q_{i})$ driven by any deterministic step sequence $\omega_{i}\in(0,1]$ with $\sum_{i}\omega_{i}^{2}<\infty$. On every history,

<a id="A4.E30"></a>

$$
\operatorname{Cov}_{n}^{*}(\Theta_{\infty})=v_{n}\,C_{\Phi}(Q_{n}).
\tag{D.30}
$$

Indeed, $\mathsf{E}_{i}^{*}C_{\Phi}(Q_{i+1})=(1-\omega_{i}^{2})C_{\Phi}(Q_{i})$; iterate this equality, multiply by the increment variance factor $\omega_{i}^{2}$, and sum the resulting telescoping product. For one set $A$ with $0<Q_{n}(A)<1$ and steps $\omega_{i}<1$, this recursion is equation (2) of Pemantle ([1990](#bib.bib54)), and Theorem 2 there shows that $Q_{\infty}(A)\in\{0,1\}$ almost surely if and only if $\sum_{i}\omega_{i}^{2}=\infty$. Under external sampling from $P$, the centered update $Q_{i+1}\Phi-P\Phi=(1-\omega_{i})(Q_{i}\Phi-P\Phi)+\omega_{i}\{\Phi(X_{i+1})-P\Phi\}$ has covariance $\operatorname{Cov}_{P}(Q_{n}\Phi)=s_{n}C_{\Phi}(P)$, where $s_{0}=0$ and $s_{i+1}=(1-\omega_{i})^{2}s_{i}+\omega_{i}^{2}$.

For steps of harmonic order, $\omega_{i}=O(i^{-1})$ gives $\sum_{i=n}^{\infty}\omega_{i}^{4}=O(n^{-3})$; hence, expanding the logarithm of $\prod_{i=n}^{\infty}(1-\omega_{i}^{2})$ gives

$$
nv_{n}=n\sum_{i=n}^{\infty}\omega_{i}^{2}+O(n^{-1})=1-n\sum_{i=n}^{\infty}\frac{2u_{i}-u_{i}^{2}}{(a+i+1)^{2}}+o(1).
$$

Whenever $n^{-1}\sum_{i<n}u_{i}\to 0$, summation by parts sends $n\sum_{i=n}^{\infty}u_{i}/(a+i+1)^{2}\to 0$ and hence $nv_{n}\to 1$, while ([D.17](#A4.E17)) and the fourth-moment bound in ([D.4](#A4.E4)) give $ns_{n}\to 1$. Thus $(ns_{n},nv_{n})\to(1,1)$ for the sparse freeze schedule ([D.27](#A4.E27)); nevertheless, under $\operatorname{Bernoulli}(1/2)$ sampling with $a=2$ and $q_{0}=1/2$, its Gaussian variance-ratio benchmark $2\Phi_{\mathrm{N}}\{z_{0.975}(v_{n}/s_{n})^{1/2}\}-1$ rises slowly, reaching $92.23\%$, $93.34\%$, and $94.07\%$ at $n=2^{16}$, $2^{24}$, and $2^{40}$ (a normal variance-ratio benchmark rather than exact finite-sample binomial or beta probabilities). At the critical refresh weight $c=1/2$ ($\omega_{i}=\frac{1}{2}(a+i+1)^{-1}$), multiplying $s_{i+1}=(1-\omega_{i})^{2}s_{i}+\omega_{i}^{2}$ by $a+i+1$ yields the exact difference identity $t_{i+1}-t_{i}=(1+s_{i})/\{4(a+i+1)\}$ for $t_{i}=(a+i)s_{i}$. Induction gives $0\leq s_{i}\leq 1$, so first $s_{i}=O(\log i/i)$, making $\sum_{i}s_{i}/(a+i+1)<\infty$ and hence $t_{n}=\frac{1}{4}\log n+O(1)$; combined with $nv_{n}=\frac{1}{4}+O(n^{-1})$, this yields the variance-factor ratio $v_{n}/s_{n}\sim 1/\log n$ (without giving a rate for actual coverage). At $a=2$ and $n=1{,}000$, the same Gaussian variance-ratio benchmark evaluates to $57.29\%$, again distinct from exact finite-sample probabilities. By contrast, for persistent refresh $u_{i}\equiv 1-c$ with $1/2<c\leq 1$, $\omega_{i}=c/(a+i+1)$ gives $nv_{n}\to c^{2}$ and $ns_{n}\to c^{2}/(2c-1)$, so $(ns_{n},nv_{n})\to(9/8,9/16)$ at $c=3/4$, matching Equation (5.10) of the main paper. For this $c$, nominal $95\%$ equal-tailed intervals have limiting coverage $83.42\%$ by Equation (5.5) of the main paper. Under $\operatorname{Bernoulli}(1/2)$ sampling with $a=2$, $q_{0}=1/2$, and $20{,}000$ replicates, Gaussian intervals formed from the exact conditional variance had empirical coverages $85.27\%$, $83.73\%$, and $83.32\%$ at $n=256$, $4{,}096$, and $65{,}536$, with Monte Carlo standard errors $0.25\%$ to $0.26\%$. Under the working law, the identity kernel with $i\omega_{i}\to c$ gives the same scalar factor $c^{2}$ in the conditional Gaussian limit in probability of Berti, Pratelli and Rigo ([2021](#bib.bib10), Theorem 1 with (10)), whose strictly positive step requirement excludes full freezes even though Berti et al. ([2021](#bib.bib13), (1) and (4)) permit $\omega_{i}=0$.

The realized-variation argument of Crimaldi ([2009](#bib.bib21), Theorem 2.2) still applies to sparse freezes on a working path with positive limiting variance. For bounded $f$, put $D_{i+1}=(Q_{i+1}-Q_{i})f$. The conditional means $E(i^{2}D_{i+1}^{2}\mid\mathcal{F}_{i})=i^{2}\omega_{i}^{2}\operatorname{Var}_{Q_{i}}(f)$ vanish on freeze steps and need not converge. We use the centering step in the proof of Berti et al. ([2011](#bib.bib12), Lemma 2). Since $D_{i+1}=O(i^{-1})$, the martingale difference series $\sum_{i\geq 1}i\{D_{i+1}^{2}-E(D_{i+1}^{2}\mid\mathcal{F}_{i})\}$ converges almost surely by square summability. Summation by parts replaces $n\sum_{i\geq n}D_{i+1}^{2}$ by $n\sum_{i\geq n}\omega_{i}^{2}\operatorname{Var}_{Q_{i}}(f)$ up to $o(1)$ almost surely. The deterministic tail estimate above gives $n\sum_{i\geq n}\omega_{i}^{2}\to 1$, so the predictable sum tends to $\operatorname{Var}_{Q_{\infty}}(f)$, and $\sup_{i\geq 1}i^{1/2}|D_{i+1}|$ is bounded.

For identity updates $K_{i}=I$ with constant harmonic multiplier $\omega_{i}=g/(a+i+1)$, where $g>1/2$ and $a+1>g$ (Remark 5.7 of the main paper), the same variance recursions give $nv_{n}=n\sum_{i=n}^{\infty}\omega_{i}^{2}+O(n^{-1})\to g^{2}$ and $ns_{n}\to g^{2}/(2g-1)$, while the initial bias $\prod_{i<n}(1-\omega_{i})(Q_{0}\Phi-P\Phi)=O(n^{-g})=o(n^{-1/2})$ vanishes at $n^{1/2}$ scale.

For the external scalar sampling limit of i.i.d. bounded observations $Y_{i}$ of positive variance, setting response $x-Y_{i}$ with unit slope and step $g/i$ yields both asymptotic normality and second-moment convergence by Chung ([1954](#bib.bib20), Theorem 9), since bounded noise satisfies condition (VII). Coupling the $g/(a+i)$ and $g/i$ recursions on the same observations gives a difference satisfying $\delta_{i}=(1-g/i)\delta_{i-1}+O(i^{-2})$ since the shifted iterates are bounded. Beyond finitely many steps $\prod_{j=k+1}^{n}(1-g/j)=O\{(k/n)^{g}\}$, so $\delta_{n}=O\{n^{-\min(g,1)}\log n\}=o(n^{-1/2})$ uniformly across sample paths. The same limit follows by taking drift and noise multiplier $ig/(a+i)$ in Fabian ([1968](#bib.bib24), Theorem 2.2). The continuation variance requires the martingale tail above.

##### Power-law step weights and asymptotic overcoverage

Consider now identity updates $Q_{i+1}=Q_{i}+\omega_{i}(\delta_{X_{i+1}}-Q_{i})$ with slower power-law weights $\omega_{i}=(a+i+1)^{-\zeta}$, where $1/2<\zeta<1$ and $a>0$ (Remark 5.7 of the main paper), and let $f:E\to\mathbb{R}$ be a bounded scalar feature with $\sigma^{2}=\operatorname{Var}_{P}(f)>0$. Set $b_{n}^{2}=\sum_{i=n}^{\infty}\omega_{i}^{2}$, so $b_{n}^{2}\sim n^{1-2\zeta}/(2\zeta-1)$ as $n\to\infty$. Under $P^{\infty}$, the sampling variance is $\sigma^{2}s_{n}$, where the variance factor $s_{n}$ satisfies $s_{0}=0$ and $s_{i+1}=(1-\omega_{i})^{2}s_{i}+\omega_{i}^{2}$. Put $\delta_{i}=s_{i}/\omega_{i}-1/2$; using $(1-\omega_{i})^{2}\omega_{i}+2\omega_{i}^{2}-\omega_{i+1}=(\omega_{i}-\omega_{i+1})+\omega_{i}^{3}$ and $\omega_{i}/\omega_{i+1}=1+O(i^{-1})=1+o(\omega_{i})$ gives

$$
\delta_{i+1}=(1-\omega_{i})^{2}\frac{\omega_{i}}{\omega_{i+1}}\delta_{i}+\frac{\omega_{i}-\omega_{i+1}+\omega_{i}^{3}}{2\omega_{i+1}}=\bigl{\{}1-2\omega_{i}+o(\omega_{i})\bigr{\}}\delta_{i}+o(\omega_{i}).
$$

For every $\varepsilon>0$, $|\delta_{i+1}|\leq(1-\omega_{i})|\delta_{i}|+\varepsilon\omega_{i}$ for all large $i$, so $\sum_{i}\omega_{i}=\infty$ forces $\delta_{n}\to 0$, i.e., $s_{n}/\omega_{n}\to 1/2$ and $\sigma^{2}s_{n}\sim\sigma^{2}\omega_{n}/2$. Meanwhile, the initial bias factor $\beta_{n}=\prod_{i=0}^{n-1}(1-\omega_{i})\leq\exp(-\sum_{i=0}^{n-1}\omega_{i})$ decays exponentially in $n^{1-\zeta}$, whereas $b_{n}^{-2}\asymp n^{2\zeta-1}$ and $s_{n}/b_{n}^{2}\sim\frac{1}{2}(2\zeta-1)n^{\zeta-1}\to 0$. Thus $E_{P}\{(Q_{n}f-Pf)^{2}\}=O(\beta_{n}^{2})+\sigma^{2}s_{n}=o(b_{n}^{2})$, whence $b_{n}^{-1}(Q_{n}f-Pf)\to 0$ in $P^{\infty}$-probability, and applying the same recursion to $f$ and $f^{2}$ yields $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ in $P^{\infty}$-probability. Moreover, since $\sum_{i\geq n}\omega_{i}^{4}\leq\omega_{n}^{2}b_{n}^{2}\leq b_{n}^{4}$, ([D.30](#A4.E30)) gives $v_{n}=1-\prod_{i\geq n}(1-\omega_{i}^{2})=b_{n}^{2}\{1+O(b_{n}^{2})\}$ and hence $\operatorname{Var}_{n}^{*}(Q_{\infty}f)/b_{n}^{2}=(v_{n}/b_{n}^{2})\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$ in $P^{\infty}$-probability.

Under continuation $\mathsf{P}_{n}^{*}$, $(Q_{i}f)_{i\geq n}$ and $(Q_{i}f^{2})_{i\geq n}$ are bounded martingales; by Doob’s $L^{2}$ maximal inequality, $\mathsf{E}_{n}^{*}\sup_{i\geq n}\{(Q_{i}f-Q_{n}f)^{2}+(Q_{i}(f^{2})-Q_{n}(f^{2}))^{2}\}\leq 4C_{f}b_{n}^{2}\to 0$, so $\sup_{i\geq n}|\operatorname{Var}_{Q_{i}}(f)-\operatorname{Var}_{Q_{n}}(f)|\to
0$ in $\mathsf{P}_{n}^{*}$-probability on every history. Stop the continuation at $N_{n}=n^{2}$. The normalized omitted tail $b_{n}^{-1}(Q_{\infty}f-Q_{n^{2}}f)$ has conditional second moment at most $\|f\|_{\infty}^{2}b_{n}^{-2}\sum_{i\geq n^{2}}\omega_{i}^{2}=O(n^{1-2\zeta})\to
0$. On $n\leq i<n^{2}$, the normalized martingale differences $D_{n,i}=b_{n}^{-1}\omega_{i}\{f(X_{i+1})-Q_{i}f\}$ satisfy $|D_{n,i}|\leq 2\|f\|_{\infty}\omega_{n}/b_{n}=O(n^{-1/2})\to 0$, while along any sequence of histories with $\operatorname{Var}_{Q_{n}}(f)\to\sigma^{2}$, their predictable quadratic variation $b_{n}^{-2}\sum_{i=n}^{n^{2}-1}\omega_{i}^{2}\operatorname{Var}_{Q_{i}}(f)$ converges to $\sigma^{2}$ in $\mathsf{P}_{n}^{*}$-probability. By ([A.10](#A1.E10)) ([Section A.3](#A1.SS3)) and the negligible tail, $\mathcal{L}_{n}^{*}\{b_{n}^{-1}(Q_{\infty}f-Q_{n}f)\}\Rightarrow N(0,\sigma^{2})$ in $P^{\infty}$-probability. Consequently, for every $\alpha\in(0,1)$, the scaled conditional equal-tailed endpoints converge to $\pm\sigma z_{1-\alpha/2}$ in $P^{\infty}$-probability while $b_{n}^{-1}(Pf-Q_{n}f)\to 0$, straddling the target and proving $P^{\infty}\{Pf\in I_{n,\alpha}(f)\}\to 1$.

##### Gaussian-copula minorization boundary

Writing $F_{Q}$ for the distribution function of $Q$ and $c_{\rho}$ for the bivariate Gaussian copula density at correlation $\rho$, the continuous-$F_{Q}$ update of Hahn, Martin and Walker ([2018](#bib.bib35), arXiv:1508.07448v5, (10)–(12)) uses $K_{Q}(x,dy)=c_{\rho}\{F_{Q}(x),F_{Q}(y)\}Q(dy)$ (with row $Q$ at ranks $0,1$), and Holmes and Walker ([2023](#bib.bib40), (2.2)) take weight $(a+i+1)^{-1}$ at parameter $a+1$. At $\rho=0$, $c_{0}\equiv 1$ gives complete refresh $K_{Q}(x,\cdot)=Q$. For $0<|\rho|<1$ and continuous $F_{Q}$, every interior row $x$ ($0<F_{Q}(x)<1$) is equivalent to $Q$, yielding strictly positive first-step variance loss for every bounded scalar feature of positive $Q$-variance. Fong, Holmes and Walker ([2023](#bib.bib26), Corollary 1 and (4.4)–(4.6)) supply the martingale interpretation, note insufficient spread at $(i+1)^{-1}$, and introduce the larger weight $(2-i^{-1})/(i+1)$; however, for continuous $F_{Q}$, $0<|\rho|<1$, and every interior row $x$ with $u=F_{Q}(x)\in(0,1)$, writing $x_{u}=\Phi_{\mathrm{N}}^{-1}(u)$ and $x_{v}=\Phi_{\mathrm{N}}^{-1}(v)$ gives

$$
c_{\rho}(u,v)=(1-\rho^{2})^{-1/2}\exp\!\left\{-\frac{\rho^{2}(x_{u}^{2}+x_{v}^{2})-2\rho x_{u}x_{v}}{2(1-\rho^{2})}\right\}\longrightarrow 0\qquad(v\to 0\text{ or }v\to 1).
$$

Thus, for continuous $F_{Q}$ and $0<|\rho|<1$, no interior row $K_{Q}(x,\cdot)$ admits a positive lower multiple of $Q$, so any larger harmonic weight $g_{i}/(a+i+1)$ with $g_{i}>1$, including the weight $(2-i^{-1})/(i+1)$ of Fong, Holmes and Walker ([2023](#bib.bib26)), eventually violates minorization $K_{Q}(x,\cdot)\geq(1-g_{i}^{-1})Q$ and leaves the invariant Markov class Equation (2.1) of the main paper.

<a id="A4.SS9"></a>

### D.9 Uniform finite-sample scalar coverage bound

<a id="A4.Thmtheorem3"></a>

**Proposition D.3 .**

*In the bounded-operator budget regime of Theorem 6.3 of the main paper, let $f=c_{0}+T\Psi:E\to\mathbb{R}$ be a bounded scalar feature with $\sup_{x}|f(x)|\leq B_{f}<\infty$ and $\sigma^{2}=\operatorname{Var}_{P}(f)\geq v>0$. Put*

$$
d_{n}=\left\{\frac{1+m(n)}{n}\right\}^{1/3},\qquad b_{n}=\sup_{k\geq n}\frac{m(k)}{k}.
$$

*There exists a constant $C<\infty$, depending only on $(a,m,B,L,\|T\|,B_{f},v)$ and uniform over $Q_{0}$, all sampling laws $P$ with $\operatorname{Var}_{P}(f)\geq v$, and all admissible predictable policies obeying ([D.1](#A4.E1)), such that for every $n\geq 1$,*

<a id="A4.E31"></a>

$$
\sup_{\alpha\in(0,1)}\bigl{|}P^{\infty}\bigl{\{}Pf\in I_{n,\alpha}(f)\bigr{\}}-(1-\alpha)\bigr{|}\leq C\bigl{(}d_{n}+b_{n}^{1/3}\bigr{)}.
\tag{D.31}
$$

**Proof.**

For random variables $V,W$ with $E|V-W|^{2}\leq e^{2}$, suppose $\sup_{x}|\Pr(W\leq x)-G(x)|\leq\delta$ for a distribution function $G$ with density bounded by $M$. Shifting cutoffs by $t>0$ and bounding $\Pr(|V-W|>t)$ gives $\sup_{x}|\Pr(V\leq x)-G(x)|\leq\delta+Mt+e^{2}/t^{2}$.

*Step 1 (Sampling center).* By the i.i.d. Berry–Esseen bound (Vershynin, [2018](#bib.bib65), Theorem 2.1.3) applied after standardization, with $|f-Pf|\leq 2B_{f}$ and $\sigma^{2}\geq v$, $\sup_{x}|P^{\infty}\{n^{1/2}(\mathbb{P}_{n}f-Pf)\leq x\}-\Phi_{\mathrm{N}}(x/\sigma)|\leq C_{1}n^{-1/2}$. Applying the $L^{2}$ centering bound ([D.17](#A4.E17)) with $t=d_{n}$ and $M=(2\pi v)^{-1/2}$ yields $\sup_{x\in\mathbb{R}}|P^{\infty}\{-n^{1/2}(Q_{n}f-Pf)\leq x\}-\Phi_{\mathrm{N}}(x/\sigma)|\leq C_{2}d_{n}$ (matching left limits as well).

*Step 2 (Dirichlet gamma-process Berry–Esseen bound).* Fix any probability measure $q$ on $E$ with $v_{q}=\operatorname{Var}_{q}(f)\geq v/2$, put $s=a+n$, and draw $D\sim\operatorname{DP}(sq)$ as $(\sum_{j=1}^{n}G_{j})/\sum_{j=1}^{n}G_{j}(E)$, where $G_{1},\ldots,G_{n}$ are i.i.d. rate-$1$ gamma random measures of shape $(s/n)q$, using the gamma normalization of Ferguson ([1973](#bib.bib25), Theorem 2) and the rowwise $n$-block split in the first display of the proof of James ([2008](#bib.bib43), Theorem 4.2). Compare Zhang, Feng and Hu ([2026](#bib.bib67), Appendix A6, Lemma 3), whose Theorem 3(i) states an $O(s^{-1/2})$ fixed-base scalar rate. We require uniformity across all eligible bases at step $n$. For $x\in\mathbb{R}$, set $d=xn^{-1/2}$ and $h=f-qf-d$. Since $\sum_{j=1}^{n}G_{j}(E)>0$ almost surely, $n^{1/2}(Df-qf)\leq x$ if and only if $\sum_{j=1}^{n}G_{j}h\leq 0$. Moving the cutoff inside the unnormalized integral is due to Hannum, Hollander and Langberg ([1981](#bib.bib36), Theorem 2.5 and (2.9)) for the Dirichlet process, with a general version in Regazzini, Lijoi and Prünster ([2003](#bib.bib57), p. 564, before (4)), and avoids a separate denominator-ratio estimate.

Each summand $W_{j}=G_{j}h$ has mean $\mu_{W}=-(s/n)d$, variance $\sigma_{W}^{2}=(s/n)(v_{q}+d^{2})\geq v/2+d^{2}$, and fourth cumulant $6(s/n)qh^{4}$, so $E\{(W_{1}-\mu_{W})^{4}\}/\sigma_{W}^{4}\leq C_{3}<\infty$ uniformly over $x\in\mathbb{R}$, $n\geq 1$, and $q$ with $v_{q}\geq v/2$. The standardized third absolute moments are therefore uniformly bounded. Applying the same Berry–Esseen bound to each row gives $\Pr\{n^{1/2}(Df-qf)\leq x\}=\Phi_{\mathrm{N}}\{x(s/n)^{1/2}(v_{q}+x^{2}/n)^{-1/2}\}+O(n^{-1/2})$ uniformly. Setting $z=x/v_{q}^{1/2}$, when $|z|\leq\{n/\max(1,4B_{f}^{2})\}^{1/2}$ the two normal arguments differ by at most $C_{4}|z|(1+z^{2})/n$ and have intermediate density at most $C_{5}e^{-z^{2}/8}$, whereas for larger $|z|$ both arguments have the same sign and absolute values at least $\{n/\max(2,8B_{f}^{2})\}^{1/2}$, giving $\sup_{x\in\mathbb{R}}|\Pr\{n^{1/2}(Df-qf)\leq x\}-\Phi_{\mathrm{N}}(x/v_{q}^{1/2})|\leq C_{6}n^{-1/2}$ uniformly over $q$ with $v_{q}\geq v/2$.

*Step 3 (Posterior comparison and variance replacement).* On every history, $\mathfrak{d}_{i}(f)\leq 4B_{f}^{2}u_{i}$, and grouping $i\geq n$ into dyadic blocks $[2^{r}n,2^{r+1}n)$ gives $\Omega_{n}(f)\leq 4B_{f}^{2}n\sum_{r=0}^{\infty}(2^{r}n)^{-2}m(2^{r+1}n)\leq 16B_{f}^{2}b_{n}$. By ([D.22](#A4.E22)), $|v_{Q_{n}}-v_{\mathbb{P}_{n}}|\leq 6B_{f}^{2}\{a+m(n)\}/(a+n)$, while Chebyshev’s inequality on the first two empirical moments gives $P^{\infty}(|v_{\mathbb{P}_{n}}-\sigma^{2}|>n^{-1/3})\leq C_{7}n^{-1/3}$. Take $\eta_{n}=C_{8}(d_{n}+b_{n}^{1/3})$; when $\eta_{n}\geq 1/4$ ([D.31](#A4.E31)) holds trivially by enlarging $C$, so assume $\eta_{n}<1/4$ with $C_{8}$ chosen large enough that on the event $\mathcal{E}_{n}=\{|v_{\mathbb{P}_{n}}-\sigma^{2}|\leq n^{-1/3}\}$, we have $|v_{Q_{n}}-\sigma^{2}|\leq C_{9}d_{n}\leq v/2$ and hence $v_{Q_{n}}\geq v/2$. On $\mathcal{E}_{n}$, $|\Phi_{\mathrm{N}}(x/v_{Q_{n}}^{1/2})-\Phi_{\mathrm{N}}(x/\sigma)|\leq C_{10}|v_{Q_{n}}-\sigma^{2}|\leq C_{11}d_{n}$ uniformly in $x$, and coupling $Z_{n}$ to $\widetilde{Z}_{n}$ via Theorem 3.1 of the main paper with $t=d_{n}+b_{n}^{1/3}$ yields $\sup_{x\in\mathbb{R}}|\mathsf{P}_{n}^{*}\{n^{1/2}(\Theta_{\infty}-Q_{n}f)\leq x\}-\Phi_{\mathrm{N}}(x/\sigma)|\leq\delta_{n}:=C_{12}(d_{n}+b_{n}^{1/3})$.

*Step 4 (Random quantile brackets).* On $\mathcal{E}_{n}$, for every $p\in(0,1)$, the deterministic normal quantiles $\sigma z_{(p-\delta_{n})\vee 0}$ and $\sigma z_{(p+\delta_{n})\wedge 1}$ (with $z_{0}=-\infty$ and $z_{1}=\infty$) bracket $n^{1/2}\{\xi^{*}_{n,p}(f)-Q_{n}f\}$. Use left limits at the lower endpoint to include atoms and take the inner interval to be empty if $1-\alpha\leq 2\delta_{n}$. Applying these inner and outer deterministic brackets at $p=\alpha/2$ and $p=1-\alpha/2$ on $\mathcal{E}_{n}$, together with Step 1 for $-n^{1/2}(Q_{n}f-Pf)$ and $P^{\infty}(\mathcal{E}_{n}^{c})\leq C_{7}d_{n}$, bounds $|P^{\infty}\{Pf\in I_{n,\alpha}(f)\}-(1-\alpha)|\leq 2\delta_{n}+C_{13}d_{n}$ uniformly over $\alpha\in(0,1)$, proving ([D.31](#A4.E31)). ∎

The future fraction $b_{n}$ (or its dyadic tail sum $\sum_{r\geq 0}2^{-r}m(2^{r+1}n)/(2^{r+1}n)$) cannot be omitted from a bound uniform over irregular sublinear schedules: for any large $N$, take $M_{i}(x,\cdot)=Q_{i}$ with $u_{i}=0$ for $i<N$ and $i\geq N^{2}$ and $u_{i}=1$ on $[N,N^{2})$. The budget $m(k)=\sum_{i<k}u_{i}$ satisfies $m(N)=0$ and $m(k)\leq N^{2}=o(k)$ as $k\to\infty$, yet at $n=N$ the opinion remains fixed until $N^{2}$. The conditional variance of $Q_{\infty}f$ is at most $B_{f}^{2}/(a+N^{2}+1)$, so the scaled endpoint distances from $Q_{N}f$ vanish at each fixed level. Since $N^{1/2}(Q_{N}f-Pf)\Rightarrow N(0,\sigma^{2})$ with $\sigma^{2}>0$, this drives coverage at $n=N$ to zero as $N\to\infty$.

## Acknowledgments

*Statement on AI use.* The author built and directed a virtual research lab using AI models from OpenAI, Anthropic, Google, Z.ai, and Moonshot AI. The agents contributed throughout the project. They explored ideas, reviewed the literature, developed and critiqued proofs and counterexamples, wrote code, checked calculations and figures, and formalized results in Lean. They also helped draft, edit, and typeset the paper. The author set the research direction, reviewed the full paper, and takes full responsibility for its integrity, originality, and correctness, including its results, arguments, references, and disclosures.

*Formal verification.* The formalization compiled with Lean 4.37.1. The standard Lean kernel and Nanoda independently checked the exported proofs. An axiom audit found no reliance on proof placeholders in the audited results.

The author received no funding for this work.

## Supplementary material

The interactive Lean reader (Suarez, [2026b](#bib.suarez-reader)) uses the numbering of either edition to link each formalized result to its Lean statement. The Lean sources, verification records, and numerical code and data are available in the reproducibility archive (Suarez, [2026a](#bib.suarez-archive)).

## References

<a id="bib.bib1"></a>

Agnoletto, D., Rigon, T. and Dunson, D. B. (2026a). Martingale posteriors for flexible regression via recursive least squares. Preprint, arXiv:2611.14719v1. [doi:10.48550/arXiv.2611.14719](https://doi.org/10.48550/arXiv.2611.14719)

<a id="bib.bib2"></a>

Agnoletto, D., Rigon, T. and Dunson, D. B. (2026b). Nonparametric predictive inference for discrete data via Metropolis-adjusted Dirichlet sequences. *J. Amer. Statist. Assoc.* 1–14. Advance online publication. [doi:10.1080/01621459.2026.2662438](https://doi.org/10.1080/01621459.2026.2662438)

<a id="bib.bib3"></a>

Banks, D. L. (1988). Histospline smoothing the Bayesian bootstrap. *Biometrika* **75** 673–684. [doi:10.1093/biomet/75.4.673](https://doi.org/10.1093/biomet/75.4.673)

<a id="bib.bib4"></a>

Battiston, M. and Cappello, L. (2026). Bayesian predictive inference beyond martingales. *J. Mach. Learn. Res.* **27** 1–42. [https://www.jmlr.org/papers/v27/26-0847.html](https://www.jmlr.org/papers/v27/26-0847.html)

<a id="bib.bib5"></a>

Benveniste, A., Métivier, M. and Priouret, P. (1990). *Adaptive Algorithms and Stochastic Approximations*. *Applications of Mathematics* 22. Berlin, Heidelberg: Springer. [doi:10.1007/978-3-642-75894-2](https://doi.org/10.1007/978-3-642-75894-2)

<a id="bib.bib6"></a>

Berger, E. (1986). Asymptotic behaviour of a class of stochastic approximation procedures. *Probab. Theory Related Fields* **71** 517–552. [doi:10.1007/BF00699040](https://doi.org/10.1007/BF00699040)

<a id="bib.bib7"></a>

Berti, P., Pratelli, L. and Rigo, P. (2004). Limit theorems for a class of identically distributed random variables. *Ann. Probab.* **32** 2029–2052. [doi:10.1214/009117904000000676](https://doi.org/10.1214/009117904000000676)

<a id="bib.bib8"></a>

Berti, P., Pratelli, L. and Rigo, P. (2012). Limit theorems for empirical processes based on dependent data. *Electron. J. Probab.* **17** 1–18. [doi:10.1214/EJP.v17-1765](https://doi.org/10.1214/EJP.v17-1765)

<a id="bib.bib9"></a>

Berti, P., Pratelli, L. and Rigo, P. (2013). Exchangeable sequences driven by an absolutely continuous random measure. *Ann. Probab.* **41** 2090–2102. [doi:10.1214/12-AOP786](https://doi.org/10.1214/12-AOP786)

<a id="bib.bib10"></a>

Berti, P., Pratelli, L. and Rigo, P. (2021). A central limit theorem for predictive distributions. *Mathematics* **9** 3211. [doi:10.3390/math9243211](https://doi.org/10.3390/math9243211)

<a id="bib.bib11"></a>

Berti, P., Crimaldi, I., Pratelli, L. and Rigo, P. (2009). Rate of convergence of predictive distributions for dependent data. *Bernoulli* **15** 1351–1367. [doi:10.3150/09-BEJ191](https://doi.org/10.3150/09-BEJ191)

<a id="bib.bib12"></a>

Berti, P., Crimaldi, I., Pratelli, L. and Rigo, P. (2011). A central limit theorem and its applications to multicolor randomly reinforced urns. *J. Appl. Probab.* **48** 527–546. [doi:10.1239/jap/1308662642](https://doi.org/10.1239/jap/1308662642)

<a id="bib.bib13"></a>

Berti, P., Dreassi, E., Pratelli, L. and Rigo, P. (2021). A class of models for Bayesian predictive inference. *Bernoulli* **27** 702–726. [doi:10.3150/20-BEJ1255](https://doi.org/10.3150/20-BEJ1255)

<a id="bib.bib14"></a>

Berti, P., Dreassi, E., Leisen, F., Pratelli, L. and Rigo, P. (2023a). Bayesian predictive inference without a prior. *Statist. Sinica* **33** 2405–2429. [doi:10.5705/ss.202021.0238](https://doi.org/10.5705/ss.202021.0238)

<a id="bib.bib15"></a>

Berti, P., Dreassi, E., Leisen, F., Pratelli, L. and Rigo, P. (2023b). Kernel based Dirichlet sequences. *Bernoulli* **29** 1321–1342. [doi:10.3150/22-BEJ1500](https://doi.org/10.3150/22-BEJ1500)

<a id="bib.bib16"></a>

Billingsley, P. (1995). *Probability and Measure*, third ed. New York: John Wiley and Sons.

<a id="bib.bib17"></a>

Blum, J. R. (1954). Multidimensional stochastic approximation methods. *Ann. Math. Statist.* **25** 737–744. [doi:10.1214/aoms/1177728659](https://doi.org/10.1214/aoms/1177728659)

<a id="bib.bib18"></a>

Chimisov, C., Łatuszyński, K. and Roberts, G. O. (2018). Air Markov chain Monte Carlo. Preprint, arXiv:1801.09309. [doi:10.48550/arXiv.1801.09309](https://doi.org/10.48550/arXiv.1801.09309)

<a id="bib.bib19"></a>

Chorbadzhiyska, Y. R., Sariev, H. and Savov, M. (2026). Some developments of exchangeable measure-valued Pólya sequences. *Bayesian Anal.* 1–28. Advance online publication. [doi:10.1214/26-BA1602](https://doi.org/10.1214/26-BA1602)

<a id="bib.bib20"></a>

Chung, K. L. (1954). On a stochastic approximation method. *Ann. Math. Statist.* **25** 463–483. [doi:10.1214/aoms/1177728716](https://doi.org/10.1214/aoms/1177728716)

<a id="bib.bib21"></a>

Crimaldi, I. (2009). An almost sure conditional convergence result and an application to a generalized Pólya urn. *Int. Math. Forum* **4** 1139–1156. [https://www.m-hikari.com/imf-password2009/21-24-2009/crimaldiIMF21-24-2009.pdf](https://www.m-hikari.com/imf-password2009/21-24-2009/crimaldiIMF21-24-2009.pdf)

<a id="bib.bib22"></a>

Dann, C., Lattimore, T. and Brunskill, E. (2017). Unifying PAC and regret: uniform PAC bounds for episodic reinforcement learning. In *Advances in Neural Information Processing Systems* 30. [https://papers.nips.cc/paper\_files/paper/2017/hash/17d8da815fa21c57af9829fb0a869602-Abstract.html](https://papers.nips.cc/paper_files/paper/2017/hash/17d8da815fa21c57af9829fb0a869602-Abstract.html)

<a id="bib.bib23"></a>

Devraj, A. M. and Meyn, S. P. (2017). Fastest convergence for Q-learning. Preprint, arXiv:1707.03770v2. [doi:10.48550/arXiv.1707.03770](https://doi.org/10.48550/arXiv.1707.03770)

<a id="bib.bib24"></a>

Fabian, V. (1968). On asymptotic normality in stochastic approximation. *Ann. Math. Statist.* **39** 1327–1332. [doi:10.1214/aoms/1177698258](https://doi.org/10.1214/aoms/1177698258)

<a id="bib.bib25"></a>

Ferguson, T. S. (1973). A Bayesian analysis of some nonparametric problems. *Ann. Statist.* **1** 209–230. [doi:10.1214/aos/1176342360](https://doi.org/10.1214/aos/1176342360)

<a id="bib.bib26"></a>

Fong, E., Holmes, C. and Walker, S. G. (2023). Martingale posterior distributions. *J. R. Stat. Soc. Ser. B. Stat. Methodol.* **85** 1357–1391. [doi:10.1093/jrsssb/qkad005](https://doi.org/10.1093/jrsssb/qkad005)

<a id="bib.bib27"></a>

Fong, E. and Yiu, A. (2026a). Asymptotics for a class of parametric martingale posteriors. *Biometrika* **113**. Article asag007. [doi:10.1093/biomet/asag007](https://doi.org/10.1093/biomet/asag007)

<a id="bib.bib28"></a>

Fong, E. and Yiu, A. (2026b). Bayesian quantile estimation and regression with martingale posteriors. *J. R. Stat. Soc. Ser. B. Stat. Methodol.* **88** 1130–1159. [doi:10.1093/jrsssb/qkaf080](https://doi.org/10.1093/jrsssb/qkaf080)

<a id="bib.bib29"></a>

Fort, G. (2015). Central limit theorems for stochastic approximation with controlled Markov chain dynamics. *ESAIM Probab. Stat.* **19** 60–80. [doi:10.1051/ps/2014013](https://doi.org/10.1051/ps/2014013)

<a id="bib.bib30"></a>

Fortini, S. and Petrone, S. (2020). Quasi-Bayes properties of a procedure for sequential learning in mixture models. *J. R. Stat. Soc. Ser. B. Stat. Methodol.* **82** 1087–1114. [doi:10.1111/rssb.12385](https://doi.org/10.1111/rssb.12385)

<a id="bib.bib31"></a>

Fortini, S., Petrone, S. and Sariev, H. (2021). Predictive constructions based on measure-valued Pólya urn processes. *Mathematics* **9** 2845. [doi:10.3390/math9222845](https://doi.org/10.3390/math9222845)

<a id="bib.bib32"></a>

Fortini, S. and Petrone, S. (2023). Prediction-based uncertainty quantification for exchangeable sequences. *Philos. Trans. Roy. Soc. A* **381** 20220142. [doi:10.1098/rsta.2022.0142](https://doi.org/10.1098/rsta.2022.0142)

<a id="bib.bib33"></a>

Fortini, S. and Petrone, S. (2025). Exchangeability, prediction and predictive modeling in Bayesian statistics. *Statist. Sci.* **40** 40–67. [doi:10.1214/24-STS965](https://doi.org/10.1214/24-STS965)

<a id="bib.bib34"></a>

Gladyshev, E. G. (1965). On stochastic approximation. *Teor. Veroyatn. Primen.* **10** 297–300. In Russian. [https://www.mathnet.ru/eng/tvp523](https://www.mathnet.ru/eng/tvp523)

<a id="bib.bib35"></a>

Hahn, P. R., Martin, R. and Walker, S. G. (2018). On recursive Bayesian predictive distributions. *J. Amer. Statist. Assoc.* **113** 1085–1093. [doi:10.1080/01621459.2017.1304219](https://doi.org/10.1080/01621459.2017.1304219)

<a id="bib.bib36"></a>

Hannum, R. C., Hollander, M. and Langberg, N. A. (1981). Distributional results for random functionals of a Dirichlet process. *Ann. Probab.* **9** 665–670. [doi:10.1214/aop/1176994373](https://doi.org/10.1214/aop/1176994373)

<a id="bib.bib37"></a>

Heyde, C. C. (1975). A supplement to the strong law of large numbers. *J. Appl. Probab.* **12** 173–175. [doi:10.2307/3212424](https://doi.org/10.2307/3212424)

<a id="bib.bib38"></a>

Hilbert, T., Christensen, D., Svardal, T., Rønneberg, L. and Stoltenberg, E. A. (2026). Posterior uncertainty for kernel density estimates via predictive inference. Preprint, arXiv:2607.03927v2. [doi:10.48550/arXiv.2607.03927](https://doi.org/10.48550/arXiv.2607.03927)

<a id="bib.bib39"></a>

Hjort, N. L. and Fenstad, G. (1992). On the last time and the number of times an estimator is more than $\varepsilon$ from its target value. *Ann. Statist.* **20** 469–489. [doi:10.1214/aos/1176348533](https://doi.org/10.1214/aos/1176348533)

<a id="bib.bib40"></a>

Holmes, C. C. and Walker, S. G. (2023). Statistical inference with exchangeability and martingales. *Philos. Trans. Roy. Soc. A* **381** 20220143. [doi:10.1098/rsta.2022.0143](https://doi.org/10.1098/rsta.2022.0143)

<a id="bib.bib41"></a>

Hsu, P. L. and Robbins, H. (1947). Complete convergence and the law of large numbers. *Proc. Natl. Acad. Sci. USA* **33** 25–31. [doi:10.1073/pnas.33.2.25](https://doi.org/10.1073/pnas.33.2.25)

<a id="bib.bib42"></a>

Hutter, M. (2003). Optimality of universal Bayesian sequence prediction for general loss and alphabet. *J. Mach. Learn. Res.* **4** 971–1000. [https://www.jmlr.org/papers/v4/hutter03a.html](https://www.jmlr.org/papers/v4/hutter03a.html)

<a id="bib.bib43"></a>

James, L. F. (2008). Large sample asymptotics for the two-parameter Poisson–Dirichlet process. In *Pushing the Limits of Contemporary Statistics: Contributions in Honor of Jayanta K. Ghosh*. *IMS Collections* 3 187–199. Institute of Mathematical Statistics. [doi:10.1214/074921708000000147](https://doi.org/10.1214/074921708000000147)

<a id="bib.bib44"></a>

Kallenberg, O. (2021). *Foundations of Modern Probability* third ed. *Probability Theory and Stochastic Modelling* 99. Cham: Springer. [doi:10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)

<a id="bib.bib45"></a>

Kaplan, D. M. and Hofmann, L. (2023). High-order coverage of smoothed Bayesian bootstrap intervals for population quantiles. *Austrian J. Stat.* **52** 22–44. [doi:10.17713/ajs.v52i2.1385](https://doi.org/10.17713/ajs.v52i2.1385)

<a id="bib.bib46"></a>

Lai, T. L. and Robbins, H. (1979). Adaptive design and stochastic approximation. *Ann. Statist.* **7** 1196–1221. [doi:10.1214/aos/1176344840](https://doi.org/10.1214/aos/1176344840)

<a id="bib.bib47"></a>

Laitinen, P. and Vihola, M. (2026). An invitation to adaptive Markov chain Monte Carlo convergence theory. *Electron. J. Probab.* **31** 1–22. Paper no. 56. [doi:10.1214/26-EJP1509](https://doi.org/10.1214/26-EJP1509)

<a id="bib.bib48"></a>

Letac, G. and Piccioni, M. (2018). Dirichlet curves, convex order and Cauchy distribution. *Bernoulli* **24** 1–29. [doi:10.3150/15-BEJ765](https://doi.org/10.3150/15-BEJ765)

<a id="bib.bib49"></a>

Lévy, P. (1931). Sur les séries dont les termes sont des variables éventuelles indépendantes. *Studia Math.* **3** 119–155. [doi:10.4064/sm-3-1-119-155](https://doi.org/10.4064/sm-3-1-119-155)

<a id="bib.bib50"></a>

Mailler, C. and Marckert, J. F. (2017). Measure-valued Pólya urn processes. *Electron. J. Probab.* **22** 1–33. [doi:10.1214/17-EJP47](https://doi.org/10.1214/17-EJP47)

<a id="bib.bib51"></a>

Major, P. and Révész, P. (1973). A limit theorem for the Robbins–Monro approximation. *Z. Wahrsch. Verw. Gebiete* **27** 79–86. [doi:10.1007/BF00736010](https://doi.org/10.1007/BF00736010)

<a id="bib.bib52"></a>

McDiarmid, C. (1989). On the method of bounded differences. In *Surveys in Combinatorics, 1989*. *London Mathematical Society Lecture Note Series* 141 148–188. Cambridge: Cambridge University Press. [doi:10.1017/CBO9781107359949.008](https://doi.org/10.1017/CBO9781107359949.008)

<a id="bib.bib53"></a>

Müller, D. W. (1972). Randomness and extrapolation. In *Proceedings of the Sixth Berkeley Symposium on Mathematical Statistics and Probability, Volume II: Probability Theory* 1–31. Berkeley: University of California Press. [doi:10.1525/9780520423671-006](https://doi.org/10.1525/9780520423671-006)

<a id="bib.bib54"></a>

Pemantle, R. (1990). A time-dependent version of Pólya’s urn. *J. Theoret. Probab.* **3** 627–637. [doi:10.1007/BF01046101](https://doi.org/10.1007/BF01046101)

<a id="bib.bib55"></a>

Polyak, B. T. and Juditsky, A. B. (1992). Acceleration of stochastic approximation by averaging. *SIAM J. Control Optim.* **30** 838–855. [doi:10.1137/0330046](https://doi.org/10.1137/0330046)

<a id="bib.bib56"></a>

Ray, K. and van der Vaart, A. (2021). On the Bernstein–von Mises theorem for the Dirichlet process. *Electron. J. Stat.* **15** 2224–2246. [doi:10.1214/21-EJS1821](https://doi.org/10.1214/21-EJS1821)

<a id="bib.bib57"></a>

Regazzini, E., Lijoi, A. and Prünster, I. (2003). Distributional results for means of normalized random measures with independent increments. *Ann. Statist.* **31** 560–585. [doi:10.1214/aos/1051027881](https://doi.org/10.1214/aos/1051027881)

<a id="bib.bib58"></a>

Robbins, H. and Siegmund, D. (1971). A convergence theorem for non negative almost supermartingales and some applications. In *Optimizing Methods in Statistics* (J. S. Rustagi, ed.) 233–257. Academic Press. [doi:10.1016/B978-0-12-604550-5.50015-8](https://doi.org/10.1016/B978-0-12-604550-5.50015-8)

<a id="bib.bib59"></a>

Rubin, D. B. (1981). The Bayesian bootstrap. *Ann. Statist.* **9** 130–134. [doi:10.1214/aos/1176345338](https://doi.org/10.1214/aos/1176345338)

<a id="bib.bib60"></a>

Sethuraman, J. (1994). A constructive definition of Dirichlet priors. *Statist. Sinica* **4** 639–650. [https://www.jstor.org/stable/24305538](https://www.jstor.org/stable/24305538)

<a id="bib.bib61"></a>

Sriperumbudur, B. K., Gretton, A., Fukumizu, K., Schölkopf, B. and Lanckriet, G. R. G. (2010). Hilbert space embeddings and metrics on probability measures. *J. Mach. Learn. Res.* **11** 1517–1561. [https://www.jmlr.org/papers/v11/sriperumbudur10a.html](https://www.jmlr.org/papers/v11/sriperumbudur10a.html)

<a id="bib.suarez-archive"></a>

Suarez, A. J. (2026a). Reproducibility archive for “Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing”. GitHub release v1.0.0. [https://github.com/ajsuarez-research/covariance-loss/releases/tag/v1.0.0](https://github.com/ajsuarez-research/covariance-loss/releases/tag/v1.0.0)

<a id="bib.suarez-reader"></a>

Suarez, A. J. (2026b). Interactive Lean reader for “Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing”. Version 1.0.0. [https://research.ajsuarez.com/covariance-loss/v1.0.0/reader/](https://research.ajsuarez.com/covariance-loss/v1.0.0/reader/)

<a id="bib.bib62"></a>

Sun, W. and Fong, E. (2026). On the design distribution for predictive Bayesian regression. Preprint, arXiv:2606.14544v1. [doi:10.48550/arXiv.2606.14544](https://doi.org/10.48550/arXiv.2606.14544)

<a id="bib.bib63"></a>

Torrisi, G. L. (2023). Quantitative multidimensional central limit theorems for means of the Dirichlet–Ferguson measure. *ALEA Lat. Am. J. Probab. Math. Stat.* **20** 825–860. [doi:10.30757/ALEA.v20-30](https://doi.org/10.30757/ALEA.v20-30)

<a id="bib.bib64"></a>

van der Vaart, A. W. (1998). *Asymptotic Statistics*. *Cambridge Series in Statistical and Probabilistic Mathematics* 3. Cambridge: Cambridge University Press. [doi:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

<a id="bib.bib65"></a>

Vershynin, R. (2018). *High-Dimensional Probability: An Introduction with Applications in Data Science*. Cambridge: Cambridge University Press.

<a id="bib.bib66"></a>

Wang, H., Fong, E. and Frazier, D. T. (2026). Bagged martingale posteriors: calibrated uncertainty quantification for predictive resampling. Preprint, arXiv:2609.30622. [doi:10.48550/arXiv.2609.30622](https://doi.org/10.48550/arXiv.2609.30622)

<a id="bib.bib67"></a>

Zhang, J., Feng, S. and Hu, Y. (2026). Large parameter asymptotic analysis for homogeneous normalized random measures with independent increments. *Canad. J. Statist.* 70070. [doi:10.1002/cjs.70070](https://doi.org/10.1002/cjs.70070)

## Statement and Edition Cross-Reference Index

Permanent statement IDs link directly to the versioned interactive Lean reader; edition cells link directly to the corresponding neutral PDF page.

| ID | Status | Complete preprint | Main paper | Supplement |
| --- | --- | --- | --- | --- |
| [CL-084](v1.0.0/reader/#lean-CL-084) | Verified | [Table 1 (p. 25)](reading.pdf#page=25) | — | [Table 1 (p. 3)](supplement.pdf#page=3) |
| [CL-085](v1.0.0/reader/#lean-CL-085) | Verified | [Section A (p. 24)](reading.pdf#page=24) | — | [Section A (p. 4)](supplement.pdf#page=4) |
| [CL-086](v1.0.0/reader/#lean-CL-086) | Assumption | [Section A.1 (p. 24)](reading.pdf#page=24) | — | [Section A.1 (p. 4)](supplement.pdf#page=4) |
| [CL-087](v1.0.0/reader/#lean-CL-087) | Verified | [display (A.1) (p. 25)](reading.pdf#page=25) | — | [display (A.1) (p. 4)](supplement.pdf#page=4) |
| [CL-088](v1.0.0/reader/#lean-CL-088) | Verified | [display (A.2) (p. 25)](reading.pdf#page=25) | — | [display (A.2) (p. 4)](supplement.pdf#page=4) |
| [CL-089](v1.0.0/reader/#lean-CL-089) | Verified | [display (A.3) (p. 25)](reading.pdf#page=25) | — | [display (A.3) (p. 4)](supplement.pdf#page=4) |
| [CL-090](v1.0.0/reader/#lean-CL-090) | Verified | [Lemma A.1 (p. 25)](reading.pdf#page=25) | — | [Lemma A.1 (p. 4)](supplement.pdf#page=4) |
| [CL-091](v1.0.0/reader/#lean-CL-091) | Verified | [Section A.2 (p. 27)](reading.pdf#page=27) | — | [Section A.2 (p. 6)](supplement.pdf#page=6) |
| [CL-092](v1.0.0/reader/#lean-CL-092) | Verified | [display (A.4) (p. 28)](reading.pdf#page=28) | — | [display (A.4) (p. 6)](supplement.pdf#page=6) |
| [CL-093](v1.0.0/reader/#lean-CL-093) | Verified | [display (A.5) (p. 28)](reading.pdf#page=28) | — | [display (A.5) (p. 7)](supplement.pdf#page=7) |
| [CL-094](v1.0.0/reader/#lean-CL-094) | Verified | [display (A.6) (p. 29)](reading.pdf#page=29) | — | [display (A.6) (p. 7)](supplement.pdf#page=7) |
| [CL-095](v1.0.0/reader/#lean-CL-095) | Verified | [display (A.7) (p. 29)](reading.pdf#page=29) | — | [display (A.7) (p. 8)](supplement.pdf#page=8) |
| [CL-096](v1.0.0/reader/#lean-CL-096) | Verified | [display (A.8) (p. 29)](reading.pdf#page=29) | — | [display (A.8) (p. 8)](supplement.pdf#page=8) |
| [CL-097](v1.0.0/reader/#lean-CL-097) | Verified | [display (A.9) (p. 30)](reading.pdf#page=30) | — | [display (A.9) (p. 9)](supplement.pdf#page=9) |
| [CL-098](v1.0.0/reader/#lean-CL-098) | Verified | [Section A.3 (p. 33)](reading.pdf#page=33) | — | [Section A.3 (p. 12)](supplement.pdf#page=12) |
| [CL-099](v1.0.0/reader/#lean-CL-099) | Verified | [display (A.10) (p. 33)](reading.pdf#page=33) | — | [display (A.10) (p. 12)](supplement.pdf#page=12) |
| [CL-100](v1.0.0/reader/#lean-CL-100) | Assumption | [display (A.11) (p. 34)](reading.pdf#page=34) | — | [display (A.11) (p. 12)](supplement.pdf#page=12) |
| [CL-101](v1.0.0/reader/#lean-CL-101) | Verified | [display (A.12) (p. 34)](reading.pdf#page=34) | — | [display (A.12) (p. 13)](supplement.pdf#page=13) |
| [CL-102](v1.0.0/reader/#lean-CL-102) | Verified | [Section A.4 (p. 34)](reading.pdf#page=34) | — | [Section A.4 (p. 13)](supplement.pdf#page=13) |
| [CL-103](v1.0.0/reader/#lean-CL-103) | Assumption | [display (A.13) (p. 34)](reading.pdf#page=34) | — | [display (A.13) (p. 13)](supplement.pdf#page=13) |
| [CL-104](v1.0.0/reader/#lean-CL-104) | Verified | [display (A.14) (p. 34)](reading.pdf#page=34) | — | [display (A.14) (p. 13)](supplement.pdf#page=13) |
| [CL-105](v1.0.0/reader/#lean-CL-105) | Verified | [Lemma A.2 (p. 36)](reading.pdf#page=36) | — | [Lemma A.2 (p. 15)](supplement.pdf#page=15) |
| [CL-106](v1.0.0/reader/#lean-CL-106) | Verified | [display (A.15) (p. 36)](reading.pdf#page=36) | — | [display (A.15) (p. 15)](supplement.pdf#page=15) |
| [CL-107](v1.0.0/reader/#lean-CL-107) | Verified | [display (A.16) (p. 37)](reading.pdf#page=37) | — | [display (A.16) (p. 16)](supplement.pdf#page=16) |
| [CL-108](v1.0.0/reader/#lean-CL-108) | Verified | [display (A.17) (p. 37)](reading.pdf#page=37) | — | [display (A.17) (p. 16)](supplement.pdf#page=16) |
| [CL-109](v1.0.0/reader/#lean-CL-109) | Verified | [display (A.18) (p. 38)](reading.pdf#page=38) | — | [display (A.18) (p. 17)](supplement.pdf#page=17) |
| [CL-110](v1.0.0/reader/#lean-CL-110) | Verified | [display (A.19) (p. 39)](reading.pdf#page=39) | — | [display (A.19) (p. 17)](supplement.pdf#page=17) |
| [CL-111](v1.0.0/reader/#lean-CL-111) | Verified | [Section A.5 (p. 39)](reading.pdf#page=39) | — | [Section A.5 (p. 18)](supplement.pdf#page=18) |
| [CL-112](v1.0.0/reader/#lean-CL-112) | Verified | [Lemma A.3 (p. 39)](reading.pdf#page=39) | — | [Lemma A.3 (p. 18)](supplement.pdf#page=18) |
| [CL-113](v1.0.0/reader/#lean-CL-113) | Verified | [display (A.20) (p. 39)](reading.pdf#page=39) | — | [display (A.20) (p. 18)](supplement.pdf#page=18) |
| [CL-114](v1.0.0/reader/#lean-CL-114) | Verified | [display (A.21) (p. 40)](reading.pdf#page=40) | — | [display (A.21) (p. 19)](supplement.pdf#page=19) |
| [CL-115](v1.0.0/reader/#lean-CL-115) | Verified | [Section A.6 (p. 40)](reading.pdf#page=40) | — | [Section A.6 (p. 19)](supplement.pdf#page=19) |
| [CL-116](v1.0.0/reader/#lean-CL-116) | Verified | [Section A.6 (p. 40)](reading.pdf#page=40) | — | [Section A.6 (p. 19)](supplement.pdf#page=19) |
| [CL-117](v1.0.0/reader/#lean-CL-117) | Verified | [display (A.22) (p. 41)](reading.pdf#page=41) | — | [display (A.22) (p. 20)](supplement.pdf#page=20) |
| [CL-118](v1.0.0/reader/#lean-CL-118) | Verified | [display (A.23) (p. 42)](reading.pdf#page=42) | — | [display (A.23) (p. 21)](supplement.pdf#page=21) |
| [CL-119](v1.0.0/reader/#lean-CL-119) | Verified | [display (A.24) (p. 45)](reading.pdf#page=45) | — | [display (A.24) (p. 24)](supplement.pdf#page=24) |
| [CL-120](v1.0.0/reader/#lean-CL-120) | Verified | [Section A.7 (p. 47)](reading.pdf#page=47) | — | [Section A.7 (p. 26)](supplement.pdf#page=26) |
| [CL-121](v1.0.0/reader/#lean-CL-121) | Verified | [display (A.25) (p. 48)](reading.pdf#page=48) | — | [display (A.25) (p. 27)](supplement.pdf#page=27) |
| [CL-122](v1.0.0/reader/#lean-CL-122) | Verified | [display (A.26) (p. 48)](reading.pdf#page=48) | — | [display (A.26) (p. 27)](supplement.pdf#page=27) |
| [CL-123](v1.0.0/reader/#lean-CL-123) | Verified | [display (A.27) (p. 48)](reading.pdf#page=48) | — | [display (A.27) (p. 27)](supplement.pdf#page=27) |
| [CL-124](v1.0.0/reader/#lean-CL-124) | Verified | [display (A.28) (p. 50)](reading.pdf#page=50) | — | [display (A.28) (p. 29)](supplement.pdf#page=29) |
| [CL-125](v1.0.0/reader/#lean-CL-125) | Verified | [Section A.8 (p. 51)](reading.pdf#page=51) | — | [Section A.8 (p. 30)](supplement.pdf#page=30) |
| [CL-126](v1.0.0/reader/#lean-CL-126) | Verified | [display (A.29) (p. 51)](reading.pdf#page=51) | — | [display (A.29) (p. 30)](supplement.pdf#page=30) |
| [CL-127](v1.0.0/reader/#lean-CL-127) | Verified | [display (A.30) (p. 51)](reading.pdf#page=51) | — | [display (A.30) (p. 30)](supplement.pdf#page=30) |
| [CL-128](v1.0.0/reader/#lean-CL-128) | Verified | [Section A.9 (p. 54)](reading.pdf#page=54) | — | [Section A.9 (p. 33)](supplement.pdf#page=33) |
| [CL-129](v1.0.0/reader/#lean-CL-129) | Verified | [Section B (p. 63)](reading.pdf#page=63) | — | [Section B (p. 42)](supplement.pdf#page=42) |
| [CL-130](v1.0.0/reader/#lean-CL-130) | Verified | [Section B.1 (p. 63)](reading.pdf#page=63) | — | [Section B.1 (p. 42)](supplement.pdf#page=42) |
| [CL-131](v1.0.0/reader/#lean-CL-131) | Verified | [Lemma B.1 (p. 64)](reading.pdf#page=64) | — | [Lemma B.1 (p. 43)](supplement.pdf#page=43) |
| [CL-132](v1.0.0/reader/#lean-CL-132) | Verified | [display (B.1) (p. 64)](reading.pdf#page=64) | — | [display (B.1) (p. 43)](supplement.pdf#page=43) |
| [CL-133](v1.0.0/reader/#lean-CL-133) | Verified | [display (B.2) (p. 65)](reading.pdf#page=65) | — | [display (B.2) (p. 44)](supplement.pdf#page=44) |
| [CL-134](v1.0.0/reader/#lean-CL-134) | Verified | [Lemma B.2 (p. 65)](reading.pdf#page=65) | — | [Lemma B.2 (p. 44)](supplement.pdf#page=44) |
| [CL-134-i](v1.0.0/reader/#lean-CL-134-i) | Covered | [Lemma B.2(i) (p. 65)](reading.pdf#page=65) | — | [Lemma B.2(i) (p. 44)](supplement.pdf#page=44) |
| [CL-134-ii](v1.0.0/reader/#lean-CL-134-ii) | Covered | [Lemma B.2(ii) (p. 65)](reading.pdf#page=65) | — | [Lemma B.2(ii) (p. 44)](supplement.pdf#page=44) |
| [CL-134-iii](v1.0.0/reader/#lean-CL-134-iii) | Covered | [Lemma B.2(iii) (p. 65)](reading.pdf#page=65) | — | [Lemma B.2(iii) (p. 44)](supplement.pdf#page=44) |
| [CL-135](v1.0.0/reader/#lean-CL-135) | Verified | [display (B.3) (p. 65)](reading.pdf#page=65) | — | [display (B.3) (p. 44)](supplement.pdf#page=44) |
| [CL-136](v1.0.0/reader/#lean-CL-136) | Verified | [display (B.4) (p. 66)](reading.pdf#page=66) | — | [display (B.4) (p. 45)](supplement.pdf#page=45) |
| [CL-137](v1.0.0/reader/#lean-CL-137) | Verified | [Proposition B.3 (p. 69)](reading.pdf#page=69) | — | [Proposition B.3 (p. 48)](supplement.pdf#page=48) |
| [CL-138](v1.0.0/reader/#lean-CL-138) | Verified | [Section B.2 (p. 69)](reading.pdf#page=69) | — | [Section B.2 (p. 48)](supplement.pdf#page=48) |
| [CL-139](v1.0.0/reader/#lean-CL-139) | Verified | [Proposition B.4 (p. 69)](reading.pdf#page=69) | — | [Proposition B.4 (p. 49)](supplement.pdf#page=49) |
| [CL-140](v1.0.0/reader/#lean-CL-140) | Verified | [display (B.5) (p. 70)](reading.pdf#page=70) | — | [display (B.5) (p. 49)](supplement.pdf#page=49) |
| [CL-141](v1.0.0/reader/#lean-CL-141) | Verified | [Section B.3 (p. 71)](reading.pdf#page=71) | — | [Section B.3 (p. 50)](supplement.pdf#page=50) |
| [CL-142](v1.0.0/reader/#lean-CL-142) | Verified | [Proposition B.5 (p. 71)](reading.pdf#page=71) | — | [Proposition B.5 (p. 50)](supplement.pdf#page=50) |
| [CL-143](v1.0.0/reader/#lean-CL-143) | Verified | [Proposition B.6 (p. 71)](reading.pdf#page=71) | — | [Proposition B.6 (p. 50)](supplement.pdf#page=50) |
| [CL-144](v1.0.0/reader/#lean-CL-144) | Verified | [Proposition B.7 (p. 72)](reading.pdf#page=72) | — | [Proposition B.7 (p. 51)](supplement.pdf#page=51) |
| [CL-145](v1.0.0/reader/#lean-CL-145) | Verified | [Section C (p. 73)](reading.pdf#page=73) | — | [Section C (p. 52)](supplement.pdf#page=52) |
| [CL-146](v1.0.0/reader/#lean-CL-146) | Assumption | [Section C.1 (p. 73)](reading.pdf#page=73) | — | [Section C.1 (p. 52)](supplement.pdf#page=52) |
| [CL-147](v1.0.0/reader/#lean-CL-147) | Assumption | [display (C.1) (p. 73)](reading.pdf#page=73) | — | [display (C.1) (p. 52)](supplement.pdf#page=52) |
| [CL-148](v1.0.0/reader/#lean-CL-148) | Verified | [display (C.2) (p. 73)](reading.pdf#page=73) | — | [display (C.2) (p. 52)](supplement.pdf#page=52) |
| [CL-149](v1.0.0/reader/#lean-CL-149) | Assumption | [display (C.3) (p. 73)](reading.pdf#page=73) | — | [display (C.3) (p. 52)](supplement.pdf#page=52) |
| [CL-150](v1.0.0/reader/#lean-CL-150) | Verified | [display (C.4) (p. 74)](reading.pdf#page=74) | — | [display (C.4) (p. 53)](supplement.pdf#page=53) |
| [CL-151](v1.0.0/reader/#lean-CL-151) | Verified | [display (C.5) (p. 74)](reading.pdf#page=74) | — | [display (C.5) (p. 53)](supplement.pdf#page=53) |
| [CL-152](v1.0.0/reader/#lean-CL-152) | Assumption | [display (C.6) (p. 74)](reading.pdf#page=74) | — | [display (C.6) (p. 53)](supplement.pdf#page=53) |
| [CL-153](v1.0.0/reader/#lean-CL-153) | Verified | [Section C.2 (p. 74)](reading.pdf#page=74) | — | [Section C.2 (p. 53)](supplement.pdf#page=53) |
| [CL-154](v1.0.0/reader/#lean-CL-154) | Verified | [display (C.7) (p. 74)](reading.pdf#page=74) | — | [display (C.7) (p. 53)](supplement.pdf#page=53) |
| [CL-155](v1.0.0/reader/#lean-CL-155) | Verified | [display (C.8) (p. 74)](reading.pdf#page=74) | — | [display (C.8) (p. 53)](supplement.pdf#page=53) |
| [CL-156](v1.0.0/reader/#lean-CL-156) | Verified | [display (C.9) (p. 74)](reading.pdf#page=74) | — | [display (C.9) (p. 53)](supplement.pdf#page=53) |
| [CL-157](v1.0.0/reader/#lean-CL-157) | Verified | [display (C.10) (p. 74)](reading.pdf#page=74) | — | [display (C.10) (p. 53)](supplement.pdf#page=53) |
| [CL-158](v1.0.0/reader/#lean-CL-158) | Verified | [display (C.11) (p. 76)](reading.pdf#page=76) | — | [display (C.11) (p. 55)](supplement.pdf#page=55) |
| [CL-159](v1.0.0/reader/#lean-CL-159) | Verified | [display (C.12) (p. 76)](reading.pdf#page=76) | — | [display (C.12) (p. 55)](supplement.pdf#page=55) |
| [CL-160](v1.0.0/reader/#lean-CL-160) | Verified | [Section C.3 (p. 76)](reading.pdf#page=76) | — | [Section C.3 (p. 55)](supplement.pdf#page=55) |
| [CL-161](v1.0.0/reader/#lean-CL-161) | Verified | [display (C.13) (p. 77)](reading.pdf#page=77) | — | [display (C.13) (p. 56)](supplement.pdf#page=56) |
| [CL-162](v1.0.0/reader/#lean-CL-162) | Verified | [display (C.14) (p. 77)](reading.pdf#page=77) | — | [display (C.14) (p. 56)](supplement.pdf#page=56) |
| [CL-163](v1.0.0/reader/#lean-CL-163) | Verified | [display (C.15) (p. 77)](reading.pdf#page=77) | — | [display (C.15) (p. 56)](supplement.pdf#page=56) |
| [CL-164](v1.0.0/reader/#lean-CL-164) | Verified | [display (C.16) (p. 77)](reading.pdf#page=77) | — | [display (C.16) (p. 56)](supplement.pdf#page=56) |
| [CL-165](v1.0.0/reader/#lean-CL-165) | Verified | [display (C.17) (p. 77)](reading.pdf#page=77) | — | [display (C.17) (p. 56)](supplement.pdf#page=56) |
| [CL-166](v1.0.0/reader/#lean-CL-166) | Verified | [display (C.18) (p. 77)](reading.pdf#page=77) | — | [display (C.18) (p. 56)](supplement.pdf#page=56) |
| [CL-167](v1.0.0/reader/#lean-CL-167) | Verified | [display (C.19) (p. 77)](reading.pdf#page=77) | — | [display (C.19) (p. 56)](supplement.pdf#page=56) |
| [CL-168](v1.0.0/reader/#lean-CL-168) | Verified | [display (C.20) (p. 77)](reading.pdf#page=77) | — | [display (C.20) (p. 56)](supplement.pdf#page=56) |
| [CL-169](v1.0.0/reader/#lean-CL-169) | Verified | [display (C.21) (p. 78)](reading.pdf#page=78) | — | [display (C.21) (p. 57)](supplement.pdf#page=57) |
| [CL-170](v1.0.0/reader/#lean-CL-170) | Verified | [Section C.4 (p. 78)](reading.pdf#page=78) | — | [Section C.4 (p. 57)](supplement.pdf#page=57) |
| [CL-171](v1.0.0/reader/#lean-CL-171) | Verified | [display (C.22) (p. 78)](reading.pdf#page=78) | — | [display (C.22) (p. 57)](supplement.pdf#page=57) |
| [CL-172](v1.0.0/reader/#lean-CL-172) | Verified | [display (C.23) (p. 78)](reading.pdf#page=78) | — | [display (C.23) (p. 57)](supplement.pdf#page=57) |
| [CL-173](v1.0.0/reader/#lean-CL-173) | Verified | [display (C.24) (p. 78)](reading.pdf#page=78) | — | [display (C.24) (p. 57)](supplement.pdf#page=57) |
| [CL-174](v1.0.0/reader/#lean-CL-174) | Verified | [display (C.25) (p. 78)](reading.pdf#page=78) | — | [display (C.25) (p. 57)](supplement.pdf#page=57) |
| [CL-175](v1.0.0/reader/#lean-CL-175) | Verified | [display (C.26) (p. 78)](reading.pdf#page=78) | — | [display (C.26) (p. 57)](supplement.pdf#page=57) |
| [CL-176](v1.0.0/reader/#lean-CL-176) | Verified | [display (C.27) (p. 79)](reading.pdf#page=79) | — | [display (C.27) (p. 58)](supplement.pdf#page=58) |
| [CL-177](v1.0.0/reader/#lean-CL-177) | Verified | [Section C.5 (p. 79)](reading.pdf#page=79) | — | [Section C.5 (p. 58)](supplement.pdf#page=58) |
| [CL-178](v1.0.0/reader/#lean-CL-178) | Verified | [Section C.5 (p. 79)](reading.pdf#page=79) | — | [Section C.5 (p. 58)](supplement.pdf#page=58) |
| [CL-179](v1.0.0/reader/#lean-CL-179) | Verified | [display (C.28) (p. 79)](reading.pdf#page=79) | — | [display (C.28) (p. 58)](supplement.pdf#page=58) |
| [CL-180](v1.0.0/reader/#lean-CL-180) | Verified | [display (C.29) (p. 79)](reading.pdf#page=79) | — | [display (C.29) (p. 58)](supplement.pdf#page=58) |
| [CL-181](v1.0.0/reader/#lean-CL-181) | Verified | [display (C.30) (p. 80)](reading.pdf#page=80) | — | [display (C.30) (p. 59)](supplement.pdf#page=59) |
| [CL-182](v1.0.0/reader/#lean-CL-182) | Verified | [display (C.31) (p. 80)](reading.pdf#page=80) | — | [display (C.31) (p. 59)](supplement.pdf#page=59) |
| [CL-183](v1.0.0/reader/#lean-CL-183) | Verified | [display (C.32) (p. 80)](reading.pdf#page=80) | — | [display (C.32) (p. 59)](supplement.pdf#page=59) |
| [CL-184](v1.0.0/reader/#lean-CL-184) | Verified | [Section C.6 (p. 81)](reading.pdf#page=81) | — | [Section C.6 (p. 60)](supplement.pdf#page=60) |
| [CL-185](v1.0.0/reader/#lean-CL-185) | Verified | [Section C.7 (p. 81)](reading.pdf#page=81) | — | [Section C.7 (p. 60)](supplement.pdf#page=60) |
| [CL-186](v1.0.0/reader/#lean-CL-186) | Verified | [display (C.33) (p. 81)](reading.pdf#page=81) | — | [display (C.33) (p. 61)](supplement.pdf#page=61) |
| [CL-187](v1.0.0/reader/#lean-CL-187) | Verified | [Proposition C.1 (p. 82)](reading.pdf#page=82) | — | [Proposition C.1 (p. 61)](supplement.pdf#page=61) |
| [CL-188](v1.0.0/reader/#lean-CL-188) | Verified | [display (C.34) (p. 82)](reading.pdf#page=82) | — | [display (C.34) (p. 61)](supplement.pdf#page=61) |
| [CL-189](v1.0.0/reader/#lean-CL-189) | Verified | [display (C.35) (p. 82)](reading.pdf#page=82) | — | [display (C.35) (p. 61)](supplement.pdf#page=61) |
| [CL-190](v1.0.0/reader/#lean-CL-190) | Verified | [display (C.36) (p. 82)](reading.pdf#page=82) | — | [display (C.36) (p. 61)](supplement.pdf#page=61) |
| [CL-191](v1.0.0/reader/#lean-CL-191) | Verified | [Section C.8 (p. 84)](reading.pdf#page=84) | — | [Section C.8 (p. 63)](supplement.pdf#page=63) |
| [CL-192](v1.0.0/reader/#lean-CL-192) | Verified | [display (C.37) (p. 85)](reading.pdf#page=85) | — | [display (C.37) (p. 64)](supplement.pdf#page=64) |
| [CL-193](v1.0.0/reader/#lean-CL-193) | Verified | [display (C.38) (p. 85)](reading.pdf#page=85) | — | [display (C.38) (p. 64)](supplement.pdf#page=64) |
| [CL-194](v1.0.0/reader/#lean-CL-194) | Verified | [Section D (p. 87)](reading.pdf#page=87) | — | [Section D (p. 66)](supplement.pdf#page=66) |
| [CL-195](v1.0.0/reader/#lean-CL-195) | Assumption | [Section D.1 (p. 87)](reading.pdf#page=87) | — | [Section D.1 (p. 66)](supplement.pdf#page=66) |
| [CL-196](v1.0.0/reader/#lean-CL-196) | Assumption | [display (D.1) (p. 87)](reading.pdf#page=87) | — | [display (D.1) (p. 66)](supplement.pdf#page=66) |
| [CL-197](v1.0.0/reader/#lean-CL-197) | Verified | [display (D.2) (p. 87)](reading.pdf#page=87) | — | [display (D.2) (p. 66)](supplement.pdf#page=66) |
| [CL-198](v1.0.0/reader/#lean-CL-198) | Verified | [display (D.3) (p. 87)](reading.pdf#page=87) | — | [display (D.3) (p. 66)](supplement.pdf#page=66) |
| [CL-199](v1.0.0/reader/#lean-CL-199) | Verified | [display (D.4) (p. 88)](reading.pdf#page=88) | — | [display (D.4) (p. 67)](supplement.pdf#page=67) |
| [CL-200](v1.0.0/reader/#lean-CL-200) | Verified | [Section D.2 (p. 88)](reading.pdf#page=88) | — | [Section D.2 (p. 68)](supplement.pdf#page=68) |
| [CL-201](v1.0.0/reader/#lean-CL-201) | Verified | [Lemma D.1 (p. 89)](reading.pdf#page=89) | — | [Lemma D.1 (p. 68)](supplement.pdf#page=68) |
| [CL-202](v1.0.0/reader/#lean-CL-202) | Assumption | [display (D.5) (p. 89)](reading.pdf#page=89) | — | [display (D.5) (p. 68)](supplement.pdf#page=68) |
| [CL-203](v1.0.0/reader/#lean-CL-203) | Verified | [display (D.6) (p. 89)](reading.pdf#page=89) | — | [display (D.6) (p. 68)](supplement.pdf#page=68) |
| [CL-204](v1.0.0/reader/#lean-CL-204) | Verified | [display (D.7) (p. 89)](reading.pdf#page=89) | — | [display (D.7) (p. 68)](supplement.pdf#page=68) |
| [CL-205](v1.0.0/reader/#lean-CL-205) | Verified | [display (D.8) (p. 89)](reading.pdf#page=89) | — | [display (D.8) (p. 68)](supplement.pdf#page=68) |
| [CL-206](v1.0.0/reader/#lean-CL-206) | Verified | [display (D.9) (p. 89)](reading.pdf#page=89) | — | [display (D.9) (p. 68)](supplement.pdf#page=68) |
| [CL-207](v1.0.0/reader/#lean-CL-207) | Verified | [Section D.3 (p. 89)](reading.pdf#page=89) | — | [Section D.3 (p. 68)](supplement.pdf#page=68) |
| [CL-208](v1.0.0/reader/#lean-CL-208) | Verified | [display (D.10) (p. 89)](reading.pdf#page=89) | — | [display (D.10) (p. 68)](supplement.pdf#page=68) |
| [CL-209](v1.0.0/reader/#lean-CL-209) | Verified | [display (D.11) (p. 89)](reading.pdf#page=89) | — | [display (D.11) (p. 68)](supplement.pdf#page=68) |
| [CL-210](v1.0.0/reader/#lean-CL-210) | Verified | [display (D.12) (p. 90)](reading.pdf#page=90) | — | [display (D.12) (p. 69)](supplement.pdf#page=69) |
| [CL-211](v1.0.0/reader/#lean-CL-211) | Verified | [display (D.13) (p. 90)](reading.pdf#page=90) | — | [display (D.13) (p. 69)](supplement.pdf#page=69) |
| [CL-212](v1.0.0/reader/#lean-CL-212) | Verified | [Section D.4 (p. 92)](reading.pdf#page=92) | — | [Section D.4 (p. 71)](supplement.pdf#page=71) |
| [CL-213](v1.0.0/reader/#lean-CL-213) | Verified | [display (D.14) (p. 92)](reading.pdf#page=92) | — | [display (D.14) (p. 71)](supplement.pdf#page=71) |
| [CL-214](v1.0.0/reader/#lean-CL-214) | Verified | [display (D.15) (p. 92)](reading.pdf#page=92) | — | [display (D.15) (p. 71)](supplement.pdf#page=71) |
| [CL-215](v1.0.0/reader/#lean-CL-215) | Verified | [display (D.16) (p. 92)](reading.pdf#page=92) | — | [display (D.16) (p. 71)](supplement.pdf#page=71) |
| [CL-216](v1.0.0/reader/#lean-CL-216) | Verified | [display (D.17) (p. 93)](reading.pdf#page=93) | — | [display (D.17) (p. 72)](supplement.pdf#page=72) |
| [CL-217](v1.0.0/reader/#lean-CL-217) | Verified | [display (D.18) (p. 94)](reading.pdf#page=94) | — | [display (D.18) (p. 73)](supplement.pdf#page=73) |
| [CL-218](v1.0.0/reader/#lean-CL-218) | Verified | [Section D.5 (p. 94)](reading.pdf#page=94) | — | [Section D.5 (p. 74)](supplement.pdf#page=74) |
| [CL-219](v1.0.0/reader/#lean-CL-219) | Verified | [display (D.19) (p. 95)](reading.pdf#page=95) | — | [display (D.19) (p. 74)](supplement.pdf#page=74) |
| [CL-220](v1.0.0/reader/#lean-CL-220) | Verified | [display (D.20) (p. 95)](reading.pdf#page=95) | — | [display (D.20) (p. 74)](supplement.pdf#page=74) |
| [CL-221](v1.0.0/reader/#lean-CL-221) | Verified | [display (D.21) (p. 95)](reading.pdf#page=95) | — | [display (D.21) (p. 74)](supplement.pdf#page=74) |
| [CL-222](v1.0.0/reader/#lean-CL-222) | Verified | [display (D.22) (p. 97)](reading.pdf#page=97) | — | [display (D.22) (p. 76)](supplement.pdf#page=76) |
| [CL-223](v1.0.0/reader/#lean-CL-223) | Verified | [display (D.23) (p. 97)](reading.pdf#page=97) | — | [display (D.23) (p. 76)](supplement.pdf#page=76) |
| [CL-224](v1.0.0/reader/#lean-CL-224) | Verified | [Section D.6 (p. 98)](reading.pdf#page=98) | — | [Section D.6 (p. 77)](supplement.pdf#page=77) |
| [CL-225](v1.0.0/reader/#lean-CL-225) | Verified | [Proposition D.2 (p. 98)](reading.pdf#page=98) | — | [Proposition D.2 (p. 77)](supplement.pdf#page=77) |
| [CL-226](v1.0.0/reader/#lean-CL-226) | Verified | [display (D.24) (p. 98)](reading.pdf#page=98) | — | [display (D.24) (p. 77)](supplement.pdf#page=77) |
| [CL-227](v1.0.0/reader/#lean-CL-227) | Verified | [display (D.25) (p. 98)](reading.pdf#page=98) | — | [display (D.25) (p. 77)](supplement.pdf#page=77) |
| [CL-228](v1.0.0/reader/#lean-CL-228) | Verified | [display (D.26) (p. 99)](reading.pdf#page=99) | — | [display (D.26) (p. 78)](supplement.pdf#page=78) |
| [CL-229](v1.0.0/reader/#lean-CL-229) | Verified | [Section D.7 (p. 99)](reading.pdf#page=99) | — | [Section D.7 (p. 79)](supplement.pdf#page=79) |
| [CL-230](v1.0.0/reader/#lean-CL-230) | Verified | [display (D.27) (p. 99)](reading.pdf#page=99) | — | [display (D.27) (p. 79)](supplement.pdf#page=79) |
| [CL-231](v1.0.0/reader/#lean-CL-231) | Verified | [display (D.28) (p. 100)](reading.pdf#page=100) | — | [display (D.28) (p. 79)](supplement.pdf#page=79) |
| [CL-232](v1.0.0/reader/#lean-CL-232) | Verified | [display (D.29) (p. 100)](reading.pdf#page=100) | — | [display (D.29) (p. 79)](supplement.pdf#page=79) |
| [CL-233](v1.0.0/reader/#lean-CL-233) | Verified | [Section D.8 (p. 100)](reading.pdf#page=100) | — | [Section D.8 (p. 79)](supplement.pdf#page=79) |
| [CL-234](v1.0.0/reader/#lean-CL-234) | Verified | [display (D.30) (p. 100)](reading.pdf#page=100) | — | [display (D.30) (p. 79)](supplement.pdf#page=79) |
| [CL-235](v1.0.0/reader/#lean-CL-235) | Verified | [Section D.9 (p. 102)](reading.pdf#page=102) | — | [Section D.9 (p. 81)](supplement.pdf#page=81) |
| [CL-236](v1.0.0/reader/#lean-CL-236) | Verified | [Proposition D.3 (p. 102)](reading.pdf#page=102) | — | [Proposition D.3 (p. 81)](supplement.pdf#page=81) |
| [CL-237](v1.0.0/reader/#lean-CL-237) | Verified | [display (D.31) (p. 102)](reading.pdf#page=102) | — | [display (D.31) (p. 81)](supplement.pdf#page=81) |
| [CL-238](v1.0.0/reader/#lean-CL-238) | Verified | — | — | [— (p. 1)](supplement.pdf#page=1) |
| [CL-239](v1.0.0/reader/#lean-CL-239) | Verified | [— (p. 23)](reading.pdf#page=23) | — | [— (p. 1)](supplement.pdf#page=1) |
