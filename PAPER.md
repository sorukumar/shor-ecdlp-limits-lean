# Fundamental Limits of Single-Run Shor, 2x Sharpened Adaptive Floors, 6-Symmetry Windowing, and Non-Heuristic Lattice/Exception Certification

**Author:** Saurabh Kumar (ORCID: 0009-0004-7944-3492)  
**Lean 4 Formalization:** `shor-ecdlp-limits-lean` (Lean `v4.35.0` + Mathlib)

---

## Abstract

In *How Small Can a Single Shor Run Be? Limits and Constructions for secp256k1* ([arXiv:2611.31585](https://arxiv.org/abs/2611.31585), 2026), Guang, Xiong, Chen, and Gao analyze the information-theoretic limits of splitting Shor's algorithm for the elliptic curve discrete logarithm problem (ECDLP) across multiple independent or adaptive linear runs, and introduce 6-symmetry Eisenstein unit-orbit and mixed-radix windowing together with a coherent approximate-addition certificate and flagged-run lattice decoder for `secp256k1`. Establishing exact, non-heuristic resource lower bounds and recovery guarantees for such quantum cryptanalysis models provides rigorous mathematical grounding for post-quantum migration timelines and elliptic-curve security margins.

This work presents a complete, sorry-free Lean 4 (`v4.35.0` + Mathlib) formalization of **nine unconditional theorems**: **four formalizations of `arXiv:2611.31585`** (Theorems 2, 4, 5, and 6), **one mixed theorem** combining `arXiv:2611.31585` Theorem 1 and Corollary 2 with an original operator-free arbitrary-group and composite-modulus Holevo master bound (Theorem 1), and **four original theorems** (Theorems 3, 7, 8, and 9):

1. **Collision-Multiplicity / Holevo Master Bound (Theorem 1 — Mixed):** By exploiting the block-rank-1 structure of the fibre density matrices $\rho_d$ and the diagonality of the reference state $\sigma = \operatorname{diag}(\pi)$, we prove both the exact matrix Rényi-2 trace identity $\operatorname{Tr}(\rho_d^2 \sigma^{-1}) = 1 + x_d$ and the exact elementary spectral relative-entropy formula $D(\rho_d \Vert \sigma) = \sum_F W_F \ln W_F - \sum_k \pi_k \ln \pi_k = \sum_k \pi_k \ln(W_{F(k)} / \pi_k) \le \ln(1 + x_d)$ without operator monotonicity or Petz Rényi divergence machinery. This yields an arbitrary-group master bound $\mathbb{E}_d[D(\rho_d \Vert \sigma)] \le \ln(1 + (N-1)B/|D|)$ whenever pairwise off-diagonal collisions obey $c(k, l) \le B$, specializing cleanly to (a) prime fields (`arXiv:2611.31585` Thm 1, $B = 1$), (b) affine quotient groups $\Gamma$ (`arXiv:2611.31585` Cor 2, $B = |\Gamma|$), and (c) composite cyclic groups $\mathbb{Z}/M\mathbb{Z}$ ($B = g_{\max}$, with $g_{\max} \ge \gcd(v_k - v_l, M)$ whenever $v_k \neq v_l$, and $u_k \neq u_l$ whenever $v_k = v_l$).
2. **Multi-Run Fano Frontier and Convex Budget Floor (Theorem 2 — Formalizes `arXiv:2611.31585` Cor 1 & App. A.5):** Proves $h_2(p) \le 1$, derives the multi-run list-decoding Fano inequality, establishes convexity and monotonicity of $f(y) = \log_2(1 + (2^{16 + 16y/v} - 1)/r)$, proves exact polytope vertex extremality on $\{0 \le y_i \le y_{\max},\ \sum_{i=1}^R y_i \le V\}$, and certifies on `secp256k1` ($K = 2^{80}, P = 99/100, V = 30 B_0$) that $D = 258.9$ bits is strictly insufficient at $R = 55$ while the leftover run plus $2^{40}$ zero-volume runs contribute strictly less than $2^{-70}$ bits.
3. **Factor-of-2 Sharpened Adaptive Multi-Run Bound (Theorem 3 — Original, Strictly Halves `arXiv:2611.31585` Thm 2):** Proves that every symmetric POVM effect $0 \le M \le I$ obeys $|M_{jk} + M_{kj}| \le 1$ for $j \neq k$, yielding $|\operatorname{Tr}(M(\rho_d - \sigma))| \le q_d = \sum_{j<k}\mathbf{1}[f_d(j)=f_d(k)]\sqrt{\pi_j \pi_k}$. Averaging over a uniform key gives $\mathbb{E}_d[q_d] \le (L - 1)/(2r) \le (N - 1)/(2r)$ where $L = (\sum_k \sqrt{\pi_k})^2 \le N$, achieved with exact equality at $N = 2$ by $M_2 = \frac{1}{2}\begin{pmatrix}1 & 1\\ 1 & 1\end{pmatrix}$. This strictly halves the adaptive hybrid error term of `arXiv:2611.31585` Theorem 2 from $K/r + R(N - 1)/r$ to $K/r + R(N - 1)/(2r)$, raising the adaptive exponent-bit floor by a full $+1$ bit per run.
4. **Eisenstein Unit-Orbit and Mixed-Radix Tables (Theorem 4 — Formalizes `arXiv:2611.31585` §5.2 & App. D):** Formalizes $\mathbb{Z}[\omega]$ ($\omega^2 + \omega + 1 = 0$), its 6-element unit group $U$, the splitting $7 = (3 + \omega)(2 - \omega)$, the exact orbit count $(4^W - 4)/6 + 2$ on $\mathbb{Z}[\omega]/(2^W)$ (`10924` at $W = 8$, `43692` at $W = 9$), explicit CRT surjectivity and exact kernel characterization $\mathbb{Z}[\omega]/(q \cdot 2^W) \simeq \mathbb{Z}_7 \times \mathbb{Z}[\omega]/(2^W)$ for $q \in \{3 + \omega, 2 - \omega\}$, and exact mixed-radix orbit count $(7 \cdot 4^W - 4)/6 + 2$ (`19116` at $W = 7$).
5. **Coherent Outcome Lower Bound and Ideal-Run Coupling (Theorem 5 — Formalizes `arXiv:2611.31585` Lemmas 1–2):** Proves the exact branch phase identity, coherent averaging plus Jensen's inequality yielding $\mathbb{E}|\hat A|^2 \ge \frac{1}{r}\max(g_0\kappa - e_0, 0)^2$, the exact $\mathbb{Z}_r$ Parseval identity for root-sign last additions, and an explicit joint coupling law matching exact ideal and real marginals with pointwise good-run law $P_I(o', u) K(o', u)$ (summing to $1 - \Delta_0$).
6. **Flagged-Run Decoder Certification and Harness Dominance (Theorem 6 — Formalizes `arXiv:2611.31585` Thm 3 & App. B.3–B.4):** Proves exact without-replacement miss-probability monotonicity in $M$, flagging monotonicity $q(b - 1, R' - 1) \le q(b, R')$, binomial and multinomial worst-case flagging dominance ($\varphi \ge \varphi_{\mathrm{LB}}$), Theorem 3's multinomial failure ceiling, and harness dominance for arbitrary good-subset decoding count $D$.
7. **Exact Weierstrass Affine Exception Propagation (Theorem 7 — Original, Closes Caveat #3 of `windowed-shor-ecc-lean`):** Proves for any finite additive abelian group $G$ of odd prime order $r > 2$ under uniform random start $R_0$ and any $c \in (\mathbb{Z}/r\mathbb{Z})^\times$ that every nonzero addend $T_w \neq 0$ produces $B_w = c \cdot T_w \neq 0$ and exact exception count $3$ (probability $3/r$) for $A_w \in \{0, B_w, -B_w\}$, $L$-addition path union bound $\le 3L/r$, pure-state trace-distance bounds across conditioned ($= \sqrt{p}$), orthogonal ($\le \sqrt{2p}$), and adversarial ($\le 2\sqrt{p}$) regimes, and concrete `secp256k1` certification $< 2^{-122}$ for all $L \le 32$.
8. **Unconditional BDD/CVP Unique Recovery (Theorem 8 — Original, Closes Caveat #2 for Exact CVP):** With **zero Gaussian heuristic**, proves for prime $r$ and $4E < r$ that the fraction of uniform $z \in (\mathbb{Z}/r\mathbb{Z})^n$ admitting any false key $d' \neq d$ within modular distance $E$ is at most $(r - 1)((4E + 1)/r)^n$, certifying `secp256k1` unique recovery probability $\ge 1 - 2^{-20}$ at $(n = 19, E \le r/2^{17})$, $(n = 20, E \le r/2^{16})$, $(n = 28, E \le r/2^{12})$, and $(n = 34, E \le r/2^{11})$.
9. **LLL-Reduced Babai + HNP Recovery (Theorem 9 — Formalizes [Bab86] & [LLL82] + Zero-Heuristic HNP Bounds; Runtime Not Formalized):** With **zero Gaussian heuristic**, formalizes Gram–Schmidt orthogonalization and Babai's nearest-plane algorithm [Bab86], proves Babai exact recovery and the LLL Lovász lower bound [LLL82], proves unconditional shortest-vector lower bounds for both the $(n+1)$-dimensional scaled HNP lattice $\Lambda(z, r, W)$ ($0 < T < \min(r, rW)$) and the $n$-dimensional HNP lattice $\Lambda_z$ ($0 < T < r$), and certifies concrete unconditional `secp256k1` LLL + Babai recovery probability $\ge 1 - 2^{-20}$ at $(n = 25, E \le r/2^{22}, \delta = 39/40)$ and $(n = 25, E \le r/2^{29}, \delta = 3/4)$.

---

## 1. Information-Theoretic Limits of Linear Shor Runs (Theorems 1–3)

### 1.1 Theorem 1 (`ShorECDLPLimits.collision_multiplicity_holevo_master`)
Let $\pi : \mathrm{Fin}\,N \to \mathbb{R}_{>0}$ satisfy $\sum_k \pi_k = 1$, and let $f : D \to \mathrm{Fin}\,N \to \alpha$ map each key $d \in D$ and class $k \in \mathrm{Fin}\,N$ to a group-register label. For fixed $d$, define the fibre density matrix $(\rho_d)_{ij} = \mathbf{1}[f_d(i) = f_d(j)]\sqrt{\pi_i \pi_j}$, diagonal reference state $\sigma = \operatorname{diag}(\pi)$, fibre size $n_k(d) = |\{l : f_d(l) = f_d(k)\}|$, fibre weight $W_{F(k)} = \sum_{l : f_d(l) = f_d(k)} \pi_l$, Rényi-2 excess $x_d = \sum_k \pi_k (n_k(d) - 1)$, and pairwise collision count $c(k, l) = |\{d \in D : f_d(k) = f_d(l)\}|$.

**Proof structure (`ShorECDLPLimits/Thm1.lean`).**
1. *Matrix Rényi-2 Trace Identity:* Direct matrix multiplication gives $(\rho_d^2 \sigma^{-1})_{kk} = W_{F(k)}$, hence $\operatorname{Tr}(\rho_d^2 \sigma^{-1}) = \sum_k W_{F(k)} = \sum_k \pi_k n_k(d) = 1 + x_d$.
2. *Operator-Free Relative Entropy & Jensen:* Because $\rho_d$ is block-rank-1 with eigenvalues $\{W_F\}$ and $\sigma$ is diagonal,
   $$D(\rho_d \Vert \sigma) = \sum_F W_F \ln W_F - \sum_k \pi_k \ln \pi_k = \sum_k \pi_k \ln\!\left(\frac{W_{F(k)}}{\pi_k}\right) \le \ln\!\left(\sum_k W_{F(k)}\right) = \ln(1 + x_d)$$
   by concavity of $\ln$.
3. *Arbitrary-Group Master & Three Corollaries:* Swapping sums gives $\sum_d x_d = \sum_k \pi_k \sum_{l \neq k} c(l, k)$. Whenever $c(k, l) \le B$ for all $k \neq l$, a second application of Jensen over $d \in D$ yields $\frac{1}{|D|}\sum_d D(\rho_d \Vert \sigma) \le \ln(1 + (N-1)B/|D|)$. We instantiate this master with:
   - *(a) Prime field $F$ (`arXiv:2611.31585` Thm 1):* distinct affine classes $(u_k, v_k)$ collide for at most $B = 1$ key $d \in F$.
   - *(b) Affine quotient $\Gamma \subseteq F \times F$ (`arXiv:2611.31585` Cor 2):* non-$\Gamma$-equivalent classes collide for at most $B = |\Gamma|$ keys.
   - *(c) Composite cyclic group $\mathbb{Z}/M\mathbb{Z}$ (original):* assuming $v_k = v_l \Rightarrow u_k \neq u_l$ and $v_k \neq v_l \Rightarrow \gcd((v_k - v_l)\bmod M,\, M) \le g_{\max}$, classes with $v_k = v_l$ never collide ($c(k, l) = 0 \le g_{\max}$), while for $v_k \neq v_l$ the linear congruence $(v_k - v_l)(d - d_0) \equiv 0 \pmod{M}$ has at most $\gcd((v_k - v_l)\bmod M,\, M) \le g_{\max}$ solutions, giving $B = g_{\max}$. $\square$

### 1.2 Theorem 2 (`ShorECDLPLimits.fano_multirun_and_convex_budget_frontier`)
**Proof structure (`ShorECDLPLimits/Thm2.lean`).**
1. *Binary Entropy & List-Decoding Fano:* Concavity of $\ln$ on $p(1/p) + (1-p)(1/(1-p)) = 2$ yields $h_2(p) \le 1$ on $[0, 1]$, converting the list-Fano conditional entropy bound $\log_2 r - I \le h_2(1 - P) + P\log_2 K + (1 - P)\log_2 r$ into $P \le (\sum_t \log_2(1 + (N_t - 1)/r) + 1) / (\log_2 r - \log_2 K)$.
2. *Convexity & Polytope Vertex Extremality:* We prove $x \mapsto \ln(e^x + c)$ ($c \ge 0$) has nonnegative second derivative $c e^x / (e^x + c)^2$, hence $f(y) = \mathrm{infoBits}(r, v, y)$ is convex and monotone nondecreasing for $r \ge 1, v > 0$. By strong induction on the count $m$ of strict interior coordinates $0 < y_i < y_{\max}$, moving $\delta = \min(y_i, y_{\max} - y_j)$ from the smaller to the larger interior coordinate never decreases $\sum f(y_i)$ and strictly reduces $m$, establishing $\sum_{i=1}^R f(y_i) \le k f(y_{\max}) + f(V - k y_{\max}) + (R - k - 1) f(0)$ for $k = \lfloor V / y_{\max} \rfloor$.
3. *`secp256k1` Certification:* At $K = 2^{80}, P = 99/100, R = 55$, pure rational power bounds (`2^255 < secp256k1_r`, `2^{29/10} < 747/100`, `(17/2)^55 < 2^171`) certify $55 f(258.9) + 1 < 0.99(\log_2 r - 80)$ (so $D > 258.9$ bits is strictly required). Using $\ln(1 + x) \le x$ and $\ln 2 > 1/2$, the leftover volume at $V = 30 B_0$ ($B_0 / v = 39{,}255{,}168 / 1{,}392{,}608$) plus $2^{40}$ zero-volume runs add strictly less than $2^{-71} + 2^{-71} = 2^{-70}$ bits. $\square$

### 1.3 Theorem 3 (`ShorECDLPLimits.sharpened_adaptive_multirun_bound` — Original)
**Proof structure (`ShorECDLPLimits/Thm3.lean`).**
For any real symmetric POVM effect $0 \le M \le I$ (meaning $0 \le v^\top M v \le \Vert v \Vert^2$ for all $v \in \mathbb{R}^N$), testing $v = e_j \pm e_k$ ($j \neq k$) gives
$$0 \le M_{jj} + M_{kk} \pm (M_{jk} + M_{kj}) \le 2 \implies |M_{jk} + M_{kj}| \le 1.$$
Since $\rho_d - \sigma$ is purely off-diagonal with $(j, k)$-entry $\mathbf{1}[f_d(j) = f_d(k)]\sqrt{\pi_j \pi_k}$,
$$|\operatorname{Tr}(M(\rho_d - \sigma))| = \left|\sum_{j < k} (M_{jk} + M_{kj}) \mathbf{1}[f_d(j) = f_d(k)] \sqrt{\pi_j \pi_k}\right| \le q_d.$$
When distinct classes collide for at most 1 key $d$, $\sum_d q_d \le \sum_{j < k} \sqrt{\pi_j \pi_k} = (L - 1)/2 \le (N - 1)/2$ where $L = (\sum_k \sqrt{\pi_k})^2 \le N$ by Cauchy–Schwarz, giving $\mathbb{E}_d[q_d] \le (L - 1)/(2r) \le (N - 1)/(2r)$. At $N = 2$ with $\pi = (1/2, 1/2)$, $M_2 = \frac{1}{2}\begin{pmatrix}1 & 1\\ 1 & 1\end{pmatrix}$ satisfies $0 \le M_2 \le I$ and achieves exact equality $\operatorname{Tr}(M_2(\rho - \sigma)) = 1/2 = (2 - 1)/2$. Summing across $R$ adaptive runs yields $P_{\mathrm{succ}} \le K/r + R(N - 1)/(2r)$, halving `arXiv:2611.31585` Theorem 2's $R(N - 1)/r$ term and raising the adaptive floor by $+1$ bit/run. $\square$

---

## 2. 6-Symmetry Windowing, Coherent Certificates, and Flagged-Run Decoding (Theorems 4–6)

### 2.1 Theorem 4 (`ShorECDLPLimits.unit_orbit_and_mixed_radix_eisenstein_tables`)
Representing $\mathbb{Z}[\omega]$ ($\omega^2 + \omega + 1 = 0$) as $\mathbb{Z} \times \mathbb{Z}$ with multiplication $(a, b) \cdot (c, d) = (ac - bd, ad + bc - bd)$, the six units generated by $\zeta = (1, 1) = 1 + \omega$ act on $\mathbb{Z}[\omega]/(2^W) \cong (\mathbb{Z}/2^W\mathbb{Z})^2$. Since $\gcd(3, 2^W) = 1$ and $2a \equiv 0 \pmod{2^W} \iff a \in \{0, 2^{W-1}\}$, $(0, 0)$ is a fixed point (1 orbit of size 1), the 3 nonzero multiples of $2^{W-1}$ form 1 orbit of size 3, and the remaining $4^W - 4$ elements have free orbits of size 6, giving $(4^W - 4)/6 + 2$ orbits (`10924` at $W = 8$, `43692` at $W = 9$).

For mixed-radix windows modulo $q \cdot 2^W$ where $7 = (3 + \omega)(2 - \omega)$, we construct the explicit CRT map $\varphi(a, b) = (a + b\omega_7 \bmod 7,\, (a \bmod 2^W, b \bmod 2^W))$ for $(q, \omega_7) \in \{((3, 1), 4), ((2, -1), 2)\}$, prove surjectivity (via $(2^W)^{-1} \in \mathbb{F}_7^\times$) and exact kernel $q \cdot 2^W \mathbb{Z}[\omega]$, and show $U$ acts freely and transitively on $\mathbb{F}_7^\times$. Every nonzero-$\mathbb{F}_7$ orbit has a unique representative $(1, y)$, contributing $4^W$ orbits, while the zero-$\mathbb{F}_7$ layer contributes $(4^W - 4)/6 + 2$ orbits, totaling $(7 \cdot 4^W - 4)/6 + 2$ (`19116` at $W = 7$). $\square$

### 2.2 Theorem 5 (`ShorECDLPLimits.coherent_outcome_lower_bound_and_coupling`)
We prove the exact branch identity $\gamma_x \mathbf{1}[\mathrm{good}] = 1 - N_{\mathrm{DO}} - 2 N_{\mathrm{P}} + \mathrm{corr}_x + \mathrm{rec}_x$ with $\mathrm{corr}_x \ge 0$ and $\mathrm{corr}_x = 0$ when $N_{\mathrm{DO}} + N_{\mathrm{P}} \le 1$, average over run randomness $(R_0, c, m)$, apply the reverse triangle inequality and complex finite Jensen's inequality $\Vert \sum_\omega w_\omega \hat A_\omega \Vert^2 \le \sum_\omega w_\omega \Vert \hat A_\omega \Vert^2$ to obtain $\mathbb{E}|\hat A|^2 \ge \frac{1}{r}\max(g_0\kappa - e_0, 0)^2$, prove the exact $\mathbb{Z}_r$ Parseval identity $\sum_u |\hat A(u)|^2 = \sum_P |A(P)|^2$ via finite geometric-series orthogonality for root-sign last additions, and construct the explicit joint coupling law $J((o', u), g, (b, o))$ realizing Lemma 2 (`lem:coupling`). $\square$

### 2.3 Theorem 6 (`ShorECDLPLimits.flagged_run_decoder_certification`)
Using the factorial absorption identity $(M + 1 - k)\binom{M + 1}{k} = (M + 1)\binom{M}{k}$, we prove the single-step integer inequality $\binom{M - A}{T}\binom{M + 1}{T} \le \binom{M + 1 - A}{T}\binom{M}{T}$, yielding monotonicity of $\mathrm{missProb}(M, A, \min(\mathrm{TRIES}, M))$ in $M$ and hence flagging monotonicity $q(b - 1, R' - 1) \le q(b, R')$. Conditioning the multinomial law on $k = n_F + n_N$ gives a nested binomial expectation $\mathrm{Bin}(k, \varphi/\Delta_0)$, where induction on $k$ via Pascal's recurrence proves stochastic dominance as $\varphi$ decreases to $\varphi_{\mathrm{LB}}$. This simultaneously certifies Theorem 3 and harness dominance for arbitrary good-subset decoding count $D$. $\square$

---

## 3. Closing Caveats #2 and #3 Without Heuristics (Theorems 7–9)

### 3.1 Theorem 7 (`ShorECDLPLimits.exact_weierstrass_affine_exception_propagation` — Original)
Over any finite additive abelian group $G$ of odd prime order $r > 2$, Lagrange's theorem gives $\mathrm{addOrderOf}(x) = r$ for all $x \neq 0$, so for every $c \in (\mathbb{Z}/r\mathbb{Z})^\times$ and $T_w \neq 0$, $B_w = c \cdot T_w \neq 0$ and $\{0, B_w, -B_w\}$ has cardinality exactly $3$ (since $2 \nmid r$). Hence for every $S_w \in G$ and $c$, the affine addition exception locus $\{R_0 \in G : A_w \in \{0, B_w, -B_w\}\}$ has exact size $3$ (exact probability $3/r$), and a union bound across $L$ additions gives $\le 3L/r$. For any unit-norm state $\psi$ with exception weight $p = \sum_{x \in E} \Vert \psi_x \Vert^2$, we prove:
- Conditioned good-branch state ($p < 1$): $D(\psi, \psi_{\mathrm{good}}) = \sqrt{p}$;
- Orthogonal-garbage state ($\langle \psi|_E, \varphi|_E \rangle = 0$): $D(\psi, \varphi) \le \sqrt{2p}$;
- Arbitrary adversarial error state ($\varphi = \psi$ outside $E$): $D(\psi, \varphi) \le 2\sqrt{p}$ (unconditionally for all $p \in [0, 1]$).

At `secp256k1`'s order $r$ and any $L \le 32$, $2\sqrt{3L/r} < 2^{-122}$ (exact margin $\approx 2^{-123.7}$). $\square$

### 3.2 Theorem 8 (`ShorECDLPLimits.unconditional_bdd_cvp_unique_recovery` — Original)
With modular distance $\mathrm{distMod}_r(x, y) = \min((x - y)\bmod r,\, (y - x)\bmod r)$, if any false key $d' \neq d$ lies within distance $E$ of $\theta_i$ alongside $d$, the triangle inequality forces $\mathrm{distMod}_r(z_i(d' - d), 0) \le 2E$ for all $i$. When $4E < r$ and $r$ is prime, each of the $r - 1$ nonzero shifts $\Delta = d' - d$ acts bijectively on $(\mathbb{Z}/r\mathbb{Z})^n$ and maps into a modular ball of exact size $4E + 1$, giving unconditional failure probability at most $(r - 1)((4E + 1)/r)^n$. Exact rational arithmetic (`norm_num`) certifies probability $\ge 1 - 2^{-20}$ on `secp256k1` at $(n = 19, E \le r/2^{17})$ (margin $2^{-29}$), $(n = 20, E \le r/2^{16})$ ($2^{-24}$), $(n = 28, E \le r/2^{12})$ ($2^{-24}$), and $(n = 34, E \le r/2^{11})$ ($2^{-50}$). $\square$

### 3.3 Theorem 9 (`ShorECDLPLimits.unconditional_lll_babai_polytime_recovery` — Original)
In `EuclideanSpace ℝ (Fin m)`:
1. *Babai's Nearest-Plane Theorem [Bab86]:* Defining Gram–Schmidt vectors $b_k^*$ and recursive rounding `babaiAux`, strong induction on $k$ proves $\mathrm{babaiNearestPlane}(b, v + e) = v$ for every $v \in \mathrm{span}_{\mathbb{Z}}(b)$ whenever $|\langle e, b_j^* \rangle| < \frac{1}{2}\Vert b_j^* \Vert^2$ (in particular $\Vert e \Vert < \frac{1}{2}\min_j \Vert b_j^* \Vert$).
2. *LLL Lovász Lower Bound [LLL82]:* For any $\delta$-LLL-reduced basis ($1/4 < \delta < 1$, $\alpha = (\delta - 1/4)^{-1}$), orthogonality gives $\Vert b_{j+1}^* + \mu_{j+1,j} b_j^* \Vert^2 = \Vert b_{j+1}^* \Vert^2 + \mu_{j+1,j}^2 \Vert b_j^* \Vert^2$, yielding $\Vert b_j^* \Vert^2 \ge \alpha^{-j} \Vert b_0^* \Vert^2$ and $\min_j \Vert b_j^* \Vert \ge \alpha^{-(m-1)/2} \lambda_1(\Lambda)$.
3. *Unconditional $\lambda_1$ Lower Bounds & `secp256k1` Certification:* We prove:
   - For the $(n + 1)$-dimensional scaled HNP lattice $\Lambda(z, r, W)$ ($W > 0$, $0 < T < \min(r, rW)$): $\Pr_z[\lambda_1(\Lambda(z, r, W)) < T] \le 2\lfloor T/W \rfloor ((2\lfloor T \rfloor + 1)/r)^n$. (The sharp condition $T < rW$ is necessary because $(0, \dots, 0, rW) \in \Lambda(z, r, W)$ always has norm $rW$.)
   - For the $n$-dimensional HNP lattice $\Lambda_z = \{v \in \mathbb{Z}^n : \exists a \in \mathbb{Z}_r,\ v_i \equiv a z_i \pmod r\}$ ($0 < T < r$): $\Pr_z[z = 0 \lor \lambda_1(\Lambda_z) < T] \le r^{-n} + (r - 1)((2\lfloor T \rfloor + 1)/r)^n$.
   - On `secp256k1` at $n = 25$ ($\sqrt{n} = 5$, $(n-1)/2 = 12$), exact rational arithmetic certifies recovery probability $\ge 1 - 2^{-20}$ at $(E \le r/2^{22}, \delta = 39/40)$ (margin $2^{-46.7}$) and $(E \le r/2^{29}, \delta = 3/4)$ (margin $2^{-60.9}$). $\square$

---

## 4. Scope Notes and Formalization Boundaries

- Primality of `secp256k1_r` and the elliptic-curve group order identity $|E(\mathbb{F}_p)| = \texttt{secp256k1\_r}$ are standard cryptographic facts not separately formalized; Theorems 7–9 take `Nat.Prime r` in their general statements and certify the explicit numerical bounds directly for `secp256k1_r`.
- Quantum circuit gate/qubit counts (`arXiv:2611.31585` Tables 2–3), 256-bit reversible circuit replay, and empirical Monte Carlo confidence intervals are outside scope.
- Theorem 3's adaptive hybrid bound is stated with its telescoping step $P_{\mathrm{succ}} \le K/r + \sum_j \delta_j$ taken as an abstract sum inequality (the per-round hybrid-argument decomposition itself is not re-derived).
- Theorem 9 proves Babai's exact recovery guarantee and the LLL Lovász bound for any $\delta$-LLL-reduced basis, without formalizing the swap-loop termination/runtime of computing an LLL basis. Its Babai recovery, LLL Lovász bound, unconditional $\lambda_1$ lattice bounds, and `secp256k1` numerical certifications are stated as modular conjuncts rather than composed into a single monolithic wrapper theorem.

---

## Methodology and Verification

Problem formulation, theorem scoping, literature alignment, and final review were led by Saurabh Kumar, with AI-assisted Lean 4 formalization and independent cross-model audit tooling (Claude Code / Opus and Antigravity / Gemini) used under author direction for proof drafting, symbolic checking, and edge-case review. All nine theorems are mechanically checked by the Lean 4 kernel (`v4.35.0` + Mathlib) with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified locally against `Challenge.lean` via multi-kernel `lake comparator --paranoid`.

---

## References

- **[GXCG26]** Y. Guang, Y. Xiong, Y. Chen, and X. Gao, *How Small Can a Single Shor Run Be? Limits and Constructions for secp256k1*, `arXiv:2611.31585` (2026).
- **[LLL82]** A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring Polynomials with Rational Coefficients*, Math. Ann. 261, 515–534 (1982), `doi:10.1007/BF01457454`.
- **[Bab86]** L. Babai, *On Lovász' Lattice Reduction and the Nearest Lattice Point Problem*, Combinatorica 6(1), 1–13 (1986), `doi:10.1007/BF02579403`.
- **[KZEBG26]** T. Khattar, A. Zalcman, M. Ekerå, R. Babbush, and C. Gidney, *Quantum attacks on elliptic curve cryptography within the block times of most cryptocurrencies*, `arXiv:2612.13694` (2026).
- **[Eke19]** M. Ekerå, *Revisiting Shor's quantum algorithm for computing general discrete logarithms*, `arXiv:1905.09084` (2019).
- **[GLV01]** R. P. Gallant, R. J. Lambert, and S. A. Vanstone, *Faster Point Multiplication on Elliptic Curves with Efficient Endomorphisms*, CRYPTO 2001, LNCS 2139, pp. 190–200 (2001), `doi:10.1007/3-540-44647-8_11`.
