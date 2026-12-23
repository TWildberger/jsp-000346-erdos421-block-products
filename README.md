# Erdős Problem #421 (`JSP-000346`): Pratt's Greedy Prime-Interval Construction & Elementary Jarník-Convexity Curve Bound in Lean `4.36.0`

**Authors:** Tyler Wildberger (ORCID `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID `0009-0007-0497-5998`)  
**License:** Apache-2.0 (`Palomar v0.4`)  
**Toolchain & Dependencies:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)  
**Axiom Footprint:** `[propext, Classical.choice, Quot.sound]` exclusively (`0` `sorry` in `Solution.lean`, `0` custom axioms, `0` `native_decide`)

---

## 1. Mathematical Overview

**Erdős Problem #421** (Erdős and Graham 1980, p. 84; `FormalConjectures/ErdosProblems/421.lean`; `JSP-000346`) asks whether there exists a strictly increasing sequence $1 \le d_0 < d_1 < d_2 < \dots$ of natural density $1$ whose consecutive-block products
$$\prod_{u \le i \le v} d_i \qquad (0 \le u \le v)$$
are all pairwise distinct.

In *A "digested" proof of Erdős Problem #421* (`421-Pratt.pdf`, 2026), Kyle Pratt constructs such a set $\mathcal{A} = \bigcup_{k \ge 0} \mathcal{A}_{p_k}$ greedily across prime intervals: starting from $\mathcal{A}_{p_0} = \{2\}$, at step $k + 1$ one adjoins the full prime interval $(p_k, p_{k+1}]$ if $\mathcal{A}_{p_k} \cup (p_k, p_{k+1}]$ remains consecutive-block product-distinct, and otherwise adjoins only the prime endpoint $\{p_{k+1}\}$. Because inserting a prime never creates a block-product collision (**Proposition 2.1**), $\mathcal{A}$ is infinite, strictly increasing (`prattSeq`), contains every prime, and has pairwise distinct consecutive-block products unconditionally. Moreover, $[1, N] \setminus \mathcal{A}$ consists solely of $\{1\}$ together with sub-intervals of rejected prime gaps $(p_k, p_{k+1})$.

At parameter $\theta = 5/72 \in (1/18, 1/12)$, Pratt partitions the complement $[1, N] \setminus \mathcal{A}$ into:
1. **Large prime gaps** $p_{k+1} - p_k > p_k^{5/72}$ (**Section 3, Proposition 2.2**), bounded by $o(N)$ via **Harman's short-interval prime theorem** (**Lemma 3.1**: Harman 2007, *Prime-Detecting Sieves*, Theorem 9.2, guaranteeing a prime in $[n - n^{1/18}, n]$ for all $n \le N$ outside $o(N)$ exceptions); and
2. **Small rejected prime gaps** $p_{k+1} - p_k \le p_k^{5/72}$ (**Sections 4–6, Proposition 2.3**), bounded by $o(N)$ via prime-divisor separation of colliding blocks, Stirling/combinatorial block-length bounds, and an upper bound on integer points on the consecutive-product curves $\prod_{0 \le \ell < L} (x + \ell) = \prod_{0 \le k < K} (y + k)$ ($1 \le K < L$).

### Key Clean-Room Mathematical Innovation: Elementary Elimination of CCDN (2020)

In Section 6 of `421-Pratt.pdf`, Pratt appeals to **Castryck, Cluckers, Dittmann, and Nguyen's uniform Dimension Growth Conjecture theorem** (*Algebra & Number Theory* **14**, 2020, Theorem 3 — **Lemma 6.1**) on irreducible components of affine algebraic curves over $\mathbb{Q}$ to obtain $O((L Z^{1/2} + L^4) \log Z)$ solutions to $\prod_{\ell < L} (x + \ell) = \prod_{k < K} (y + k)$ on $1 \le y \le Z$.

In `Erdos421Proofs/JarnikConvexity.lean`, we **completely eliminate this algebraic-geometry dependency** with a self-contained real-analytic + combinatorial proof over stock `Mathlib`:
- Viewing $\sum_{j=0}^{K-1} \log(y + j) = \sum_{i=0}^{L-1} \log(x + i)$ as defining a smooth implicit curve $y = g(x)$ on $x \ge 2 L^2$ (`implicitCurve K L`), we compute $g''(x)$ explicitly via implicit differentiation and apply the **Cauchy–Schwarz inequality** (`sum_inv_sq_lt_mul_sum_inv_sq` vs. `sq_sum_inv_le_card_mul_sum_inv_sq`) together with $y \ge x \cdot (x + 1)^{1/K} > (1 + 1/K) x$ (`y_gt_one_add_inv_K_mul_x`) to prove **strict convexity** $g''(x) > 0$ for all $x \ge 2 L^2$ without irreducibility decompositions or Bézout/determinant machinery.
- By **Jarník's 1926 secant-slope pigeonhole argument**, consecutive integer lattice points $(x_r, y_r)$ on $y = g(x)$ with $x_r \ge 2 L^2$ induce pairwise distinct reduced coprime step vectors $(\tilde{a}_r, \tilde{b}_r) \in \mathbb{N}_+^2$ whose coordinate sums satisfy $\sum_r (\tilde{a}_r + \tilde{b}_r) \le 2Z + L$, yielding the explicit unconditional bound (`jarnik_consecutive_prod_solutions_bound`):
  $$\#\bigl\{(x, y) \in [1, Z + L] \times [1, Z] : \prod_{j < L} (x + j) = \prod_{j < K} (y + j)\bigr\} \;\le\; 2 L^2 + 2\bigl(\lfloor (2Z + L)^{1/3} \rfloor + 1\bigr)^2.$$
- Because $\frac{2}{3} + 3\theta = \frac{2}{3} + \frac{15}{72} = \frac{7}{8} < 1$ at $\theta = 5/72$ and Lemma 5.2 already constrains Type-III predecessor primes to $t < p_t \le 2 Z^{72/139} \le 2 Z^{11/20}$ ($\frac{11}{20} + \frac{15}{72} = \frac{273}{360} < \frac{7}{8}$), **Pratt's entire recursive counting argument closes in a single step**, proving **Proposition 2.3 completely unconditionally** with explicit power saving $O(N^{17/18}) = o(N)$!

### Scope-Transparent Treatment of Harman's Short-Interval Prime Input (`0` Custom Axioms)

Harman's short-interval prime theorem in $[n - n^{1/18}, n]$ (**Lemma 3.1**) relies on Watt's 1995 Kloosterman-sum twisted fourth moment of $\zeta(s)$ and spectral large-sieve inequalities for Maass cusp forms — deep analytic number theory not yet present in stock `Mathlib` (and provably unobtainable from the Prime Number Theorem $\pi(x) \sim x/\log x$ alone). Rather than introducing any custom axiom, `HarmanShortIntervalPrimes` is isolated cleanly as the sole explicit theorem hypothesis in `pratt_prop_2_2_large_prime_gaps_o` and `erdos_421_of_harman_short_intervals`.

---

## 2. Exported Theorems Verified by `comparator.json` and `Audit.lean`

All eight public theorems reside in `namespace Erdos421` (`Challenge.lean` / `Solution.lean`), using `Set.partialDensity` and `Set.HasDensity` matching `FormalConjecturesForMathlib/Data/Set/Density.lean` verbatim:

| # | Theorem (`Erdos421.*`) | Hypotheses | Mathematical Content |
| :- | :--- | :--- | :--- |
| 1 | `prattSeq_strictMono_and_blockProd_injOn` | **Unconditional** | **Pratt Proposition 2.1:** `StrictMono prattSeq`, `prattSeq 0 = 2`, every prime lies in `Set.range prattSeq`, and `{(u, v) | u ≤ v}.InjOn (fun (u, v) => ∏ i ∈ Finset.Icc u v, prattSeq i)`. |
| 2 | `jarnik_consecutive_prod_solutions_bound` | **Unconditional** | **Elementary replacement of CCDN 2020 (`Lemma 6.1` & `Lemma 6.5`):** Positive integer solutions $(x, y) \in [1, Z+L] \times [1, Z]$ to $\prod_{j < L}(x+j) = \prod_{j < K}(y+j)$ ($1 \le K < L$) are bounded by $2L^2 + 2(\lfloor (2Z+L)^{1/3}\rfloor + 1)^2$. |
| 3 | `pratt_prop_2_3_small_rejected_prime_gaps_o` | **Unconditional** | **Pratt Proposition 2.3 (Sections 4–6):** Total length of small rejected prime gaps $p_{k+1} - p_k \le p_k^{5/72}$ with $p_k \le N$ is $o(N)$ ($O(N^{17/18})$) unconditionally. |
| 4 | `pratt_prop_2_2_large_prime_gaps_o` | `HarmanShortIntervalPrimes` | **Pratt Proposition 2.2 (Section 3):** Total length of large prime gaps $p_{k+1} - p_k > p_k^{5/72}$ with $p_k \le N$ is $o(N)$. |
| 5 | `erdos_421_of_harman_short_intervals` | `HarmanShortIntervalPrimes` | **Erdős Problem #421 (`FormalConjectures` `erdos_421`):** $\exists d : \mathbb{N} \to \mathbb{N}$, `StrictMono d ∧ 1 ≤ d 0 ∧ HasDensity (Set.range d) 1 ∧ {(u, v) | u ≤ v}.InjOn (∏ i ∈ Icc u v, d i)`, witnessed by `d = prattSeq`. |
| 6 | `one_not_mem_range_of_blockProd_injOn` | **Unconditional** | Any sequence $d$ with pairwise distinct consecutive-block products satisfies $1 \notin \operatorname{range}(d)$. |
| 7 | `identity_and_shifted_sequences_not_blockProd_injOn` | **Unconditional** | Neither $d_i = i + 1$ ($1 \cdot 2 = 2$) nor $d_i = i + 2$ ($2 \cdot 3 = 6$) has injective consecutive-block products. |
| 8 | `pratt_prop_7_1_complement_sqrt_lower_bound` | **Unconditional** | **Pratt Proposition 7.1 (Section 7):** Every strictly increasing consecutive-block product-distinct sequence omits at least $(\lfloor\sqrt{N}\rfloor - 2)/3$ elements of $[1, N]$, and omits at least $(1 - \varepsilon)\sqrt{N}$ elements eventually whenever `HasDensity (Set.range d) 1`. |

---

## 3. Package Layout

- `Challenge.lean` — Frozen public definitions (`Set.partialDensity`, `Set.HasDensity`, `Erdos421.*`) and the 8 `sorry`-stubbed target theorem statements.
- `Solution.lean` — Complete proof implementation matching `Challenge.lean` byte-for-byte on all public definitions and theorem signatures (`0` `sorry`).
- `Audit.lean` — Compile-time metaprogramming audit verifying that all 8 theorems depend strictly on `[propext, Classical.choice, Quot.sound]` and enforcing byte-exact declaration-skeleton parity between `Challenge.lean` and `Solution.lean`.
- `Erdos421Proofs/`
  - `Basic.lean` — Natural-density complement lemmas, boundary counterexamples (`1 ∉ range d`, `i + 1`, `i + 2`), and unconditional **Proposition 7.1** (`(1 - o(1))\sqrt{N}` complement lower bound via `a(a+2) \cdot (a+1)^2 = (a(a+1)) \cdot ((a+1)^2 - 1)`).
  - `Construction.lean` — `primeAt`, Bertrand's postulate (`primeAt (k + 1) < 2 * primeAt k`), `prattFinset`, `prattSet`, `prattSeq`, unconditional **Proposition 2.1**, and complement reduction to rejected prime gaps.
  - `JarnikConvexity.lean` — 1D implicit curve $y = g(x)$, Cauchy–Schwarz second-derivative strict convexity on $x \ge 2L^2$, and Jarník secant-slope pigeonhole bound $O(L^2 + Z^{2/3})$.
  - `HarmanReduction.lean` — Section 3 derivation of **Proposition 2.2** from `HarmanShortIntervalPrimes`.
  - `RejectedWitness.lean` — Section 4 witness extraction and Stirling-free $O(p_{k+1}^{5/72})$ block-length bound (**Lemmas 4.1 & 4.2**), plus Section 5 prime-factor collision decomposition (**Lemmas 5.1, 5.2, 5.3** with $72/139 \le 11/20$).
  - `RejectedCounting.lean` — Section 5–6 bounds on $R_1(Z)$, $R_2(Z)$, $R_3(Z)$, equal-multiplier chain amplification (**Lemma 5.6 & Proposition 5.7**), **Proposition 4.3**, and unconditional **Proposition 2.3**.
- `comparator.json` & `formalization.yaml` — Palomar `v0.4` machine verification configuration and structured metadata.

---

## 4. Reproducing Verification Locally

```bash
lake build
lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```
