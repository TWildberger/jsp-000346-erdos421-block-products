# Clean-Room Public Exposition & Specification Audit — `JSP-000346` (`Erdős Problem #421`)

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)

## 1. Clean-Room Provenance Attestation

This formalization was constructed **100% from scratch in a clean room** over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) on `leanprover/lean4:v4.36.0`, consulting exclusively:
1. Kyle Pratt's public mathematical exposition *A "digested" proof of Erdős Problem #421* (`https://www.erdosproblems.com/static/421-Pratt.pdf`, 19 pages); and
2. The public problem specification in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/421.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`).

No third-party Lean proof repositories (`plby/lean-proofs`, `Animish-Sharma/Erdos`, or any other external proof code) were ever fetched, read, or inspected. Both known prior non-Palomar community repositories are transparently cited in `formalization.yaml` under `related_formalizations`.

---

## 2. Exact `FormalConjectures` Alignment Audit

Upstream `FormalConjectures/ErdosProblems/421.lean` states:

```lean
namespace Erdos421

theorem erdos_421 :
    ∃ (d : ℕ → ℕ), StrictMono d ∧ 1 ≤ d 0 ∧ HasDensity (Set.range d) 1 ∧
    {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i
```

where `FormalConjecturesForMathlib/Data/Set/Density.lean` defines:

```lean
namespace Set

noncomputable def partialDensity (A : Set ℕ) (S : Set ℕ := Set.univ) (n : ℕ) : ℝ :=
  (((A ∩ S) ∩ Set.Iio n).ncard : ℝ) / ((S ∩ Set.Iio n).ncard : ℝ)

def HasDensity (A : Set ℕ) (α : ℝ) (S : Set ℕ := Set.univ) : Prop :=
  Filter.Tendsto (A.partialDensity S) Filter.atTop (nhds α)

end Set
```

- `Challenge.lean` and `Solution.lean` reproduce `Set.partialDensity` and `Set.HasDensity` **verbatim** (including default parameter `(S : Set ℕ := Set.univ)`), so `HasDensity (Set.range d) 1` elaborates to `Filter.Tendsto ((Set.range d).partialDensity Set.univ) Filter.atTop (nhds 1)` identically to `FormalConjectures`.
- `Erdos421.erdos_421_of_harman_short_intervals` reproduces the exact existential conclusion of `Erdos421.erdos_421` verbatim inside `namespace Erdos421`, witnessed explicitly by Pratt's sequence `d = prattSeq`.

---

## 3. Dependency & Scope Audit of Pratt's Proof (`421-Pratt.pdf`)

| Pratt Paper Section / Result | External Literature Dependency in `421-Pratt.pdf` | Status in This Lean `4.36.0` Package |
| :--- | :--- | :--- |
| **Section 2 — Proposition 2.1** (Greedy prime-interval sequence $\mathcal{A}$ is strictly increasing, contains all primes, and is consecutive-block product-distinct) | None | **100% Unconditional** (`Erdos421.prattSeq_strictMono_and_blockProd_injOn`) |
| **Section 6 — Lemma 6.1 & Lemma 6.5** (Counting positive integer solutions to $\prod_{\ell < L}(x+\ell) = \prod_{k < K}(y+k)$ on $y \le Z$) | Castryck, Cluckers, Dittmann, and Nguyen (*Algebra & Number Theory* **14**, 2020, Theorem 3 — uniform Dimension Growth Conjecture on affine algebraic curves) | **100% Unconditional — External Dependency Eliminated!** Replaced by an original elementary 1D implicit-curve Cauchy–Schwarz strict-convexity ($g''(x) > 0$ on $x \ge 2L^2$) + Jarník secant-slope pigeonhole bound $2L^2 + 2(\lfloor(2Z+L)^{1/3}\rfloor + 1)^2$ (`Erdos421.jarnik_consecutive_prod_solutions_bound`) |
| **Sections 4–5 — Lemmas 4.1–4.2, 5.1–5.6, Propositions 4.3, 5.7, & Proposition 2.3** (Small rejected prime gaps $p_{k+1} - p_k \le p_k^{5/72}$ contribute $o(N)$) | CCDN 2020 (eliminated above) + Bertrand's postulate (in stock Mathlib) | **100% Unconditional** (`Erdos421.pratt_prop_2_3_small_rejected_prime_gaps_o`, proving explicit $O(N^{17/18})$ decay) |
| **Section 7 — Proposition 7.1** (Any product-distinct sequence omits $\ge (1 - o(1))\sqrt{N}$ integers in $[1, N]$ at density $1$, and $\ge (\lfloor\sqrt{N}\rfloor - 2)/3$ unconditionally) | None | **100% Unconditional** (`Erdos421.pratt_prop_7_1_complement_sqrt_lower_bound`) |
| **Section 3 — Lemma 3.1 & Proposition 2.2** (Short-interval primes in $[n - n^{1/18}, n]$ for almost all $n \le N \implies$ large prime gaps $p_{k+1} - p_k > p_k^{5/72}$ contribute $o(N)$) | Harman (2007, *Prime-Detecting Sieves*, Theorem 9.2) / Wong (1996) / Watt (1995 Kloosterman-sum twisted fourth moment of $\zeta(s)$ & spectral large sieve for Maass cusp forms) | **Cleanly Isolated Hypothesis (`0` Custom Axioms):** `HarmanShortIntervalPrimes` passed explicitly to `Erdos421.pratt_prop_2_2_large_prime_gaps_o` and `Erdos421.erdos_421_of_harman_short_intervals`; declared under `fidelity.divergences` (`category: scope_restriction`) in `formalization.yaml` |

---

## 4. Non-Vacuity & Sharp Boundary Checks

1. **Concrete Witness Non-Vacuity:** `Erdos421.prattSeq_strictMono_and_blockProd_injOn` proves unconditionally (with `0` hypotheses) that `prattSeq` exists, satisfies `prattSeq 0 = 2`, is `StrictMono`, contains every prime number, and satisfies `{(u, v) | u ≤ v}.InjOn (fun (u, v) => ∏ i ∈ Finset.Icc u v, prattSeq i)`.
2. **Sharp Unit Obstruction (`1 ∉ Set.range d`):** `Erdos421.one_not_mem_range_of_blockProd_injOn` proves that no sequence with distinct consecutive-block products can include `1` (explaining why `prattSeq 0 = 2` is sharp).
3. **Failure of Consecutive-Integer Sequences (`i + 1` and `i + 2`):** `Erdos421.identity_and_shifted_sequences_not_blockProd_injOn` certifies concrete block collisions (`1 * 2 = 2` and `2 * 3 = 6`).
4. **Compile-Time Axiom & Parity Gate (`Audit.lean`):** Confirms all 8 theorems in `Solution.lean` use only `[propext, Classical.choice, Quot.sound]` and share byte-identical public signatures and definitions with `Challenge.lean`.
