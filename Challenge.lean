/-
Copyright 2025 The Formal Conjectures Authors (original `Erdos421` & `Set.HasDensity` spec);
2026 Tyler Wildberger and Anugya Sood (stock-Mathlib Palomar `v0.4` challenge specification for `JSP-000346`).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem #421 (`JSP-000346`): Increasing Density-1 Sequence with Distinct Consecutive-Block Products

Stock-`Mathlib` Lean `v4.36.0` Palomar `v0.4` challenge specification matching
`FormalConjectures/ErdosProblems/421.lean` (`namespace Erdos421`) and
`FormalConjecturesForMathlib/Data/Set/Density.lean` (`Set.partialDensity`, `Set.HasDensity`)
verbatim, formalizing Kyle Pratt's *A "Digested" Proof of Erdős Problem #421* (`[Pratt26]`):

1. **Unconditional Greedy Prime-Interval Construction & Proposition 2.1
   (`prattSeq_strictMono_and_blockProd_injOn`):** Pratt's greedy prime-interval sequence `prattSeq`
   is strictly increasing, starts at `prattSeq 0 = 2`, contains every prime, and has pairwise
   distinct consecutive-block products `∏ i ∈ Finset.Icc u v, prattSeq i` on `{(u, v) | u ≤ v}`
   unconditionally.
2. **Unconditional Elementary Jarník Logarithmic-Convexity Curve Point Bound
   (`jarnik_consecutive_prod_solutions_bound`):** Completely eliminates the external Dimension
   Growth Conjecture dependency (`Lemma 6.1`: Castryck–Cluckers–Dittmann–Nguyen 2020) from Section 6
   of `[Pratt26]`, bounding positive integer solutions `(x, y) ∈ [1, Z + L] × [1, Z]` to
   `∏_{ℓ < L} (x + ℓ) = ∏_{k < K} (y + k)` (`1 ≤ K < L`) by `O(L^2 + Z^{2/3})` with zero algebraic
   geometry.
3. **Unconditional Pratt Proposition 2.3 (`pratt_prop_2_3_small_rejected_prime_gaps_o`):** The total
   length of small rejected prime gaps `p_{k+1} - p_k ≤ p_k^{5/72}` up to `N` is `o(N)`
   unconditionally (`O(N^{17/18})`), mechanizing all of Sections 4, 5, and 6 of `[Pratt26]`.
4. **Pratt Proposition 2.2 (`pratt_prop_2_2_large_prime_gaps_o`) & Main Erdős #421 Reduction
   (`erdos_421_of_harman_short_intervals`):** Cleanly isolates Harman's short-interval prime theorem
   (`[n - n^{1/18}, n]`, `Lemma 3.1`) as the sole explicit analytic hypothesis (`0` custom axioms)
   to derive `Proposition 2.2` and the exact `FormalConjectures` `erdos_421` statement witnessed by
   `d = prattSeq`.
5. **Unconditional Sharp Boundary Obstructions & Pratt Proposition 7.1
   (`one_not_mem_range_of_blockProd_injOn`, `identity_and_shifted_sequences_not_blockProd_injOn`,
   `pratt_prop_7_1_complement_sqrt_lower_bound`):** Certifies forced unit exclusion `1 ∉ range d`,
   failure of `i + 1` and `i + 2`, and Pratt's sharp `(1/3 - o(1)) √N` (and `(1 - o(1)) √N` at
   density `1`) complement lower bound.

*References:*
- [erdosproblems.com/421](https://www.erdosproblems.com/421)
- [ErGr80] P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number
  theory*, Monographies de L'Enseignement Mathématique 28 (1980), p. 84.
- [Pratt26] K. Pratt, *A "digested" proof of Erdős Problem #421*
  (`https://www.erdosproblems.com/static/421-Pratt.pdf`, 2026).
-/

@[expose] public section

namespace Set

/-- Partial density of `A ⊆ ℕ` relative to `S` up to `n`, matching
`FormalConjecturesForMathlib/Data/Set/Density.lean` verbatim. -/
noncomputable def partialDensity (A : Set ℕ) (S : Set ℕ := Set.univ) (n : ℕ) : ℝ :=
  (((A ∩ S) ∩ Set.Iio n).ncard : ℝ) / ((S ∩ Set.Iio n).ncard : ℝ)

/-- Natural density predicate `A.HasDensity α S`, matching
`FormalConjecturesForMathlib/Data/Set/Density.lean` verbatim. -/
def HasDensity (A : Set ℕ) (α : ℝ) (S : Set ℕ := Set.univ) : Prop :=
  Filter.Tendsto (A.partialDensity S) Filter.atTop (nhds α)

end Set

open Set Filter
open scoped BigOperators Topology Classical

namespace Erdos421

/-- The `k`-th prime number (`primeAt 0 = 2`, `primeAt 1 = 3`, `primeAt 2 = 5`, ...). -/
noncomputable def primeAt (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

/-- `0`-indexed increasing enumeration of a finite set `B : Finset ℕ`. -/
noncomputable def enumFinset (B : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < B.card then B.orderEmbOfFin rfl ⟨i, h⟩ else 0

/-- Finite-set consecutive-block product-distinctness (`Pratt Definition 1.2`). -/
def IsProductDistinctFinset (B : Finset ℕ) : Prop :=
  ∀ ⦃u v u' v' : ℕ⦄,
    u ≤ v → v < B.card → u' ≤ v' → v' < B.card →
    (∏ i ∈ Finset.Icc u v, enumFinset B i) = (∏ j ∈ Finset.Icc u' v', enumFinset B j) →
    u = u' ∧ v = v'

/-- Pratt's greedy prime-interval finite approximations `𝒜_{p_k}` (`[Pratt26]`, eq. `(2.1)`). -/
noncomputable def prattFinset : ℕ → Finset ℕ
  | 0 => {2}
  | k + 1 =>
    let cand := prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1))
    if IsProductDistinctFinset cand then cand else insert (primeAt (k + 1)) (prattFinset k)

/-- Whether the prime interval `(primeAt k, primeAt (k + 1))` is rejected in Pratt's greedy
construction. -/
def IsRejectedPrimeGap (k : ℕ) : Prop :=
  ¬ IsProductDistinctFinset (prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1)))

/-- Pratt's infinite product-distinct set `𝒜 = ⋃_k 𝒜_{p_k} ⊆ ℕ`. -/
noncomputable def prattSet : Set ℕ :=
  ⋃ k : ℕ, (prattFinset k : Set ℕ)

/-- Strictly increasing enumeration `0 ↦ d₀ < d₁ < d₂ < ...` of `prattSet`. -/
noncomputable def prattSeq : ℕ → ℕ :=
  Nat.nth (· ∈ prattSet)

/-- Harman's short-interval prime density theorem (`[Pratt26]`, Lemma 3.1; Harman 2007, Theorem 9.2):
the proportion of positive integers `n ≤ N` for which `[n - n^{1/18}, n]` contains no prime tends
to `0` as `N → ∞`. -/
def HarmanShortIntervalPrimes : Prop :=
  Tendsto
    (fun N : ℕ =>
      (((Finset.Icc 1 N).filter fun n : ℕ =>
        ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 18) ≤ (p : ℝ) ∧ p ≤ n).card : ℝ) /
        (N : ℝ))
    atTop (nhds 0)

/-- **Unconditional Pratt Section 2 & Proposition 2.1 (`prattSeq_strictMono_and_blockProd_injOn`):**
Pratt's greedy prime-interval sequence `prattSeq` is strictly increasing, satisfies `1 ≤ prattSeq 0`
(`prattSeq 0 = 2`), contains every prime number, and has pairwise distinct consecutive-block
products on `{(u, v) : ℕ × ℕ | u ≤ v}` unconditionally. -/
theorem prattSeq_strictMono_and_blockProd_injOn :
    StrictMono prattSeq ∧ 1 ≤ prattSeq 0 ∧ prattSeq 0 = 2 ∧
    (∀ p : ℕ, p.Prime → p ∈ Set.range prattSeq) ∧
    {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, prattSeq i := by
  sorry

/-- **Unconditional Elementary Jarník Logarithmic-Convexity Replacement of CCDN (`Lemma 6.5`):**
For all `1 ≤ K < L` and `Z : ℕ`, the number of positive integer solutions `(x, y)` with
`1 ≤ x ≤ Z + L`, `1 ≤ y ≤ Z`, and `∏_{j < L} (x + j) = ∏_{j < K} (y + j)` is at most
`2 * L ^ 2 + 2 * (⌊((2 * Z + L : ℕ) : ℝ) ^ (1 / 3)⌋₊ + 1) ^ 2`. -/
theorem jarnik_consecutive_prod_solutions_bound {K L : ℕ} (Z : ℕ) (hK : 1 ≤ K) (hKL : K < L) :
    (((Finset.Icc 1 (Z + L)) ×ˢ (Finset.Icc 1 Z)).filter fun p : ℕ × ℕ =>
      (∏ j ∈ Finset.range L, (p.1 + j)) = ∏ j ∈ Finset.range K, (p.2 + j)).card ≤
    2 * L ^ 2 + 2 * (⌊((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2 := by
  sorry

/-- **Unconditional Pratt Proposition 2.3 (`[Pratt26]`, Sections 4–6 at `θ = 5 / 72`):**
The total length of small rejected prime gaps `p_{k+1} - p_k ≤ p_k^{5/72}` with `p_k ≤ N` is
`o(N)` as `N → ∞` unconditionally (with zero algebraic-geometry or analytic-number-theory
hypotheses). -/
theorem pratt_prop_2_3_small_rejected_prime_gaps_o :
    Tendsto
      (fun N : ℕ =>
        (((∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ =>
            primeAt k ≤ N ∧ IsRejectedPrimeGap k ∧
            ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤ (primeAt k : ℝ) ^ ((5 : ℝ) / 72)),
          (primeAt (k + 1) - primeAt k)) : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  sorry

/-- **Pratt Proposition 2.2 (`[Pratt26]`, Section 3):**
Assuming `HarmanShortIntervalPrimes` (`Lemma 3.1`), the total length of large prime gaps
`p_{k+1} - p_k > p_k^{5/72}` with `p_k ≤ N` is `o(N)` as `N → ∞`. -/
theorem pratt_prop_2_2_large_prime_gaps_o (hHarman : HarmanShortIntervalPrimes) :
    Tendsto
      (fun N : ℕ =>
        (((∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ =>
            primeAt k ≤ N ∧
            (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)),
          (primeAt (k + 1) - primeAt k)) : ℕ) : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  sorry

/-- **Erdős Problem #421 (`JSP-000346`) from Harman's Short-Interval Prime Theorem:**
Matches `FormalConjectures/ErdosProblems/421.lean` (`Erdos421.erdos_421`) verbatim on the target
conclusion, witnessed explicitly by `d = prattSeq` with `0` custom axioms. -/
theorem erdos_421_of_harman_short_intervals (hHarman : HarmanShortIntervalPrimes) :
    ∃ (d : ℕ → ℕ), StrictMono d ∧ 1 ≤ d 0 ∧ HasDensity (Set.range d) 1 ∧
    {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i := by
  sorry

/-- **Sharp Unit-Exclusion Boundary Lemma:** Every sequence `d : ℕ → ℕ` with pairwise distinct
consecutive-block products on `{(u, v) | u ≤ v}` satisfies `1 ∉ Set.range d`. -/
theorem one_not_mem_range_of_blockProd_injOn {d : ℕ → ℕ}
    (hinj : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i) :
    1 ∉ Set.range d := by
  sorry

/-- **Naive Consecutive-Integer Counterexamples:** Neither `d i = i + 1` nor `d i = i + 2` has
injective consecutive-block products (`1 * 2 = 2` and `2 * 3 = 6`). -/
theorem identity_and_shifted_sequences_not_blockProd_injOn :
    (¬ {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, (i + 1)) ∧
    (¬ {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, (i + 2)) := by
  sorry

/-- **Unconditional Pratt Proposition 7.1 (`[Pratt26]`, Section 7 — Sharp `√N` Complement Bound):**
Every strictly increasing sequence `d : ℕ → ℕ` with distinct consecutive-block products omits at
least `(⌊√N⌋ - 2) / 3` integers in `[1, N]` unconditionally, and if `HasDensity (Set.range d) 1`,
omits at least `(1 - ε) √N` integers in `[1, N]` eventually for every `ε > 0`. -/
theorem pratt_prop_7_1_complement_sqrt_lower_bound {d : ℕ → ℕ} (hmono : StrictMono d)
    (hinj : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i) :
    (∀ N : ℕ, Nat.sqrt N ≤ 3 * (Set.Icc 1 N \ Set.range d).ncard + 2) ∧
    (HasDensity (Set.range d) 1 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) - ε) * Real.sqrt (N : ℝ) ≤ ((Set.Icc 1 N \ Set.range d).ncard : ℝ)) := by
  sorry

end Erdos421
