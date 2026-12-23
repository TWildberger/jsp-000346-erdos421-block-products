/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos421Proofs.Basic
public import Erdos421Proofs.Construction
public import Erdos421Proofs.JarnikConvexity
public import Erdos421Proofs.HarmanReduction
public import Erdos421Proofs.RejectedWitness
public import Erdos421Proofs.RejectedCounting

/-!
# Erdős Problem #421 (`JSP-000346`): Top-Level Proof Synthesis (`Erdos421Proofs.lean`)

Combines:
1. **Proposition 2.1 (`prattSeq_strictMono`, `prattSeq_blockProd_injOn`):** Unconditional strict
   monotonicity (`prattSeq 0 = 2`), full prime coverage, and consecutive-block product injectivity
   of Pratt's greedy prime-interval sequence `prattSeq`.
2. **Proposition 2.2 (`pratt_prop_2_2_large_prime_gaps_o_aux`):** Large prime gaps `p_{k+1} - p_k >
   p_k^{5/72}` contribute `o(N)` assuming Harman's short-interval prime theorem (`Lemma 3.1`).
3. **Proposition 2.3 (`pratt_prop_2_3_small_rejected_prime_gaps_o_aux`):** Small rejected prime gaps
   `p_{k+1} - p_k ≤ p_k^{5/72}` contribute `O(N^{17/18}) = o(N)` **unconditionally** (eliminating
   Castryck–Cluckers–Dittmann–Nguyen 2020 via `jarnik_consecutive_prod_solutions_bound`).
4. **Main Synthesis (`prattSeq_hasDensityAux_one_of_harman`):** Combining (1)–(3) yields
   `HasDensity (Set.range prattSeq) 1` and resolves `Erdos421` with `d = prattSeq`.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology Classical

namespace Erdos421Proofs

/-- Splitting `rejectedPrimeGapSum N ≤ largePrimeGapSum N + smallRejectedPrimeGapSum N`. -/
lemma rejectedPrimeGapSum_le_large_add_small (N : ℕ) :
    rejectedPrimeGapSum N ≤ largePrimeGapSum N + smallRejectedPrimeGapSum N := by
  unfold rejectedPrimeGapSum largePrimeGapSum smallRejectedPrimeGapSum
  let rej := (Finset.range (N + 1)).filter (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k)
  let large := (Finset.range (N + 1)).filter (fun k =>
    primeAt k ≤ N ∧ (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ))
  let small := (Finset.range (N + 1)).filter (fun k =>
    primeAt k ≤ N ∧ IsRejectedPrimeGap k ∧ IsSmallPrimeGap k)
  have h1 : (letI : DecidablePred (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k) :=
      Classical.decPred _;
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k),
        (primeAt (k + 1) - primeAt k)) =
      ∑ k ∈ rej, (primeAt (k + 1) - primeAt k) := by
    congr 1; ext k; simp [rej]
  have h2 : (letI : DecidablePred (fun k =>
      primeAt k ≤ N ∧ (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)) :=
      Classical.decPred _;
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k =>
        primeAt k ≤ N ∧ (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)),
        (primeAt (k + 1) - primeAt k)) =
      ∑ k ∈ large, (primeAt (k + 1) - primeAt k) := by
    congr 1; ext k; simp [large]
  rw [h1, h2]
  have hsub : rej ⊆ large ∪ small := by
    intro k hk
    have hk' : k ∈ rej := hk
    rw [Finset.mem_filter] at hk'
    rw [Finset.mem_union]
    by_cases hsm : ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤ (primeAt k : ℝ) ^ ((5 : ℝ) / 72)
    · right
      rw [Finset.mem_filter]
      exact ⟨hk'.1, hk'.2.1, hk'.2.2, hsm⟩
    · left
      rw [Finset.mem_filter]
      exact ⟨hk'.1, hk'.2.1, lt_of_not_ge hsm⟩
  have hunion : ∑ k ∈ large ∪ small, (primeAt (k + 1) - primeAt k) ≤
      (∑ k ∈ large, (primeAt (k + 1) - primeAt k)) +
        (∑ k ∈ small, (primeAt (k + 1) - primeAt k)) := by
    have hu := Finset.sum_union_inter (s₁ := large) (s₂ := small)
      (f := fun k => primeAt (k + 1) - primeAt k)
    omega
  exact le_trans (Finset.sum_le_sum_of_subset hsub) hunion

/-- **Natural Density `1` of `Set.range prattSeq` (`421-Pratt.pdf`, p. 5):**
Follows from `compl_Icc_prattSet_ncard_le`, **Proposition 2.2** (`pratt_prop_2_2_large_prime_gaps_o_aux`),
and **unconditional Proposition 2.3** (`pratt_prop_2_3_small_rejected_prime_gaps_o_aux`). -/
theorem prattSeq_hasDensityAux_one_of_harman (hHarman : HarmanShortIntervalPrimesAux) :
    HasDensityAux (Set.range prattSeq) 1 Set.univ := by
  rw [range_prattSeq]
  refine hasDensityAux_one_of_compl_Icc_o prattSet ?_
  have h1n : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hlarge := pratt_prop_2_2_large_prime_gaps_o_aux hHarman
  have hsmall := pratt_prop_2_3_small_rejected_prime_gaps_o_aux
  have hup : Tendsto (fun N : ℕ =>
      (1 : ℝ) / (N : ℝ) + (largePrimeGapSum N : ℝ) / (N : ℝ) +
        (smallRejectedPrimeGapSum N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h12 : Tendsto (fun N : ℕ =>
        (1 : ℝ) / (N : ℝ) + (largePrimeGapSum N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using h1n.add hlarge
    simpa using h12.add hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard := compl_Icc_prattSet_ncard_le N
    have hsplit := rejectedPrimeGapSum_le_large_add_small N
    have htot : ((Set.Icc 1 N \ prattSet).ncard : ℝ) ≤
        (1 : ℝ) + (largePrimeGapSum N : ℝ) + (smallRejectedPrimeGapSum N : ℝ) := by
      have hnat : (Set.Icc 1 N \ prattSet).ncard ≤
          1 + largePrimeGapSum N + smallRejectedPrimeGapSum N := by omega
      exact_mod_cast hnat
    have hdiv_add : (1 : ℝ) / (N : ℝ) + (largePrimeGapSum N : ℝ) / (N : ℝ) +
        (smallRejectedPrimeGapSum N : ℝ) / (N : ℝ) =
        ((1 : ℝ) + (largePrimeGapSum N : ℝ) + (smallRejectedPrimeGapSum N : ℝ)) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [hdiv_add]
    exact div_le_div_of_nonneg_right htot hN_pos.le

end Erdos421Proofs
