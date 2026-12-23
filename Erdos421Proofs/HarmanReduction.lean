/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Erdos421Proofs.Construction

/-!
# Pratt Section 3 — Large Prime Gaps Reduction from Harman's Short-Interval Primes (`Proposition 2.2`)

Formalizes Section 3 (`Proposition 2.2`) of Kyle Pratt's *A "Digested" Proof of Erdős Problem #421*:
Assuming `HarmanShortIntervalPrimesAux` (Pratt Lemma 3.1 / Harman [14, Theorem 9.2]: the proportion
of positive integers `n ≤ N` for which `[n - n^{1/18}, n]` contains no prime is `o(1)` as `N → ∞`),
the sum of all large prime gaps `p_{k+1} - p_k > p_k^{5/72}` with `p_k ≤ N` is `o(N)`.

By exploiting `(5 / 72) - (1 / 18) = 1 / 72 > 0` directly above a single fixed threshold `W₀`,
every large prime gap `(p_k, p_{k+1})` with `W₀ < p_k ≤ N` contains at least `(p_{k+1} - p_k) / 2`
exceptional integers `n ∈ [1, 2N]` whose short interval `[n - n^{1/18}, n]` lies strictly inside
`(p_k, p_{k+1})` (by Bertrand's postulate `p_{k+1} < 2 p_k`), avoiding dyadic summation completely.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Erdos421Proofs

/-- Count of integers `n ∈ [1, M]` whose short interval `[n - n^{1/18}, n]` contains no prime
(matching Pratt Lemma 3.1 / Section 3 exceptional set `ℰ`). -/
noncomputable def harmanExceptionalCount (M : ℕ) : ℕ :=
  haveI : DecidablePred (fun n : ℕ =>
    ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 18) ≤ (p : ℝ) ∧ p ≤ n) :=
    Classical.decPred _
  ((Finset.Icc 1 M).filter fun n : ℕ =>
    ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 18) ≤ (p : ℝ) ∧ p ≤ n).card

/-- Pratt Lemma 3.1 (`o(N)` short-interval prime hypothesis from Harman [14, Theorem 9.2] / Wong [25]):
as `N → ∞`, `harmanExceptionalCount N / N → 0`. -/
def HarmanShortIntervalPrimesAux : Prop :=
  Tendsto (fun N : ℕ => (harmanExceptionalCount N : ℝ) / (N : ℝ)) atTop (𝓝 0)

/-- Sum of large prime gaps `p_{k+1} - p_k > p_k^{5/72}` with `p_k ≤ N`. -/
noncomputable def largePrimeGapSum (N : ℕ) : ℕ :=
  haveI : DecidablePred (fun k : ℕ =>
    primeAt k ≤ N ∧ (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)) :=
    Classical.decPred _
  ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ =>
      primeAt k ≤ N ∧
      (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)),
    (primeAt (k + 1) - primeAt k)

/-- Existence of a fixed threshold `W₀ : ℕ` above which `2 * ((2 * x)^{1/18} + 3) ≤ x^{5/72}` for
all `x ≥ W₀` (since `5/72 - 1/18 = 1/72 > 0`). -/
lemma exists_threshold_short_interval_half_gap :
    ∃ W0 : ℕ, ∀ m : ℕ, W0 ≤ m →
      2 * (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 18) + 3) ≤ (m : ℝ) ^ ((5 : ℝ) / 72) := by
  -- Choose `W0 = 12 ^ 72`: for `m ≥ 12 ^ 72`, `m ^ (1 / 72) ≥ 12`, while `2 * 2^(1/18) + 6 ≤ 4 + 6 = 10 < 12`!
  refine ⟨12 ^ 72, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ 12 ^ 72 := Nat.one_le_pow 72 12 (by omega)
    exact Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ 12 ^ 72 := Nat.one_le_pow 72 12 (by omega)
    exact_mod_cast (show 1 ≤ m by omega)
  have h12 : (12 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 72) := by
    have hmR : ((12 : ℝ) ^ (72 : ℕ)) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (12 : ℝ) = ((12 : ℝ) ^ (72 : ℕ)) ^ ((1 : ℝ) / 72) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    _ ≤ (m : ℝ) ^ ((1 : ℝ) / 72) := Real.rpow_le_rpow (by positivity) hmR (by positivity)
  have h2_18 : (2 : ℝ) ^ ((1 : ℝ) / 18) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 18) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2
  have hmul_rpow : ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 18) =
      (2 : ℝ) ^ ((1 : ℝ) / 18) * (m : ℝ) ^ ((1 : ℝ) / 18) := by
    push_cast
    exact Real.mul_rpow (by norm_num) hm_pos.le
  have h1_le_m18 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 18) :=
    Real.one_le_rpow hm1 (by norm_num)
  have hsplit : (m : ℝ) ^ ((5 : ℝ) / 72) =
      (m : ℝ) ^ ((1 : ℝ) / 72) * (m : ℝ) ^ ((1 : ℝ) / 18) := by
    rw [← Real.rpow_add hm_pos]
    norm_num
  rw [hmul_rpow, hsplit]
  have hm18_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 18) := Real.rpow_pos_of_pos hm_pos _
  nlinarith

/-- Disjointness of open consecutive prime intervals `(primeAt k₁, primeAt (k₁ + 1))` and
`(primeAt k₂, primeAt (k₂ + 1))` for `k₁ ≠ k₂`. -/
lemma disjoint_Ioo_primeAt {k1 k2 : ℕ} (hne : k1 ≠ k2) :
    Disjoint (Finset.Ioo (primeAt k1) (primeAt (k1 + 1)))
      (Finset.Ioo (primeAt k2) (primeAt (k2 + 1))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_Ioo] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : primeAt (k1 + 1) ≤ primeAt k2 := primeAt_strictMono.monotone (by omega)
    omega
  · have hle : primeAt (k2 + 1) ≤ primeAt k1 := primeAt_strictMono.monotone (by omega)
    omega

/-- **Pratt Proposition 2.2 (`421-Pratt.pdf`, Section 3):**
Assuming `HarmanShortIntervalPrimesAux` (Pratt Lemma 3.1), the total length of large prime gaps
`p_{k+1} - p_k > p_k^{5/72}` with `p_k ≤ N` is `o(N)` as `N → ∞`. -/
theorem pratt_prop_2_2_large_prime_gaps_o_aux (hHarman : HarmanShortIntervalPrimesAux) :
    Tendsto (fun N : ℕ => (largePrimeGapSum N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  classical
  obtain ⟨W0, hW0⟩ := exists_threshold_short_interval_half_gap
  -- Fixed constant bounding all prime gaps with `primeAt k < W0` (hence `k < W0`)
  let C0 : ℕ := ∑ k ∈ Finset.range W0, (primeAt (k + 1) - primeAt k)
  -- Key deterministic inequality for every `N`:
  -- `largePrimeGapSum N ≤ C0 + 2 * harmanExceptionalCount (2 * N)`!
  have hbound : ∀ N : ℕ, largePrimeGapSum N ≤ C0 + 2 * harmanExceptionalCount (2 * N) := by
    intro N
    unfold largePrimeGapSum harmanExceptionalCount
    let P : ℕ → Prop := fun k =>
      primeAt k ≤ N ∧
      (primeAt k : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)
    let idxAll := (Finset.range (N + 1)).filter P
    let excPred : ℕ → Prop := fun n =>
      ¬ ∃ p : ℕ, p.Prime ∧ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 18) ≤ (p : ℝ) ∧ p ≤ n
    let E2N := (Finset.Icc 1 (2 * N)).filter excPred
    convert_to (∑ k ∈ idxAll, (primeAt (k + 1) - primeAt k)) ≤ C0 + 2 * E2N.card
    · congr 1
      ext k
      simp [idxAll, P]
    · congr 2
      congr 1
      ext n
      simp [E2N, excPred]
    let idxSmall := idxAll.filter (fun k => primeAt k < W0)
    let idxBig := idxAll.filter (fun k => ¬ (primeAt k < W0))
    have hsplit_sum : (∑ k ∈ idxAll, (primeAt (k + 1) - primeAt k)) =
        (∑ k ∈ idxSmall, (primeAt (k + 1) - primeAt k)) +
        (∑ k ∈ idxBig, (primeAt (k + 1) - primeAt k)) :=
      (Finset.sum_filter_add_sum_filter_not idxAll (fun k => primeAt k < W0) _).symm
    rw [hsplit_sum]
    have hsmall_le : (∑ k ∈ idxSmall, (primeAt (k + 1) - primeAt k)) ≤ C0 := by
      refine Finset.sum_le_sum_of_subset ?_
      intro k hk
      simp only [idxSmall, Finset.mem_filter] at hk
      have := add_two_le_primeAt k
      exact Finset.mem_range.mpr (by omega)
    -- Sub-interval `J k ⊆ Ioo (primeAt k) (primeAt (k + 1))` of integers `> primeAt k + ⌊(2 p_k)^{1/18}⌋₊ + 1`
    let J : ℕ → Finset ℕ := fun k =>
      Finset.Ioo (primeAt k + ⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ + 1) (primeAt (k + 1))
    have hJ_sub_Ioo : ∀ k : ℕ, J k ⊆ Finset.Ioo (primeAt k) (primeAt (k + 1)) := by
      intro k n hn
      simp only [J, Finset.mem_Ioo] at hn ⊢
      exact ⟨by omega, hn.2⟩
    have hJ_sub_E : ∀ k ∈ idxBig, J k ⊆ E2N := by
      intro k hk n hn
      simp only [idxBig, idxAll, P, Finset.mem_filter] at hk
      simp only [J, Finset.mem_Ioo] at hn
      have hbert := primeAt_succ_lt_two_mul k
      have hn_le_2N : n ≤ 2 * N := by have := hk.1.2.1; omega
      have hn_ge_1 : 1 ≤ n := by have := two_le_primeAt k; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_ge_1, hn_le_2N⟩, ?_⟩
      dsimp only [excPred]
      rintro ⟨p, hp, hplo, hphi⟩
      -- Show `primeAt k < p < primeAt (k + 1)`, contradicting `not_prime_of_gt_primeAt_of_lt_succ`!
      have hn_le_2pk : (n : ℝ) ≤ ((2 * primeAt k : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * primeAt k by omega)
      have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 18) ≤ ((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18) :=
        Real.rpow_le_rpow (by positivity) hn_le_2pk (by norm_num)
      have hfloor_lt : ((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18) <
          (⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hn_gt_R : (primeAt k : ℝ) + (⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ : ℝ) + 1 <
          (n : ℝ) := by
        exact_mod_cast hn.1
      have hp_gt_R : (primeAt k : ℝ) < (p : ℝ) := by linarith
      have hp_gt : primeAt k < p := by exact_mod_cast hp_gt_R
      have hp_lt : p < primeAt (k + 1) := lt_of_le_of_lt hphi hn.2
      exact not_prime_of_gt_primeAt_of_lt_succ hp_gt hp_lt hp
    have hgap_le_two_J : ∀ k ∈ idxBig, primeAt (k + 1) - primeAt k ≤ 2 * (J k).card := by
      intro k hk
      simp only [idxBig, idxAll, P, Finset.mem_filter] at hk
      have hpk_ge : W0 ≤ primeAt k := by omega
      have hw := hW0 (primeAt k) hpk_ge
      have hgap_gt : (primeAt k : ℝ) ^ ((5 : ℝ) / 72) <
          ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := hk.1.2.2
      have hfloor_le : (⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ : ℝ) ≤
          ((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18) :=
        Nat.floor_le (by positivity)
      have hineqR : 2 * ((⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ : ℝ) + 3) <
          ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by linarith
      have hineqN : 2 * (⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ + 3) <
          primeAt (k + 1) - primeAt k := by exact_mod_cast hineqR
      have hcardJ : (J k).card =
          primeAt (k + 1) - 1 - (primeAt k + ⌊((2 * primeAt k : ℕ) : ℝ) ^ ((1 : ℝ) / 18)⌋₊ + 1) := by
        simp only [J, Nat.card_Ioo]
        omega
      omega
    have hdisj : (idxBig : Set ℕ).PairwiseDisjoint J := by
      intro k1 _ k2 _ hne
      exact (disjoint_Ioo_primeAt hne).mono (hJ_sub_Ioo k1) (hJ_sub_Ioo k2)
    have hsum_J_le : (∑ k ∈ idxBig, (J k).card) ≤ E2N.card := by
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card ?_
      rw [Finset.biUnion_subset_iff_forall_subset]
      exact hJ_sub_E
    have hbig_le : (∑ k ∈ idxBig, (primeAt (k + 1) - primeAt k)) ≤ 2 * E2N.card := by
      calc (∑ k ∈ idxBig, (primeAt (k + 1) - primeAt k))
          ≤ ∑ k ∈ idxBig, 2 * (J k).card := Finset.sum_le_sum hgap_le_two_J
      _ = 2 * ∑ k ∈ idxBig, (J k).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * E2N.card := Nat.mul_le_mul_left 2 hsum_J_le
    omega
  -- Squeeze `largePrimeGapSum N / N` between `0` and `C0 / N + 4 * (harmanExceptionalCount (2N) / (2N))`!
  have hC0_div : Tendsto (fun N : ℕ => (C0 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2N_atTop : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have hE_2N : Tendsto (fun N : ℕ =>
      (harmanExceptionalCount (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ)) atTop (𝓝 0) :=
    hHarman.comp h2N_atTop
  have hup : Tendsto (fun N : ℕ =>
      (C0 : ℝ) / (N : ℝ) +
        4 * ((harmanExceptionalCount (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hmul4 : Tendsto (fun N : ℕ =>
        (4 : ℝ) * ((harmanExceptionalCount (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hE_2N
    simpa using hC0_div.add hmul4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbR : (largePrimeGapSum N : ℝ) ≤
        (C0 : ℝ) + 2 * (harmanExceptionalCount (2 * N) : ℝ) := by
      exact_mod_cast hbound N
    have hcalc : (C0 : ℝ) / (N : ℝ) +
        4 * ((harmanExceptionalCount (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ)) =
        ((C0 : ℝ) + 2 * (harmanExceptionalCount (2 * N) : ℝ)) / (N : ℝ) := by
      push_cast
      field_simp [hN_pos.ne']
      ring
    rw [hcalc]
    exact div_le_div_of_nonneg_right hbR hN_pos.le

end Erdos421Proofs
