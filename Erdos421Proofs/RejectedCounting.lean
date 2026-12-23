/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos421Proofs.JarnikConvexity
public import Erdos421Proofs.RejectedWitness
public import Erdos421Proofs.HarmanReduction

/-!
# Pratt Sections 5b & 6 — Predecessor Counting, Equal-Multiplier Chains, and Proposition 2.3

Completes the **100% unconditional, axiom-free** formalization of Sections 5 and 6 (`Lemmas 5.4,
5.5, 5.6`, `Proposition 5.7`, `Proposition 4.3`, and `Proposition 2.3`) of Kyle Pratt's *A
"Digested" Proof of Erdős Problem #421* (`421-Pratt.pdf`, pp. 10–17) at `θ = 5 / 72`:
1. **`prop_5_7_no_predecessor_bound`**: Bounds small rejected intervals `(p_k, p_{k+1})` (`p_{k+1} ≤ Z`)
   having no predecessor via `jarnik_consecutive_prod_solutions_bound` (`O(Z^{2/3 + 2θ}) = O(Z^{58/72})`),
   requiring zero algebraic geometry.
2. **`lemma_5_4_descendants_bound`**: For each fixed rejected predecessor `t`, the map
   `k ↦ (witK k, witL k, witIdx k - witU k)` is injective on its small rejected descendants
   `p_{k+1} ≤ Z`, yielding `O(Z^{3θ}) = O(Z^{15/72})` descendants per predecessor.
3. **`lemma_5_5_large_predecessors_bound`**: Bounds large rejected predecessors `t` of small
   rejected intervals `≤ Z` by `O(Z^{1/2})` via `1 / p_t - 1 / p_{t+1}` telescoping + Bertrand's
   postulate (`p_{t+1} < 2 p_t`).
4. **`lemma_5_6_equal_multiplier_chain_bound`**: Well-founded pullback along equal-multiplier
   predecessors (`predGap k < k`) injects `smallRejSet Z` into `rootSet Z × [1, ⌊Z^θ⌋₊ + 1]`.
5. **`pratt_prop_2_3_small_rejected_prime_gaps_o_aux` (`Proposition 2.3`, UNCONDITIONAL!):**
   `∑_{p_k ≤ N, IsRejectedPrimeGap k, IsSmallPrimeGap k} (p_{k+1} - p_k) = O(N^{17/18}) = o(N)`.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology Classical

namespace Erdos421Proofs

/-! ## Canonical Witness & Predecessor Data for Rejected Prime Gaps -/

/-- Upper bound `2 * ⌈15 * Z^{5/72}⌉₊` on block length `L` for small rejected intervals `p_{k+1} ≤ Z`. -/
noncomputable def blockLenBound (Z : ℕ) : ℕ :=
  2 * ⌈(15 : ℝ) * (Z : ℝ) ^ ((5 : ℝ) / 72)⌉₊

lemma blockLenBound_mono {Z1 Z2 : ℕ} (h : Z1 ≤ Z2) : blockLenBound Z1 ≤ blockLenBound Z2 := by
  unfold blockLenBound
  refine Nat.mul_le_mul_left 2 (Nat.ceil_mono ?_)
  have hR : (Z1 : ℝ) ≤ (Z2 : ℝ) := Nat.cast_le.mpr h
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR (by norm_num)) (by norm_num)

/-- A rejected prime gap `k` *has no predecessor* if it admits a consecutive-integer collision
`∏_{l < L} (x + l) = ∏_{j < K} (m + j)` with `1 ≤ K < L`, `2 ≤ x`, `x + L - 1 < p_{k+1}`,
`p_k < m`, and `m + K - 1 < p_{k+1}`. -/
def HasNoPredecessor (k : ℕ) : Prop :=
  IsRejectedPrimeGap k ∧
  ∃ K L m x : ℕ,
    1 ≤ K ∧ K < L ∧ primeAt k < m ∧ m + K - 1 < primeAt (k + 1) ∧
    2 ≤ x ∧ x + L - 1 < primeAt (k + 1) ∧
    (∏ l ∈ Finset.range L, (x + l)) = ∏ j ∈ Finset.range K, (m + j)

/-- A rejected prime gap `k` *has a predecessor* if `IsRejectedPrimeGap k` and `¬ HasNoPredecessor k`. -/
def HasPredecessor (k : ℕ) : Prop :=
  IsRejectedPrimeGap k ∧ ¬ HasNoPredecessor k

/-- If `HasPredecessor k`, `lemma_4_1_rejected_dichotomy` yields the Right branch witness! -/
lemma exists_predecessor_witness {k : ℕ} (hp : HasPredecessor k) :
    ∃ K L m u t i : ℕ,
      1 ≤ K ∧ K < L ∧ primeAt k < m ∧ m + K - 1 < primeAt (k + 1) ∧
      u ≤ i ∧ i + 1 < u + L ∧ IsRejectedPrimeGap t ∧ t < k ∧
      prattSeq i = primeAt t ∧ prattSeq (i + 1) = primeAt (t + 1) ∧
      prattSeq (u + L - 1) < primeAt k ∧
      (∏ l ∈ Finset.range L, prattSeq (u + l)) = ∏ j ∈ Finset.range K, (m + j) := by
  obtain ⟨K, L, m, hK, hKL, hm_gt, hmK, hcase⟩ := lemma_4_1_rejected_dichotomy hp.1
  rcases hcase with ⟨x, hx2, hxL, hprod⟩ | ⟨u, t, i, hui, hiL, hrejt, htk, hi0, hi1, hvpk, hprod⟩
  · exact False.elim (hp.2 ⟨hp.1, K, L, m, x, hK, hKL, hm_gt, hmK, hx2, hxL, hprod⟩)
  · exact ⟨K, L, m, u, t, i, hK, hKL, hm_gt, hmK, hui, hiL, hrejt, htk, hi0, hi1, hvpk, hprod⟩

/-- Packaged predecessor + multiplier witness for `HasPredecessor k`. -/
structure PredecessorData (k : ℕ) where
  K : ℕ
  L : ℕ
  m : ℕ
  u : ℕ
  t : ℕ
  i : ℕ
  α : ℕ
  β : ℕ
  hK : 1 ≤ K
  hKL : K < L
  hm_gt : primeAt k < m
  hmK : m + K - 1 < primeAt (k + 1)
  hui : u ≤ i
  hiL : i + 1 < u + L
  hrej_t : IsRejectedPrimeGap t
  ht_lt_k : t < k
  hi_eq : prattSeq i = primeAt t
  hi1_eq : prattSeq (i + 1) = primeAt (t + 1)
  hv_lt : prattSeq (u + L - 1) < primeAt k
  hprod : (∏ l ∈ Finset.range L, prattSeq (u + l)) = ∏ j ∈ Finset.range K, (m + j)
  hα2 : 2 ≤ α
  hβ2 : 2 ≤ β
  hα_lo : m ≤ α * primeAt t
  hα_hi : α * primeAt t ≤ m + K - 1
  hβ_lo : m ≤ β * primeAt (t + 1)
  hβ_hi : β * primeAt (t + 1) ≤ m + K - 1

lemma nonempty_predecessorData {k : ℕ} (hp : HasPredecessor k) : Nonempty (PredecessorData k) := by
  obtain ⟨K, L, m, u, t, i, hK, hKL, hm_gt, hmK, hui, hiL, hrejt, htk, hi0, hi1, hvpk, hprod⟩ :=
    exists_predecessor_witness hp
  obtain ⟨α, β, hα2, hβ2, hα_lo, hα_hi, hβ_lo, hβ_hi⟩ :=
    lemma_5_1_multipliers hK hm_gt hui hiL htk hi0 hi1 hprod
  exact ⟨⟨K, L, m, u, t, i, α, β, hK, hKL, hm_gt, hmK, hui, hiL, hrejt, htk, hi0, hi1, hvpk,
    hprod, hα2, hβ2, hα_lo, hα_hi, hβ_lo, hβ_hi⟩⟩

/-- Canonical `PredecessorData` chosen whenever `HasPredecessor k`. -/
noncomputable def getPredData {k : ℕ} (hp : HasPredecessor k) : PredecessorData k :=
  Classical.choice (nonempty_predecessorData hp)

/-- Canonical predecessor index `predGap k` (defaults to `0` when `¬ HasPredecessor k`). -/
noncomputable def predGap (k : ℕ) : ℕ :=
  if hp : HasPredecessor k then (getPredData hp).t else 0

/-- Canonical multipliers `multAlpha k` and `multBeta k` (defaulting to `0` when `¬ HasPredecessor k`). -/
noncomputable def multAlpha (k : ℕ) : ℕ :=
  if hp : HasPredecessor k then (getPredData hp).α else 0

noncomputable def multBeta (k : ℕ) : ℕ :=
  if hp : HasPredecessor k then (getPredData hp).β else 0

lemma predGap_lt {k : ℕ} (hp : HasPredecessor k) : predGap k < k := by
  simp only [predGap, hp, ↓reduceDIte]
  exact (getPredData hp).ht_lt_k

lemma predGap_rejected {k : ℕ} (hp : HasPredecessor k) : IsRejectedPrimeGap (predGap k) := by
  simp only [predGap, hp, ↓reduceDIte]
  exact (getPredData hp).hrej_t

/-! ## Finite Counting Set `smallRejSet Z` (`R(Z)`) and Its Partition `R₁, R₂, R₃, R₄` -/

/-- Set of prime indices `k` with `p_{k+1} ≤ Z`, `IsRejectedPrimeGap k`, and `IsSmallPrimeGap k`
(whose cardinality is Pratt's `R(Z)`, `421-Pratt.pdf`, p. 9). -/
noncomputable def smallRejSet (Z : ℕ) : Finset ℕ :=
  (Finset.range (Z + 1)).filter fun k =>
    primeAt (k + 1) ≤ Z ∧ IsRejectedPrimeGap k ∧ IsSmallPrimeGap k

lemma mem_smallRejSet_iff {Z k : ℕ} :
    k ∈ smallRejSet Z ↔ primeAt (k + 1) ≤ Z ∧ IsRejectedPrimeGap k ∧ IsSmallPrimeGap k := by
  unfold smallRejSet
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have := add_two_le_primeAt (k + 1)
    exact ⟨by omega, h⟩

/-- `R₁(Z)`: small rejected intervals `p_{k+1} ≤ Z` with no predecessor. -/
noncomputable def rejNoPredSet (Z : ℕ) : Finset ℕ :=
  (smallRejSet Z).filter HasNoPredecessor

/-- `R₂(Z)`: small rejected intervals `p_{k+1} ≤ Z` whose predecessor is large. -/
noncomputable def rejLargePredSet (Z : ℕ) : Finset ℕ :=
  (smallRejSet Z).filter fun k => HasPredecessor k ∧ ¬ IsSmallPrimeGap (predGap k)

/-- `R₃(Z)`: small rejected intervals `p_{k+1} ≤ Z` whose predecessor is small with `α ≠ β`. -/
noncomputable def rejSmallDistinctSet (Z : ℕ) : Finset ℕ :=
  (smallRejSet Z).filter fun k =>
    HasPredecessor k ∧ IsSmallPrimeGap (predGap k) ∧ multAlpha k ≠ multBeta k

/-! ## Proposition 5.7 — Bounding `(rejNoPredSet Z).card` via Jarník Convexity -/

/-- **Pratt Proposition 5.7 (`421-Pratt.pdf`, p. 14 & p. 17, without Castryck–Cluckers–Dittmann–Nguyen):**
For every `Z : ℕ`,
`(rejNoPredSet Z).card ≤ (blockLenBound Z) ^ 2 * (2 * (blockLenBound Z) ^ 2 + 2 * (⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ (1 / 3)⌋₊ + 1) ^ 2)`. -/
theorem prop_5_7_no_predecessor_bound (Z : ℕ) :
    (rejNoPredSet Z).card ≤
      (blockLenBound Z) ^ 2 *
        (2 * (blockLenBound Z) ^ 2 +
          2 * (⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2) := by
  classical
  set Bnd := blockLenBound Z
  set J := 2 * Bnd ^ 2 + 2 * (⌊((2 * Z + Bnd : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2
  -- For each `k ∈ rejNoPredSet Z`, choose `(K, L, m, x)` from `HasNoPredecessor k`!
  have hmem_no : ∀ k ∈ rejNoPredSet Z,
      primeAt (k + 1) ≤ Z ∧ IsRejectedPrimeGap k ∧ IsSmallPrimeGap k ∧ HasNoPredecessor k := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hks, hno⟩
    rcases mem_smallRejSet_iff.mp hks with ⟨hpZ, hrej, hsm⟩
    exact ⟨hpZ, hrej, hsm, hno⟩
  -- Target union of Jarník solution sets across `(K, L) ∈ Icc 1 Bnd ×ˢ Icc 1 Bnd` with `K < L`
  let pairsKL := ((Finset.Icc 1 Bnd) ×ˢ (Finset.Icc 1 Bnd)).filter fun kl : ℕ × ℕ => kl.1 < kl.2
  let solFor : ℕ × ℕ → Finset (ℕ × ℕ) := fun kl =>
    ((Finset.Icc 1 (Z + kl.2)) ×ˢ (Finset.Icc 1 Z)).filter fun p : ℕ × ℕ =>
      (∏ j ∈ Finset.range kl.2, (p.1 + j)) = ∏ j ∈ Finset.range kl.1, (p.2 + j)
  let totalTarget : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    pairsKL.biUnion fun kl => (solFor kl).image fun p => (kl, p)
  -- Construct injection `φ : k ∈ rejNoPredSet Z ↦ ((K, L), (x, m)) ∈ totalTarget`
  have hex_phi : ∀ k : ℕ, k ∈ rejNoPredSet Z →
      ∃ w : (ℕ × ℕ) × (ℕ × ℕ), w ∈ totalTarget ∧ primeAt k < w.2.2 ∧ w.2.2 < primeAt (k + 1) := by
    intro k hk
    obtain ⟨hpZ, _, hsm, ⟨_, K, L, m, x, hK, hKL, hm_gt, hmK, hx2, hxL, hprod⟩⟩ := hmem_no k hk
    -- Apply `lemma_4_2_length_bound` to get `L < blockLenBound (primeAt (k + 1)) ≤ Bnd`!
    have hK_small : (K : ℝ) ≤ (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) := by
      have hK_le_gap : K ≤ primeAt (k + 1) - primeAt k := by omega
      have h1 : (K : ℝ) ≤ ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by exact_mod_cast hK_le_gap
      have hpk_le : (primeAt k : ℝ) ≤ (primeAt (k + 1) : ℝ) :=
        Nat.cast_le.mpr (le_of_lt (primeAt_strictMono (Nat.lt_succ_self k)))
      exact h1.trans (hsm.trans (Real.rpow_le_rpow (by positivity) hpk_le (by norm_num)))
    have hL_lt : L < blockLenBound (primeAt (k + 1)) :=
      lemma_4_2_length_bound (two_le_primeAt (k + 1)) hmK hK hK_small
        (fun l _ => by omega) hprod
    have hL_le_Bnd : L ≤ Bnd := le_of_lt (lt_of_lt_of_le hL_lt (blockLenBound_mono hpZ))
    have hK_le_Bnd : K ≤ Bnd := le_trans (le_of_lt hKL) hL_le_Bnd
    have hkl_mem : (K, L) ∈ pairsKL :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hK, hK_le_Bnd⟩, Finset.mem_Icc.mpr ⟨by omega, hL_le_Bnd⟩⟩, hKL⟩
    have hxm_mem : (x, m) ∈ solFor (K, L) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      exact hprod
    refine ⟨((K, L), (x, m)), ?_, hm_gt, by dsimp only; omega⟩
    exact Finset.mem_biUnion.mpr ⟨(K, L), hkl_mem, Finset.mem_image.mpr ⟨(x, m), hxm_mem, rfl⟩⟩
  let phi : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k =>
    if hk : k ∈ rejNoPredSet Z then Classical.choose (hex_phi k hk) else ((0, 0), (0, 0))
  have hcard_inj : (rejNoPredSet Z).card ≤ totalTarget.card := by
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro k hk
      have hk' : k ∈ rejNoPredSet Z := hk
      simp only [phi, hk', ↓reduceDIte]
      exact (Classical.choose_spec (hex_phi k hk')).1
    · intro k1 hk1 k2 hk2 heq
      have hk1' : k1 ∈ rejNoPredSet Z := hk1
      have hk2' : k2 ∈ rejNoPredSet Z := hk2
      simp only [phi, hk1', hk2', ↓reduceDIte] at heq
      have hs1 := Classical.choose_spec (hex_phi k1 hk1')
      have hs2 := Classical.choose_spec (hex_phi k2 hk2')
      have hmeq : (Classical.choose (hex_phi k1 hk1')).2.2 =
          (Classical.choose (hex_phi k2 hk2')).2.2 := congrArg (fun w => w.2.2) heq
      by_contra hne
      have hdisj := disjoint_Ioo_primeAt hne
      rw [Finset.disjoint_left] at hdisj
      exact hdisj (Finset.mem_Ioo.mpr ⟨hs1.2.1, hs1.2.2⟩)
        (Finset.mem_Ioo.mpr ⟨hmeq ▸ hs2.2.1, hmeq ▸ hs2.2.2⟩)
  -- Bound `totalTarget.card ≤ pairsKL.card * J ≤ Bnd^2 * J`!
  have htarget_le : totalTarget.card ≤ Bnd ^ 2 * J := by
    calc totalTarget.card
        ≤ ∑ kl ∈ pairsKL, ((solFor kl).image fun p => (kl, p)).card := Finset.card_biUnion_le
    _ ≤ ∑ _kl ∈ pairsKL, J := by
          refine Finset.sum_le_sum fun kl hkl => ?_
          simp only [pairsKL, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hkl
          calc ((solFor kl).image fun p => (kl, p)).card
              ≤ (solFor kl).card := Finset.card_image_le
          _ ≤ 2 * kl.2 ^ 2 +
              2 * (⌊((2 * Z + kl.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2 :=
                jarnik_consecutive_prod_solutions_bound hkl.1.1.1 hkl.2
          _ ≤ J := by
                dsimp only [J]
                have hL_le : kl.2 ≤ Bnd := hkl.1.2.2
                have h1 : 2 * kl.2 ^ 2 ≤ 2 * Bnd ^ 2 :=
                  Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hL_le 2)
                have hfl : ⌊((2 * Z + kl.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ≤
                    ⌊((2 * Z + Bnd : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
                  refine Nat.floor_mono ?_
                  have hleR : ((2 * Z + kl.2 : ℕ) : ℝ) ≤ ((2 * Z + Bnd : ℕ) : ℝ) := by
                    exact_mod_cast (show 2 * Z + kl.2 ≤ 2 * Z + Bnd by omega)
                  exact Real.rpow_le_rpow (by positivity) hleR (by norm_num)
                have h2 : 2 * (⌊((2 * Z + kl.2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2 ≤
                    2 * (⌊((2 * Z + Bnd : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2 :=
                  Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
                omega
    _ = pairsKL.card * J := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Bnd ^ 2 * J := by
          refine Nat.mul_le_mul_right J ?_
          calc pairsKL.card ≤ ((Finset.Icc 1 Bnd) ×ˢ (Finset.Icc 1 Bnd)).card :=
                Finset.card_filter_le _ _
          _ = Bnd ^ 2 := by simp [sq]
  exact hcard_inj.trans htarget_le

/-! ## Lemma 5.4 — Descendants of a Fixed Rejected Predecessor `t` -/

/-- Strict injectivity of `m ↦ ∏ j < K, (m + j)` for `1 ≤ K` on `1 ≤ m`. -/
lemma prod_range_add_inj {K : ℕ} (hK : 1 ≤ K) {m1 m2 : ℕ} (_hm1 : 1 ≤ m1) (_hm2 : 1 ≤ m2)
    (heq : (∏ j ∈ Finset.range K, (m1 + j)) = ∏ j ∈ Finset.range K, (m2 + j)) :
    m1 = m2 := by
  by_contra hne
  have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict : (∏ j ∈ Finset.range K, (m1 + j)) < ∏ j ∈ Finset.range K, (m2 + j) := by
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
      have hle_rest : (∏ j ∈ (Finset.range K).erase 0, (m1 + j)) ≤
          ∏ j ∈ (Finset.range K).erase 0, (m2 + j) :=
        Finset.prod_le_prod fun j _ => by omega
      have hpos_rest : 0 < ∏ j ∈ (Finset.range K).erase 0, (m2 + j) :=
        Finset.prod_pos fun j _ => by omega
      calc (m1 + 0) * ∏ j ∈ (Finset.range K).erase 0, (m1 + j)
          ≤ (m1 + 0) * ∏ j ∈ (Finset.range K).erase 0, (m2 + j) := Nat.mul_le_mul_left _ hle_rest
      _ < (m2 + 0) * ∏ j ∈ (Finset.range K).erase 0, (m2 + j) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
    omega
  · have hstrict : (∏ j ∈ Finset.range K, (m2 + j)) < ∏ j ∈ Finset.range K, (m1 + j) := by
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
      have hle_rest : (∏ j ∈ (Finset.range K).erase 0, (m2 + j)) ≤
          ∏ j ∈ (Finset.range K).erase 0, (m1 + j) :=
        Finset.prod_le_prod fun j _ => by omega
      have hpos_rest : 0 < ∏ j ∈ (Finset.range K).erase 0, (m1 + j) :=
        Finset.prod_pos fun j _ => by omega
      calc (m2 + 0) * ∏ j ∈ (Finset.range K).erase 0, (m2 + j)
          ≤ (m2 + 0) * ∏ j ∈ (Finset.range K).erase 0, (m1 + j) := Nat.mul_le_mul_left _ hle_rest
      _ < (m1 + 0) * ∏ j ∈ (Finset.range K).erase 0, (m1 + j) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
    omega

/-- **Pratt Lemma 5.4 (`421-Pratt.pdf`, p. 12):**
For any fixed rejected prime gap `t` and any `Z : ℕ`, the number of `k ∈ smallRejSet Z` with
`HasPredecessor k` and `predGap k = t` is at most `(blockLenBound Z) ^ 3`. -/
theorem lemma_5_4_descendants_bound (Z t : ℕ) :
    ((smallRejSet Z).filter fun k => HasPredecessor k ∧ predGap k = t).card ≤
    (blockLenBound Z) ^ 3 := by
  set Bnd := blockLenBound Z
  let fiber := (smallRejSet Z).filter fun k => HasPredecessor k ∧ predGap k = t
  let psi : ℕ → ℕ × ℕ × ℕ := fun k =>
    if hp : HasPredecessor k then
      let d := getPredData hp
      (d.K, d.L, d.i - d.u)
    else (0, 0, 0)
  calc fiber.card ≤ ((Finset.range Bnd) ×ˢ ((Finset.range Bnd) ×ˢ (Finset.range Bnd))).card := by
        refine Finset.card_le_card_of_injOn psi ?_ ?_
        · intro k hk
          have hk' : k ∈ fiber := hk
          simp only [fiber, Finset.mem_filter] at hk'
          obtain ⟨hpZ, _, hsm⟩ := mem_smallRejSet_iff.mp hk'.1
          have hp : HasPredecessor k := hk'.2.1
          simp only [psi, hp, ↓reduceDIte]
          set d := getPredData hp
          have hK_small : (d.K : ℝ) ≤ (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) := by
            have hK_le : d.K ≤ primeAt (k + 1) - primeAt k := by
              have := d.hm_gt; have := d.hmK; omega
            have h1 : (d.K : ℝ) ≤ ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by exact_mod_cast hK_le
            have hpk_le : (primeAt k : ℝ) ≤ (primeAt (k + 1) : ℝ) :=
              Nat.cast_le.mpr (le_of_lt (primeAt_strictMono (Nat.lt_succ_self k)))
            exact h1.trans (hsm.trans (Real.rpow_le_rpow (by positivity) hpk_le (by norm_num)))
          have hf_ge : ∀ l < d.L, l + 2 ≤ prattSeq (d.u + l) := by
            intro l _
            have h0 : prattSeq 0 = 2 := prattSeq_zero_eq_two
            have hadd : ∀ n : ℕ, n + 2 ≤ prattSeq n := by
              intro n
              induction n with
              | zero => omega
              | succ n ihn =>
                have : prattSeq n < prattSeq (n + 1) := prattSeq_strictMono (Nat.lt_succ_self n)
                omega
            have := hadd (d.u + l)
            omega
          have hL_lt : d.L < blockLenBound (primeAt (k + 1)) :=
            lemma_4_2_length_bound (two_le_primeAt (k + 1)) d.hmK d.hK hK_small hf_ge d.hprod
          have hL_lt_Bnd : d.L < Bnd := lt_of_lt_of_le hL_lt (blockLenBound_mono hpZ)
          have hK_lt_Bnd : d.K < Bnd := lt_trans d.hKL hL_lt_Bnd
          have hiu_lt_Bnd : d.i - d.u < Bnd := by
            have := d.hui; have := d.hiL; omega
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hK_lt_Bnd,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hL_lt_Bnd, Finset.mem_range.mpr hiu_lt_Bnd⟩⟩
        · intro k1 hk1 k2 hk2 heq
          have hk1' : k1 ∈ fiber := hk1
          have hk2' : k2 ∈ fiber := hk2
          simp only [fiber, Finset.mem_filter] at hk1' hk2'
          have hp1 : HasPredecessor k1 := hk1'.2.1
          have hp2 : HasPredecessor k2 := hk2'.2.1
          simp only [psi, hp1, hp2, ↓reduceDIte] at heq
          set d1 := getPredData hp1
          set d2 := getPredData hp2
          have hK_eq : d1.K = d2.K := congrArg Prod.fst heq
          have hL_eq : d1.L = d2.L := congrArg (fun x => x.2.1) heq
          have hiu_eq : d1.i - d1.u = d2.i - d2.u := congrArg (fun x => x.2.2) heq
          have ht1 : d1.t = t := by
            have := hk1'.2.2; simp only [predGap, hp1, ↓reduceDIte] at this; exact this
          have ht2 : d2.t = t := by
            have := hk2'.2.2; simp only [predGap, hp2, ↓reduceDIte] at this; exact this
          have hi_eq : d1.i = d2.i := by
            apply prattSeq_strictMono.injective
            rw [d1.hi_eq, d2.hi_eq, ht1, ht2]
          have hu_eq : d1.u = d2.u := by
            have := d1.hui; have := d2.hui; omega
          have hrhs_eq : (∏ j ∈ Finset.range d1.K, (d2.m + j)) =
              ∏ j ∈ Finset.range d1.K, (d1.m + j) := by
            calc (∏ j ∈ Finset.range d1.K, (d2.m + j))
                = ∏ j ∈ Finset.range d2.K, (d2.m + j) := by rw [hK_eq]
            _ = ∏ l ∈ Finset.range d2.L, prattSeq (d2.u + l) := d2.hprod.symm
            _ = ∏ l ∈ Finset.range d1.L, prattSeq (d1.u + l) := by rw [hL_eq, hu_eq]
            _ = ∏ j ∈ Finset.range d1.K, (d1.m + j) := d1.hprod
          have hm1_pos : 1 ≤ d1.m := by have := d1.hm_gt; omega
          have hm2_pos : 1 ≤ d2.m := by have := d2.hm_gt; omega
          have hm_eq : d2.m = d1.m := prod_range_add_inj d1.hK hm2_pos hm1_pos hrhs_eq
          by_contra hne
          have hdisj := disjoint_Ioo_primeAt hne
          rw [Finset.disjoint_left] at hdisj
          have h1_lt : d1.m < primeAt (k1 + 1) := by have := d1.hK; have := d1.hmK; omega
          have h2_lt : d2.m < primeAt (k2 + 1) := by have := d2.hK; have := d2.hmK; omega
          exact hdisj (Finset.mem_Ioo.mpr ⟨d1.hm_gt, h1_lt⟩)
            (Finset.mem_Ioo.mpr ⟨hm_eq ▸ d2.hm_gt, hm_eq ▸ h2_lt⟩)
  _ = Bnd ^ 3 := by simp [pow_three]

/-! ## Lemma 5.5 — Bounding Large Predecessors & `(rejLargePredSet Z).card` -/

/-- Telescoping reciprocals `∑ r < m, (1 / p_{t_r} - 1 / p_{t_r + 1}) ≤ 1 / p_{t_0}` for strictly
increasing indices `t : Fin m → ℕ` (`m ≥ 1`). -/
lemma sum_inv_primeAt_sub_le {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℕ) (hstrict : StrictMono t) :
    (∑ r : Fin m, ((1 : ℝ) / (primeAt (t r) : ℝ) - (1 : ℝ) / (primeAt (t r + 1) : ℝ))) ≤
      (1 : ℝ) / (primeAt (t ⟨0, hm⟩) : ℝ) := by
  -- Extend to `ℕ → ℝ` and induct on `m ≥ 1`!
  let a : ℕ → ℝ := fun idx =>
    if h : idx < m then (1 : ℝ) / (primeAt (t ⟨idx, h⟩) : ℝ) else 0
  let b : ℕ → ℝ := fun idx =>
    if h : idx < m then (1 : ℝ) / (primeAt (t ⟨idx, h⟩ + 1) : ℝ) else 0
  have hconv : (∑ r : Fin m, ((1 : ℝ) / (primeAt (t r) : ℝ) - (1 : ℝ) / (primeAt (t r + 1) : ℝ))) =
      ∑ idx ∈ Finset.range m, (a idx - b idx) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [a, b, r.2]
  rw [hconv]
  -- Prove for all `n` (`1 ≤ n ≤ m`), `∑ idx < n, (a idx - b idx) ≤ a 0 - b (n - 1)`!
  have hind : ∀ n : ℕ, 1 ≤ n → n ≤ m →
      (∑ idx ∈ Finset.range n, (a idx - b idx)) ≤ a 0 - b (n - 1) := by
    intro n hn1 hnm
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : 1 ≤ n := by omega
        rw [Finset.sum_range_succ]
        have hprev := ih hn_pos (by omega)
        -- Need `a n ≤ b (n - 1)`, i.e. `1 / primeAt (t n) ≤ 1 / primeAt (t (n - 1) + 1)`
        -- because `t (n - 1) < t n ⇒ t (n - 1) + 1 ≤ t n ⇒ primeAt (t (n - 1) + 1) ≤ primeAt (t n)`!
        have hn_lt : n < m := by omega
        have hn1_lt : n - 1 < m := by omega
        have han : a n = (1 : ℝ) / (primeAt (t ⟨n, hn_lt⟩) : ℝ) := by simp [a, hn_lt]
        have hbn1 : b (n - 1) = (1 : ℝ) / (primeAt (t ⟨n - 1, hn1_lt⟩ + 1) : ℝ) := by
          simp [b, hn1_lt]
        have ht_step : t ⟨n - 1, hn1_lt⟩ + 1 ≤ t ⟨n, hn_lt⟩ := by
          have := hstrict (show (⟨n - 1, hn1_lt⟩ : Fin m) < ⟨n, hn_lt⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          omega
        have hp_step : (primeAt (t ⟨n - 1, hn1_lt⟩ + 1) : ℝ) ≤ (primeAt (t ⟨n, hn_lt⟩) : ℝ) :=
          Nat.cast_le.mpr (primeAt_strictMono.monotone ht_step)
        have hp_pos : (0 : ℝ) < (primeAt (t ⟨n - 1, hn1_lt⟩ + 1) : ℝ) :=
          Nat.cast_pos.mpr (by have := two_le_primeAt (t ⟨n - 1, hn1_lt⟩ + 1); omega)
        have hle_ab : a n ≤ b (n - 1) := by
          rw [han, hbn1]
          exact one_div_le_one_div_of_le hp_pos hp_step
        have hsub_idx : n + 1 - 1 = n := by omega
        rw [hsub_idx]
        linarith
  have hm_res := hind m hm le_rfl
  have h0m : 0 < m := by omega
  have ha0 : a 0 = (1 : ℝ) / (primeAt (t ⟨0, hm⟩) : ℝ) := by simp [a, h0m]
  have hbm1_nonneg : 0 ≤ b (m - 1) := by
    have hm1 : m - 1 < m := by omega
    simp only [b, hm1, ↓reduceDIte]
    positivity
  linarith

/-- **Pratt Lemma 5.5 (`421-Pratt.pdf`, pp. 12–13):**
For every `Z ≥ 1`, the number of distinct large rejected predecessors `t ∈ (rejLargePredSet Z).image predGap`
is at most `6 * Nat.sqrt Z + 2 * ⌊(Z : ℝ) ^ (5 / 72)⌋₊ + 4`, and therefore
`(rejLargePredSet Z).card ≤ (6 * Nat.sqrt Z + 2 * ⌊(Z : ℝ) ^ (5 / 72)⌋₊ + 4) * (blockLenBound Z) ^ 3`. -/
theorem lemma_5_5_large_predecessors_bound (Z : ℕ) (hZ1 : 1 ≤ Z) :
    (rejLargePredSet Z).card ≤
      (6 * Nat.sqrt Z + 2 * ⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ + 4) * (blockLenBound Z) ^ 3 := by
  classical
  let R2 : Finset ℕ := (smallRejSet Z).filter fun k => HasPredecessor k ∧ ¬ IsSmallPrimeGap (predGap k)
  have hR2_eq : rejLargePredSet Z = R2 := by
    unfold rejLargePredSet; ext k; simp [R2]
  rw [hR2_eq]
  let Tset : Finset ℕ := R2.image predGap
  -- First reduce `R2.card ≤ Tset.card * (blockLenBound Z)^3` via Lemma 5.4!
  have hfiber_mul : R2.card ≤ Tset.card * (blockLenBound Z) ^ 3 := by
    calc R2.card = ∑ t ∈ Tset, (R2.filter fun k => predGap k = t).card := by
          rw [← Finset.card_eq_sum_card_image]
    _ ≤ ∑ _t ∈ Tset, (blockLenBound Z) ^ 3 := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hsub : R2.filter (fun k => predGap k = t) ⊆
              (smallRejSet Z).filter (fun k => HasPredecessor k ∧ predGap k = t) := by
            intro k hk
            simp only [R2, Finset.mem_filter] at hk ⊢
            exact ⟨hk.1.1, hk.1.2.1, hk.2⟩
          exact (Finset.card_le_card hsub).trans (lemma_5_4_descendants_bound Z t)
    _ = Tset.card * (blockLenBound Z) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
  refine hfiber_mul.trans (Nat.mul_le_mul_right _ ?_)
  -- Bound `Tset.card ≤ 6 * Nat.sqrt Z + 2 * ⌊Z^{5/72}⌋₊ + 4`!
  let W : ℕ := 2 * Nat.sqrt Z + 2 * ⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ + 2
  let T_small := Tset.filter fun t => primeAt t ≤ W
  let T_big := Tset.filter fun t => ¬ (primeAt t ≤ W)
  have hT_part : T_small.card + T_big.card = Tset.card :=
    Finset.card_filter_add_card_filter_not (s := Tset) (p := fun t => primeAt t ≤ W)
  have hT_small_le : T_small.card ≤ W := by
    calc T_small.card ≤ (Finset.range W).card := by
          refine Finset.card_le_card ?_
          intro t ht
          simp only [T_small, Finset.mem_filter] at ht
          have := add_two_le_primeAt t
          exact Finset.mem_range.mpr (by omega)
    _ = W := Finset.card_range W
  -- For `t ∈ T_big`, we have `(primeAt t)^2 ≤ 2 * Z * (primeAt (t + 1) - primeAt t)`!
  have hT_big_quad : ∀ t ∈ T_big,
      (primeAt t : ℝ) ^ 2 ≤ 2 * (Z : ℝ) * ((primeAt (t + 1) - primeAt t : ℕ) : ℝ) := by
    intro t ht
    simp only [T_big, Tset, R2, Finset.mem_filter, Finset.mem_image] at ht
    rcases ht with ⟨⟨k, ⟨hks, hpk, hnot_sm_t⟩, rfl⟩, hpt_gt_W⟩
    obtain ⟨hpZ, _, hsm_k⟩ := mem_smallRejSet_iff.mp hks
    set d := getPredData hpk
    have hd_t : predGap k = d.t := by simp [predGap, hpk, d]
    rw [hd_t] at hnot_sm_t hpt_gt_W ⊢
    have hne : d.α ≠ d.β :=
      lemma_5_3_small_large_distinct_multipliers d.hm_gt d.hmK d.hα2 d.hα_lo d.hα_hi
        d.hβ_lo d.hβ_hi hsm_k hnot_sm_t
    have h52 := (lemma_5_2_distinct_multipliers d.hK d.hm_gt d.hmK d.hα2 d.hβ2 hne
      d.hα_lo d.hα_hi d.hβ_lo d.hβ_hi).1
    have h52R : (primeAt d.t : ℝ) ^ 2 ≤
        (primeAt d.t : ℝ) * ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) +
        (primeAt (k + 1) : ℝ) * ((primeAt (d.t + 1) - primeAt d.t : ℕ) : ℝ) := by
      exact_mod_cast h52
    have hgap_k_le : ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤ (Z : ℝ) ^ ((5 : ℝ) / 72) := by
      have hpk_Z : (primeAt k : ℝ) ≤ (Z : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_of_lt (primeAt_strictMono (Nat.lt_succ_self k))) hpZ)
      exact hsm_k.trans (Real.rpow_le_rpow (by positivity) hpk_Z (by norm_num))
    have hpt_gt_2Z : 2 * (Z : ℝ) ^ ((5 : ℝ) / 72) < (primeAt d.t : ℝ) := by
      have hfl : (Z : ℝ) ^ ((5 : ℝ) / 72) < (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hW_lt : (W : ℝ) < (primeAt d.t : ℝ) := by
        exact_mod_cast (show W < primeAt d.t by omega)
      have hW_def : (W : ℝ) = 2 * (Nat.sqrt Z : ℝ) + 2 * (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) + 2 := by
        dsimp [W]; push_cast; ring
      linarith
    have hpZ_R : (primeAt (k + 1) : ℝ) ≤ (Z : ℝ) := Nat.cast_le.mpr hpZ
    have hpt_pos : (0 : ℝ) < (primeAt d.t : ℝ) :=
      Nat.cast_pos.mpr (by have := two_le_primeAt d.t; omega)
    have h1 : (primeAt d.t : ℝ) * ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (primeAt d.t : ℝ) ^ 2 := by
      calc (primeAt d.t : ℝ) * ((primeAt (k + 1) - primeAt k : ℕ) : ℝ)
          ≤ (primeAt d.t : ℝ) * (Z : ℝ) ^ ((5 : ℝ) / 72) :=
            mul_le_mul_of_nonneg_left hgap_k_le hpt_pos.le
      _ ≤ (1 / 2 : ℝ) * (primeAt d.t : ℝ) ^ 2 := by nlinarith
    have h2 : (primeAt (k + 1) : ℝ) * ((primeAt (d.t + 1) - primeAt d.t : ℕ) : ℝ) ≤
        (Z : ℝ) * ((primeAt (d.t + 1) - primeAt d.t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hpZ_R (by positivity)
    linarith
  -- Now telescope over `T_big`!
  have hT_big_le : T_big.card ≤ 4 * Nat.sqrt Z + 2 := by
    by_cases h0 : T_big.card = 0
    · omega
    have hm_pos : 1 ≤ T_big.card := by omega
    let tEnum : Fin T_big.card → ℕ := fun r => T_big.orderEmbOfFin rfl r
    have ht_strict : StrictMono tEnum := (T_big.orderEmbOfFin rfl).strictMono
    -- Each `r : Fin T_big.card` satisfies `1 ≤ 4 * Z * (1 / primeAt (tEnum r) - 1 / primeAt (tEnum r + 1))`!
    have hterm_ge : ∀ r : Fin T_big.card,
        (1 : ℝ) ≤ 4 * (Z : ℝ) *
          ((1 : ℝ) / (primeAt (tEnum r) : ℝ) - (1 : ℝ) / (primeAt (tEnum r + 1) : ℝ)) := by
      intro r
      have hmem : tEnum r ∈ T_big := T_big.orderEmbOfFin_mem rfl r
      have hquad := hT_big_quad (tEnum r) hmem
      have hbert : (primeAt (tEnum r + 1) : ℝ) ≤ 2 * (primeAt (tEnum r) : ℝ) := by
        have := primeAt_succ_lt_two_mul (tEnum r)
        exact_mod_cast (show primeAt (tEnum r + 1) ≤ 2 * primeAt (tEnum r) by omega)
      have hpt_pos : (0 : ℝ) < (primeAt (tEnum r) : ℝ) :=
        Nat.cast_pos.mpr (by have := two_le_primeAt (tEnum r); omega)
      have hpt1_pos : (0 : ℝ) < (primeAt (tEnum r + 1) : ℝ) :=
        Nat.cast_pos.mpr (by have := two_le_primeAt (tEnum r + 1); omega)
      have hpt_lt : primeAt (tEnum r) < primeAt (tEnum r + 1) :=
        primeAt_strictMono (Nat.lt_succ_self _)
      have hdiff_eq : ((primeAt (tEnum r + 1) - primeAt (tEnum r) : ℕ) : ℝ) =
          (primeAt (tEnum r + 1) : ℝ) - (primeAt (tEnum r) : ℝ) :=
        Nat.cast_sub (le_of_lt hpt_lt)
      rw [hdiff_eq] at hquad
      -- `1 / p_t - 1 / p_{t+1} = (p_{t+1} - p_t) / (p_t * p_{t+1}) ≥ (p_{t+1} - p_t) / (2 * p_t^2)`!
      have hsub_inv : (1 : ℝ) / (primeAt (tEnum r) : ℝ) - (1 : ℝ) / (primeAt (tEnum r + 1) : ℝ) =
          ((primeAt (tEnum r + 1) : ℝ) - (primeAt (tEnum r) : ℝ)) /
            ((primeAt (tEnum r) : ℝ) * (primeAt (tEnum r + 1) : ℝ)) := by
        field_simp [hpt_pos.ne', hpt1_pos.ne']
      rw [hsub_inv]
      have hden_le : (primeAt (tEnum r) : ℝ) * (primeAt (tEnum r + 1) : ℝ) ≤
          2 * (primeAt (tEnum r) : ℝ) ^ 2 := by nlinarith
      have hnum_nonneg : 0 ≤ (primeAt (tEnum r + 1) : ℝ) - (primeAt (tEnum r) : ℝ) := by
        have : (primeAt (tEnum r) : ℝ) < (primeAt (tEnum r + 1) : ℝ) := by exact_mod_cast hpt_lt
        linarith
      have hfrac_ge : ((primeAt (tEnum r + 1) : ℝ) - (primeAt (tEnum r) : ℝ)) /
          (2 * (primeAt (tEnum r) : ℝ) ^ 2) ≤
          ((primeAt (tEnum r + 1) : ℝ) - (primeAt (tEnum r) : ℝ)) /
            ((primeAt (tEnum r) : ℝ) * (primeAt (tEnum r + 1) : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
      have hZ_mul := mul_le_mul_of_nonneg_left hfrac_ge (show (0 : ℝ) ≤ 4 * (Z : ℝ) by positivity)
      have h1_le : (1 : ℝ) ≤ 4 * (Z : ℝ) *
          (((primeAt (tEnum r + 1) : ℝ) - (primeAt (tEnum r) : ℝ)) /
            (2 * (primeAt (tEnum r) : ℝ) ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith
      exact h1_le.trans hZ_mul
    have hsum_card : (T_big.card : ℝ) ≤ 4 * (Z : ℝ) / (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) := by
      calc (T_big.card : ℝ)
          = ∑ _r : Fin T_big.card, (1 : ℝ) := by simp
      _ ≤ ∑ r : Fin T_big.card, 4 * (Z : ℝ) *
            ((1 : ℝ) / (primeAt (tEnum r) : ℝ) - (1 : ℝ) / (primeAt (tEnum r + 1) : ℝ)) :=
          Finset.sum_le_sum fun r _ => hterm_ge r
      _ = 4 * (Z : ℝ) * ∑ r : Fin T_big.card,
            ((1 : ℝ) / (primeAt (tEnum r) : ℝ) - (1 : ℝ) / (primeAt (tEnum r + 1) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (Z : ℝ) * ((1 : ℝ) / (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_primeAt_sub_le hm_pos tEnum ht_strict) (by positivity)
      _ = 4 * (Z : ℝ) / (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) := mul_one_div _ _
    -- Since `tEnum 0 ∈ T_big`, `primeAt (tEnum 0) > W ≥ 2 * (Nat.sqrt Z + 1) > Nat.sqrt Z + 1 > √Z`!
    have ht0_mem : tEnum ⟨0, hm_pos⟩ ∈ T_big := T_big.orderEmbOfFin_mem rfl ⟨0, hm_pos⟩
    simp only [T_big, Finset.mem_filter] at ht0_mem
    have hpt0_gt : Nat.sqrt Z + 1 ≤ primeAt (tEnum ⟨0, hm_pos⟩) := by
      dsimp [W] at ht0_mem; omega
    have hZ_le_sq : Z ≤ (Nat.sqrt Z + 1) * (Nat.sqrt Z + 1) := by
      simpa [sq] using le_of_lt (Nat.lt_succ_sqrt' Z)
    have hpt0_pos : (0 : ℝ) < (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hdiv_le : 4 * (Z : ℝ) / (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) ≤
        4 * ((Nat.sqrt Z : ℝ) + 1) := by
      rw [div_le_iff₀ hpt0_pos]
      have h1 : (Z : ℝ) ≤ ((Nat.sqrt Z : ℝ) + 1) * ((Nat.sqrt Z : ℝ) + 1) := by
        exact_mod_cast hZ_le_sq
      have h2 : (Nat.sqrt Z : ℝ) + 1 ≤ (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) := by
        exact_mod_cast hpt0_gt
      nlinarith
    have hcardR : (T_big.card : ℝ) ≤ 4 * (Nat.sqrt Z : ℝ) + 4 := by linarith
    have hcardN : T_big.card ≤ 4 * Nat.sqrt Z + 4 := by exact_mod_cast hcardR
    -- Tighten `+ 4`? Note `2 * Nat.sqrt Z` was in `W` (`2 * Nat.sqrt Z + ... + 2`), wait:
    -- `p_{t_0} ≥ 2 * (Nat.sqrt Z + 1)`, so `4 * Z / p_{t_0} ≤ 2 * (Nat.sqrt Z + 1) ≤ 4 * Nat.sqrt Z + 2` (since `Z ≥ 1 ⇒ Nat.sqrt Z ≥ 1`)!
    have hpt0_gt2 : 2 * (Nat.sqrt Z + 1) ≤ primeAt (tEnum ⟨0, hm_pos⟩) := by
      dsimp [W] at ht0_mem; omega
    have hdiv_le2 : 4 * (Z : ℝ) / (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) ≤
        2 * ((Nat.sqrt Z : ℝ) + 1) := by
      rw [div_le_iff₀ hpt0_pos]
      have h1 : (Z : ℝ) ≤ ((Nat.sqrt Z : ℝ) + 1) * ((Nat.sqrt Z : ℝ) + 1) := by
        exact_mod_cast hZ_le_sq
      have h2 : 2 * ((Nat.sqrt Z : ℝ) + 1) ≤ (primeAt (tEnum ⟨0, hm_pos⟩) : ℝ) := by
        exact_mod_cast hpt0_gt2
      nlinarith
    have hcardR2 : (T_big.card : ℝ) ≤ 2 * (Nat.sqrt Z : ℝ) + 2 := by linarith
    have hcardN2 : T_big.card ≤ 2 * Nat.sqrt Z + 2 := by exact_mod_cast hcardR2
    omega
  dsimp [W] at hT_small_le
  omega

/-! ## Bounding `(rejSmallDistinctSet Z).card` (`R₃(Z)`) via Lemma 5.2 + Lemma 5.4 -/

/-- Direct non-recursive bound on `(rejSmallDistinctSet Z).card` using Lemma 5.2
(`p_t ≤ 2 * Z^{11/20}`) + Lemma 5.4 (`≤ (blockLenBound Z)^3` descendants per `t`):
`(rejSmallDistinctSet Z).card ≤ (⌊2 * (Z : ℝ) ^ (11 / 20)⌋₊ + 1) * (blockLenBound Z) ^ 3`. -/
theorem rejSmallDistinctSet_card_bound (Z : ℕ) :
    (rejSmallDistinctSet Z).card ≤
      (⌊2 * (Z : ℝ) ^ ((11 : ℝ) / 20)⌋₊ + 1) * (blockLenBound Z) ^ 3 := by
  classical
  let R3 : Finset ℕ := (smallRejSet Z).filter fun k =>
    HasPredecessor k ∧ IsSmallPrimeGap (predGap k) ∧ multAlpha k ≠ multBeta k
  have hR3_eq : rejSmallDistinctSet Z = R3 := by
    unfold rejSmallDistinctSet; ext k; simp [R3]
  rw [hR3_eq]
  let T3 : Finset ℕ := R3.image predGap
  have hfiber_mul : R3.card ≤ T3.card * (blockLenBound Z) ^ 3 := by
    calc R3.card = ∑ t ∈ T3, (R3.filter fun k => predGap k = t).card := by
          rw [← Finset.card_eq_sum_card_image]
    _ ≤ ∑ _t ∈ T3, (blockLenBound Z) ^ 3 := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hsub : R3.filter (fun k => predGap k = t) ⊆
              (smallRejSet Z).filter (fun k => HasPredecessor k ∧ predGap k = t) := by
            intro k hk
            simp only [R3, Finset.mem_filter] at hk ⊢
            exact ⟨hk.1.1, hk.1.2.1, hk.2⟩
          exact (Finset.card_le_card hsub).trans (lemma_5_4_descendants_bound Z t)
    _ = T3.card * (blockLenBound Z) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
  refine hfiber_mul.trans (Nat.mul_le_mul_right _ ?_)
  -- Every `t ∈ T3` satisfies `t < primeAt t ≤ ⌊2 * Z^{11/20}⌋₊` by Lemma 5.2!
  calc T3.card ≤ (Finset.range (⌊2 * (Z : ℝ) ^ ((11 : ℝ) / 20)⌋₊ + 1)).card := by
        refine Finset.card_le_card ?_
        intro t ht
        simp only [T3, R3, Finset.mem_image, Finset.mem_filter] at ht
        rcases ht with ⟨k, ⟨hks, hpk, hsmt, hne_ab⟩, rfl⟩
        obtain ⟨hpZ, _, hsmk⟩ := mem_smallRejSet_iff.mp hks
        set d := getPredData hpk
        have hd_t : predGap k = d.t := by simp [predGap, hpk, d]
        have hd_a : multAlpha k = d.α := by simp [multAlpha, hpk, d]
        have hd_b : multBeta k = d.β := by simp [multBeta, hpk, d]
        rw [hd_t] at hsmt ⊢
        rw [hd_a, hd_b] at hne_ab
        have hpt_le : (primeAt d.t : ℝ) ≤ 2 * (primeAt (k + 1) : ℝ) ^ ((11 : ℝ) / 20) :=
          (lemma_5_2_distinct_multipliers d.hK d.hm_gt d.hmK d.hα2 d.hβ2 hne_ab
            d.hα_lo d.hα_hi d.hβ_lo d.hβ_hi).2 hsmk hsmt
        have hpt_Z : (primeAt d.t : ℝ) ≤ 2 * (Z : ℝ) ^ ((11 : ℝ) / 20) := by
          have hpZ_R : (primeAt (k + 1) : ℝ) ≤ (Z : ℝ) := Nat.cast_le.mpr hpZ
          exact hpt_le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hpZ_R (by norm_num)) (by norm_num))
        have hpt_fl : primeAt d.t ≤ ⌊2 * (Z : ℝ) ^ ((11 : ℝ) / 20)⌋₊ :=
          Nat.le_floor hpt_Z
        have := add_two_le_primeAt d.t
        exact Finset.mem_range.mpr (by omega)
  _ = ⌊2 * (Z : ℝ) ^ ((11 : ℝ) / 20)⌋₊ + 1 := Finset.card_range _

/-! ## Lemma 5.6 — Equal-Multiplier Chain Root Pullback (`chainRoot`, `chainMult`) -/

/-- Whether `k` steps back along an equal-multiplier small rejected predecessor. -/
def IsEqualMultStep (k : ℕ) : Prop :=
  IsRejectedPrimeGap k ∧ IsSmallPrimeGap k ∧ HasPredecessor k ∧
  IsSmallPrimeGap (predGap k) ∧ multAlpha k = multBeta k

lemma predGap_lt_of_isEqualMultStep {k : ℕ} (h : IsEqualMultStep k) : predGap k < k :=
  predGap_lt h.2.2.1

/-- Well-founded pullback `(chainRoot k, chainMult k)` along equal-multiplier steps (`predGap k < k`). -/
noncomputable def chainPullback (k : ℕ) : ℕ × ℕ :=
  if h : IsEqualMultStep k then
    have _wf : predGap k < k := predGap_lt_of_isEqualMultStep h
    let prev := chainPullback (predGap k)
    (prev.1, multAlpha k * prev.2)
  else (k, 1)
termination_by k

/-- Key inductive invariant of `chainPullback k = (r, T)` for any rejected small prime gap `k`:
1. `IsRejectedPrimeGap r ∧ IsSmallPrimeGap r ∧ ¬ IsEqualMultStep r ∧ primeAt (r + 1) ≤ primeAt (k + 1)`.
2. Either `T = 1 ∧ r = k`, or `2 ≤ T ∧ primeAt k < T * primeAt r ∧ T * primeAt (r + 1) < primeAt (k + 1)`. -/
lemma chainPullback_spec (k : ℕ) :
    IsRejectedPrimeGap k → IsSmallPrimeGap k →
    let res := chainPullback k
    (IsRejectedPrimeGap res.1 ∧ IsSmallPrimeGap res.1 ∧ ¬ IsEqualMultStep res.1 ∧
      primeAt (res.1 + 1) ≤ primeAt (k + 1)) ∧
    ((res.2 = 1 ∧ res.1 = k) ∨
      (2 ≤ res.2 ∧ primeAt k < res.2 * primeAt res.1 ∧
        res.2 * primeAt (res.1 + 1) < primeAt (k + 1))) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hrejk hsmk
    rw [chainPullback]
    by_cases hstep : IsEqualMultStep k
    · simp only [hstep, ↓reduceDIte]
      have htk : predGap k < k := predGap_lt_of_isEqualMultStep hstep
      have hrejt : IsRejectedPrimeGap (predGap k) := predGap_rejected hstep.2.2.1
      have hsmt : IsSmallPrimeGap (predGap k) := hstep.2.2.2.1
      obtain ⟨⟨hrejr, hsmr, hnotr, hpr_le_pt⟩, hTcase⟩ := ih (predGap k) htk hrejt hsmt
      set prev := chainPullback (predGap k)
      -- Extract `α = multAlpha k = multBeta k ≥ 2` and `primeAt k < α * p_t < α * p_{t+1} < primeAt (k + 1)`
      have hpk : HasPredecessor k := hstep.2.2.1
      set d := getPredData hpk
      have hdt : predGap k = d.t := by simp [predGap, hpk, d]
      have hda : multAlpha k = d.α := by simp [multAlpha, hpk, d]
      have hdb : multBeta k = d.β := by simp [multBeta, hpk, d]
      have hab_eq : d.α = d.β := by
        have := hstep.2.2.2.2; rwa [hda, hdb] at this
      have hα2 : 2 ≤ multAlpha k := hda ▸ d.hα2
      have hα_lo_pk : primeAt k < multAlpha k * primeAt (predGap k) := by
        rw [hda, hdt]; have := d.hm_gt; have := d.hα_lo; omega
      have hα_hi_pk1 : multAlpha k * primeAt (predGap k + 1) < primeAt (k + 1) := by
        rw [hda, hab_eq, hdt]; have := d.hβ_hi; have := d.hmK; omega
      have hpt1_lt_pk1 : primeAt (predGap k + 1) < primeAt (k + 1) :=
        primeAt_strictMono (by omega)
      refine ⟨⟨hrejr, hsmr, hnotr, le_trans hpr_le_pt (le_of_lt hpt1_lt_pk1)⟩, Or.inr ?_⟩
      rcases hTcase with ⟨hT1, hrek⟩ | ⟨hT2, hlo_prev, hhi_prev⟩
      · rw [hT1, mul_one, hrek]
        exact ⟨hα2, hα_lo_pk, hα_hi_pk1⟩
      · refine ⟨by nlinarith, ?_, ?_⟩
        · calc primeAt k < multAlpha k * primeAt (predGap k) := hα_lo_pk
          _ < multAlpha k * (prev.2 * primeAt prev.1) :=
              Nat.mul_lt_mul_of_pos_left hlo_prev (by omega)
          _ = (multAlpha k * prev.2) * primeAt prev.1 := (mul_assoc _ _ _).symm
        · calc (multAlpha k * prev.2) * primeAt (prev.1 + 1)
              = multAlpha k * (prev.2 * primeAt (prev.1 + 1)) := mul_assoc _ _ _
          _ < multAlpha k * primeAt (predGap k + 1) :=
              Nat.mul_lt_mul_of_pos_left hhi_prev (by omega)
          _ < primeAt (k + 1) := hα_hi_pk1
    · simp [hstep, hrejk, hsmk]

/-- **Pratt Lemma 5.6 + Proposition 4.3 Combined Bound (`421-Pratt.pdf`, pp. 13–15):**
For every `Z ≥ 1`,
`(smallRejSet Z).card ≤ (⌊(Z : ℝ) ^ (5 / 72)⌋₊ + 1) * ((rejNoPredSet Z).card + (rejLargePredSet Z).card + (rejSmallDistinctSet Z).card)`. -/
theorem lemma_5_6_and_prop_4_3_combined (Z : ℕ) :
    (smallRejSet Z).card ≤
      (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ + 1) *
        ((rejNoPredSet Z).card + (rejLargePredSet Z).card + (rejSmallDistinctSet Z).card) := by
  classical
  let roots := rejNoPredSet Z ∪ rejLargePredSet Z ∪ rejSmallDistinctSet Z
  let multRange := Finset.Icc 1 (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ + 1)
  have hcard_inj : (smallRejSet Z).card ≤ (roots ×ˢ multRange).card := by
    refine Finset.card_le_card_of_injOn chainPullback ?_ ?_
    · intro k hk
      have hk' : k ∈ smallRejSet Z := hk
      obtain ⟨hpZ, hrejk, hsmk⟩ := mem_smallRejSet_iff.mp hk'
      obtain ⟨⟨hrejr, hsmr, hnot_eq, hpr_le⟩, hTcase⟩ := chainPullback_spec k hrejk hsmk
      set res := chainPullback k
      have hr_in_small : res.1 ∈ smallRejSet Z :=
        mem_smallRejSet_iff.mpr ⟨le_trans hpr_le hpZ, hrejr, hsmr⟩
      -- Classify `res.1 ∈ roots` from `¬ IsEqualMultStep res.1`!
      have hr_in_roots : res.1 ∈ roots := by
        by_cases hno : HasNoPredecessor res.1
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr_in_small, hno⟩))
        · have hpred : HasPredecessor res.1 := ⟨hrejr, hno⟩
          by_cases hsm_p : IsSmallPrimeGap (predGap res.1)
          · have hne_ab : multAlpha res.1 ≠ multBeta res.1 := by
              intro heq_ab
              exact hnot_eq ⟨hrejr, hsmr, hpred, hsm_p, heq_ab⟩
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hr_in_small, hpred, hsm_p, hne_ab⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_in_small, hpred, hsm_p⟩))
      have hT_in_range : res.2 ∈ multRange := by
        rcases hTcase with ⟨hT1, _⟩ | ⟨hT2, hlo, hhi⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · -- `res.2 ≤ res.2 * (p_{r+1} - p_r) < p_{k+1} - p_k ≤ Z^{5/72}`!
          have hpr_lt : primeAt res.1 < primeAt (res.1 + 1) :=
            primeAt_strictMono (Nat.lt_succ_self _)
          have hT_le_gap : res.2 ≤ primeAt (k + 1) - primeAt k := by
            have h1 : res.2 * 1 ≤ res.2 * (primeAt (res.1 + 1) - primeAt res.1) :=
              Nat.mul_le_mul_left _ (by omega)
            have hdist : res.2 * (primeAt (res.1 + 1) - primeAt res.1) =
                res.2 * primeAt (res.1 + 1) - res.2 * primeAt res.1 :=
              Nat.mul_sub_left_distrib _ _ _
            omega
          have hgapR : (res.2 : ℝ) ≤ (Z : ℝ) ^ ((5 : ℝ) / 72) := by
            have h1 : (res.2 : ℝ) ≤ ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by
              exact_mod_cast hT_le_gap
            have hpk_Z : (primeAt k : ℝ) ≤ (Z : ℝ) :=
              Nat.cast_le.mpr (le_trans (le_of_lt (primeAt_strictMono (Nat.lt_succ_self k))) hpZ)
            exact h1.trans (hsmk.trans (Real.rpow_le_rpow (by positivity) hpk_Z (by norm_num)))
          have hfl : res.2 ≤ ⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ := Nat.le_floor hgapR
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact Finset.mem_product.mpr ⟨hr_in_roots, hT_in_range⟩
    · intro k1 hk1 k2 hk2 heq
      obtain ⟨_, hrej1, hsm1⟩ := mem_smallRejSet_iff.mp hk1
      obtain ⟨_, hrej2, hsm2⟩ := mem_smallRejSet_iff.mp hk2
      obtain ⟨_, hT1⟩ := chainPullback_spec k1 hrej1 hsm1
      obtain ⟨_, hT2⟩ := chainPullback_spec k2 hrej2 hsm2
      rw [heq] at hT1
      rcases hT1 with ⟨h1, hr1⟩ | ⟨hge2, hlo1, hhi1⟩
      · rcases hT2 with ⟨_, hr2⟩ | ⟨hge2', _, _⟩
        · exact hr1.symm.trans hr2
        · omega
      · rcases hT2 with ⟨h1', _⟩ | ⟨_, hlo2, hhi2⟩
        · omega
        · -- Both `(primeAt k1, primeAt (k1 + 1))` and `(primeAt k2, primeAt (k2 + 1))` contain
          -- `(chainPullback k2).2 * primeAt (chainPullback k2).1`!
          by_contra hne
          have hdisj := disjoint_Ioo_primeAt hne
          rw [Finset.disjoint_left] at hdisj
          have hlt_p := primeAt_strictMono (Nat.lt_succ_self (chainPullback k2).1)
          have hmul_lt : (chainPullback k2).2 * primeAt (chainPullback k2).1 <
              (chainPullback k2).2 * primeAt ((chainPullback k2).1 + 1) :=
            Nat.mul_lt_mul_of_pos_left hlt_p (by omega)
          exact hdisj (Finset.mem_Ioo.mpr ⟨hlo1, lt_trans hmul_lt hhi1⟩)
            (Finset.mem_Ioo.mpr ⟨hlo2, lt_trans hmul_lt hhi2⟩)
  calc (smallRejSet Z).card
      ≤ (roots ×ˢ multRange).card := hcard_inj
  _ = roots.card * multRange.card := Finset.card_product _ _
  _ = multRange.card * roots.card := mul_comm _ _
  _ ≤ (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ + 1) *
        ((rejNoPredSet Z).card + (rejLargePredSet Z).card + (rejSmallDistinctSet Z).card) := by
        have hmcard : multRange.card = ⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ + 1 := by
          simp [multRange]
        have hrcard : roots.card ≤
            (rejNoPredSet Z).card + (rejLargePredSet Z).card + (rejSmallDistinctSet Z).card := by
          calc roots.card
              ≤ (rejNoPredSet Z ∪ rejLargePredSet Z).card + (rejSmallDistinctSet Z).card :=
                Finset.card_union_le _ _
          _ ≤ (rejNoPredSet Z).card + (rejLargePredSet Z).card + (rejSmallDistinctSet Z).card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
        rw [hmcard]
        exact Nat.mul_le_mul_left _ hrcard

/-! ## Unconditional Power-Saving Bound `R(Z) = O(Z^{7/8})` and Pratt Proposition 2.3 -/

/-- Explicit polynomial-power bound on `(smallRejSet Z).card`: for every `Z ≥ 1`,
`((smallRejSet Z).card : ℝ) ≤ 20000000 * (Z : ℝ) ^ (7 / 8)`. -/
theorem smallRejSet_card_rpow_bound {Z : ℕ} (hZ1 : 1 ≤ Z) :
    ((smallRejSet Z).card : ℝ) ≤ (20000000 : ℝ) * (Z : ℝ) ^ ((7 : ℝ) / 8) := by
  have hZR_ge1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ1
  have hZR_pos : (0 : ℝ) < (Z : ℝ) := by linarith
  -- Bound `blockLenBound Z` in `ℝ`: `blockLenBound Z ≤ 32 * Z^{5/72}`!
  have hZ_5_72_ge1 : (1 : ℝ) ≤ (Z : ℝ) ^ ((5 : ℝ) / 72) := Real.one_le_rpow hZR_ge1 (by norm_num)
  have hBnd_le : (blockLenBound Z : ℝ) ≤ 32 * (Z : ℝ) ^ ((5 : ℝ) / 72) := by
    unfold blockLenBound
    push_cast
    have hceil : (⌈(15 : ℝ) * (Z : ℝ) ^ ((5 : ℝ) / 72)⌉₊ : ℝ) ≤
        (15 : ℝ) * (Z : ℝ) ^ ((5 : ℝ) / 72) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    linarith
  have hBnd_ge0 : (0 : ℝ) ≤ (blockLenBound Z : ℝ) := Nat.cast_nonneg _
  -- 1. `(rejNoPredSet Z).card ≤ ... ≤ 9000000 * Z^{58/72}` (`58/72 ≤ 58/72`)
  have hR1 : ((rejNoPredSet Z).card : ℝ) ≤ (6000000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
    have hp57 : ((rejNoPredSet Z).card : ℝ) ≤
        (blockLenBound Z : ℝ) ^ 2 *
          (2 * (blockLenBound Z : ℝ) ^ 2 +
            2 * ((⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1) ^ 2) := by
      exact_mod_cast prop_5_7_no_predecessor_bound Z
    -- Note `2 * Z + blockLenBound Z ≤ 34 * Z` (since `Z^{5/72} ≤ Z^1 = Z`)!
    have hZ_pow1 : (Z : ℝ) ^ ((5 : ℝ) / 72) ≤ (Z : ℝ) := by
      calc (Z : ℝ) ^ ((5 : ℝ) / 72) ≤ (Z : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hZR_ge1 (by norm_num)
      _ = (Z : ℝ) := Real.rpow_one _
    have h2ZB : ((2 * Z + blockLenBound Z : ℕ) : ℝ) ≤ 34 * (Z : ℝ) := by
      push_cast; linarith
    have h34_third : (34 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
      have h64 : (34 : ℝ) ≤ (4 : ℝ) ^ (3 : ℕ) := by norm_num
      calc (34 : ℝ) ^ ((1 : ℝ) / 3) ≤ ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
      _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hfl_third : (⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1 ≤
        5 * (Z : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤
          ((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
      have h2 : ((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
          (34 * (Z : ℝ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h2ZB (by norm_num)
      have h3 : (34 * (Z : ℝ)) ^ ((1 : ℝ) / 3) =
          (34 : ℝ) ^ ((1 : ℝ) / 3) * (Z : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) hZR_pos.le
      have hZ_third_ge1 : (1 : ℝ) ≤ (Z : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow hZR_ge1 (by norm_num)
      nlinarith
    have hBnd2 : (blockLenBound Z : ℝ) ^ 2 ≤ 1024 * (Z : ℝ) ^ ((10 : ℝ) / 72) := by
      calc (blockLenBound Z : ℝ) ^ 2 ≤ (32 * (Z : ℝ) ^ ((5 : ℝ) / 72)) ^ 2 :=
            sq_le_sq' (by linarith) hBnd_le
      _ = 1024 * ((Z : ℝ) ^ ((5 : ℝ) / 72)) ^ (2 : ℕ) := by ring
      _ = 1024 * (Z : ℝ) ^ ((10 : ℝ) / 72) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hZR_pos.le]; norm_num
    have hthird_sq : ((⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1) ^ 2 ≤
        25 * (Z : ℝ) ^ ((48 : ℝ) / 72) := by
      have hneg_le : -(5 * (Z : ℝ) ^ ((1 : ℝ) / 3)) ≤
          (⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1 := by
        have h1 : (0 : ℝ) ≤ (Z : ℝ) ^ ((1 : ℝ) / 3) := by positivity
        have h2 : (0 : ℝ) ≤ (⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1 := by
          positivity
        linarith
      calc ((⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1) ^ 2
          ≤ (5 * (Z : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := sq_le_sq' hneg_le hfl_third
      _ = 25 * ((Z : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by ring
      _ = 25 * (Z : ℝ) ^ ((48 : ℝ) / 72) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hZR_pos.le]; norm_num
    have h10_le_48 : (Z : ℝ) ^ ((10 : ℝ) / 72) ≤ (Z : ℝ) ^ ((48 : ℝ) / 72) :=
      Real.rpow_le_rpow_of_exponent_le hZR_ge1 (by norm_num)
    have hinner : 2 * (blockLenBound Z : ℝ) ^ 2 +
        2 * ((⌊((2 * Z + blockLenBound Z : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) + 1) ^ 2 ≤
        2098 * (Z : ℝ) ^ ((48 : ℝ) / 72) := by linarith
    calc ((rejNoPredSet Z).card : ℝ)
        ≤ (1024 * (Z : ℝ) ^ ((10 : ℝ) / 72)) * (2098 * (Z : ℝ) ^ ((48 : ℝ) / 72)) :=
          hp57.trans (mul_le_mul hBnd2 hinner (by positivity) (by positivity))
    _ = (1024 * 2098 : ℝ) * ((Z : ℝ) ^ ((10 : ℝ) / 72) * (Z : ℝ) ^ ((48 : ℝ) / 72)) := by ring
    _ = (2148352 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
          rw [← Real.rpow_add hZR_pos]; norm_num
    _ ≤ (6000000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
          have : (0 : ℝ) ≤ (Z : ℝ) ^ ((58 : ℝ) / 72) := by positivity
          linarith
  -- Common `Bnd^3` bound: `(blockLenBound Z)^3 ≤ 32768 * Z^{15/72}`!
  have hBnd3 : (blockLenBound Z : ℝ) ^ 3 ≤ 32768 * (Z : ℝ) ^ ((15 : ℝ) / 72) := by
    calc (blockLenBound Z : ℝ) ^ 3 ≤ (32 * (Z : ℝ) ^ ((5 : ℝ) / 72)) ^ 3 :=
          pow_le_pow_left₀ hBnd_ge0 hBnd_le 3
    _ = 32768 * ((Z : ℝ) ^ ((5 : ℝ) / 72)) ^ (3 : ℕ) := by ring
    _ = 32768 * (Z : ℝ) ^ ((15 : ℝ) / 72) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hZR_pos.le]; norm_num
  -- 2. `(rejLargePredSet Z).card ≤ 12 * Z^{1/2} * 32768 * Z^{15/72} ≤ 500000 * Z^{58/72}`!
  have hR2 : ((rejLargePredSet Z).card : ℝ) ≤ (500000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
    have h55 : ((rejLargePredSet Z).card : ℝ) ≤
        (6 * (Nat.sqrt Z : ℝ) + 2 * (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) + 4) *
          (blockLenBound Z : ℝ) ^ 3 := by
      exact_mod_cast lemma_5_5_large_predecessors_bound Z hZ1
    have hsq_le : (Nat.sqrt Z : ℝ) ≤ (Z : ℝ) ^ ((1 : ℝ) / 2) := by
      have hnat : (Nat.sqrt Z) ^ 2 ≤ Z := by simpa [sq] using Nat.sqrt_le Z
      have hR : ((Nat.sqrt Z : ℝ)) ^ (2 : ℕ) ≤ (Z : ℝ) := by exact_mod_cast hnat
      calc (Nat.sqrt Z : ℝ) = (((Nat.sqrt Z : ℝ)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (Z : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hR (by norm_num)
    have hfl5 : (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) ≤ (Z : ℝ) ^ ((1 : ℝ) / 2) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hZR_ge1 (by norm_num))
    have h1_le_half : (1 : ℝ) ≤ (Z : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hZR_ge1 (by norm_num)
    have hpref : 6 * (Nat.sqrt Z : ℝ) + 2 * (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) + 4 ≤
        12 * (Z : ℝ) ^ ((1 : ℝ) / 2) := by linarith
    calc ((rejLargePredSet Z).card : ℝ)
        ≤ (12 * (Z : ℝ) ^ ((1 : ℝ) / 2)) * (32768 * (Z : ℝ) ^ ((15 : ℝ) / 72)) :=
          h55.trans (mul_le_mul hpref hBnd3 (by positivity) (by positivity))
    _ = (393216 : ℝ) * ((Z : ℝ) ^ ((1 : ℝ) / 2) * (Z : ℝ) ^ ((15 : ℝ) / 72)) := by ring
    _ = (393216 : ℝ) * (Z : ℝ) ^ ((51 : ℝ) / 72) := by
          rw [← Real.rpow_add hZR_pos]; norm_num
    _ ≤ (500000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
          have h51_58 : (Z : ℝ) ^ ((51 : ℝ) / 72) ≤ (Z : ℝ) ^ ((58 : ℝ) / 72) :=
            Real.rpow_le_rpow_of_exponent_le hZR_ge1 (by norm_num)
          have : (0 : ℝ) ≤ (Z : ℝ) ^ ((58 : ℝ) / 72) := by positivity
          nlinarith
  -- 3. `(rejSmallDistinctSet Z).card ≤ 3 * Z^{11/20} * 32768 * Z^{15/72} ≤ 100000 * Z^{58/72}`
  -- (`11/20 + 15/72 = 273/360 < 290/360 = 58/72`!)
  have hR3 : ((rejSmallDistinctSet Z).card : ℝ) ≤ (100000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
    have h3 : ((rejSmallDistinctSet Z).card : ℝ) ≤
        ((⌊2 * (Z : ℝ) ^ ((11 : ℝ) / 20)⌋₊ : ℝ) + 1) * (blockLenBound Z : ℝ) ^ 3 := by
      exact_mod_cast rejSmallDistinctSet_card_bound Z
    have h11_ge1 : (1 : ℝ) ≤ (Z : ℝ) ^ ((11 : ℝ) / 20) :=
      Real.one_le_rpow hZR_ge1 (by norm_num)
    have hpref3 : (⌊2 * (Z : ℝ) ^ ((11 : ℝ) / 20)⌋₊ : ℝ) + 1 ≤
        3 * (Z : ℝ) ^ ((11 : ℝ) / 20) := by
      have := Nat.floor_le (show 0 ≤ 2 * (Z : ℝ) ^ ((11 : ℝ) / 20) by positivity)
      linarith
    calc ((rejSmallDistinctSet Z).card : ℝ)
        ≤ (3 * (Z : ℝ) ^ ((11 : ℝ) / 20)) * (32768 * (Z : ℝ) ^ ((15 : ℝ) / 72)) :=
          h3.trans (mul_le_mul hpref3 hBnd3 (by positivity) (by positivity))
    _ = (98304 : ℝ) * ((Z : ℝ) ^ ((11 : ℝ) / 20) * (Z : ℝ) ^ ((15 : ℝ) / 72)) := by ring
    _ = (98304 : ℝ) * (Z : ℝ) ^ ((273 : ℝ) / 360) := by
          rw [← Real.rpow_add hZR_pos]; norm_num
    _ ≤ (100000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72) := by
          have hle_exp : (Z : ℝ) ^ ((273 : ℝ) / 360) ≤ (Z : ℝ) ^ ((58 : ℝ) / 72) :=
            Real.rpow_le_rpow_of_exponent_le hZR_ge1 (by norm_num)
          have : (0 : ℝ) ≤ (Z : ℝ) ^ ((58 : ℝ) / 72) := by positivity
          nlinarith
  -- Combine via Lemma 5.6: `(⌊Z^{5/72}⌋₊ + 1) ≤ 2 * Z^{5/72}`, and `(58 + 5) / 72 = 63 / 72 = 7 / 8`!
  have h56 : ((smallRejSet Z).card : ℝ) ≤
      ((⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) + 1) *
        (((rejNoPredSet Z).card : ℝ) + ((rejLargePredSet Z).card : ℝ) +
          ((rejSmallDistinctSet Z).card : ℝ)) := by
    exact_mod_cast lemma_5_6_and_prop_4_3_combined Z
  have hchain_fac : (⌊(Z : ℝ) ^ ((5 : ℝ) / 72)⌋₊ : ℝ) + 1 ≤ 2 * (Z : ℝ) ^ ((5 : ℝ) / 72) := by
    have := Nat.floor_le (show 0 ≤ (Z : ℝ) ^ ((5 : ℝ) / 72) by positivity)
    linarith
  calc ((smallRejSet Z).card : ℝ)
      ≤ (2 * (Z : ℝ) ^ ((5 : ℝ) / 72)) * ((6600000 : ℝ) * (Z : ℝ) ^ ((58 : ℝ) / 72)) := by
        refine h56.trans (mul_le_mul hchain_fac ?_ (by positivity) (by positivity))
        linarith
  _ = (13200000 : ℝ) * ((Z : ℝ) ^ ((5 : ℝ) / 72) * (Z : ℝ) ^ ((58 : ℝ) / 72)) := by ring
  _ = (13200000 : ℝ) * (Z : ℝ) ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_add hZR_pos]; norm_num
  _ ≤ (20000000 : ℝ) * (Z : ℝ) ^ ((7 : ℝ) / 8) := by
        have : (0 : ℝ) ≤ (Z : ℝ) ^ ((7 : ℝ) / 8) := by positivity
        linarith

/-- Sum of small rejected prime gaps `p_{k+1} - p_k ≤ p_k^{5/72}` with `p_k ≤ N`. -/
noncomputable def smallRejectedPrimeGapSum (N : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ =>
      primeAt k ≤ N ∧ IsRejectedPrimeGap k ∧ IsSmallPrimeGap k),
    (primeAt (k + 1) - primeAt k)

/-- **Pratt Proposition 2.3 (`421-Pratt.pdf`, p. 5 & p. 10 — 100% UNCONDITIONAL):**
As `N → ∞`, `smallRejectedPrimeGapSum N / N → 0` (with explicit power saving `O(N^{-1/18})`). -/
theorem pratt_prop_2_3_small_rejected_prime_gaps_o_aux :
    Tendsto (fun N : ℕ => (smallRejectedPrimeGapSum N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun N : ℕ => (40000000 : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 18))) atTop (𝓝 0) := by
    have hrpow_top : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 18)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨⌈(max 0 b) ^ (18 : ℕ)⌉₊, fun n hn => ?_⟩
      have hb0 : 0 ≤ max 0 b := le_max_left 0 b
      have hnR : (max 0 b) ^ (18 : ℕ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      calc b ≤ max 0 b := le_max_right 0 b
      _ = ((max 0 b) ^ (18 : ℕ)) ^ ((1 : ℝ) / 18) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 18) := Real.rpow_le_rpow (by positivity) hnR (by norm_num)
    exact (tendsto_const_nhds (x := (40000000 : ℝ))).div_atTop hrpow_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by linarith
    let idx := (Finset.range (N + 1)).filter (fun k : ℕ =>
      primeAt k ≤ N ∧ IsRejectedPrimeGap k ∧ IsSmallPrimeGap k)
    have hsum_eq : (smallRejectedPrimeGapSum N : ℝ) =
        ∑ k ∈ idx, ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by
      unfold smallRejectedPrimeGapSum
      rw [Nat.cast_sum]
    have hidx_sub : idx ⊆ smallRejSet (2 * N) := by
      intro k hk
      simp only [idx, Finset.mem_filter] at hk
      have hbert := primeAt_succ_lt_two_mul k
      exact mem_smallRejSet_iff.mpr ⟨by omega, hk.2.2.1, hk.2.2.2⟩
    have hsum_le : (smallRejectedPrimeGapSum N : ℝ) ≤
        ((smallRejSet (2 * N)).card : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 72) := by
      rw [hsum_eq]
      calc (∑ k ∈ idx, ((primeAt (k + 1) - primeAt k : ℕ) : ℝ))
          ≤ ∑ _k ∈ idx, (N : ℝ) ^ ((5 : ℝ) / 72) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [idx, Finset.mem_filter] at hk
            have hpk_N : (primeAt k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk.2.1
            exact hk.2.2.2.trans (Real.rpow_le_rpow (by positivity) hpk_N (by norm_num))
      _ = (idx.card : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 72) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((smallRejSet (2 * N)).card : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 72) := by
            have hcard : (idx.card : ℝ) ≤ ((smallRejSet (2 * N)).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hidx_sub)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have h2N_bound := smallRejSet_card_rpow_bound (Z := 2 * N) (by omega)
    have h2_78 : ((2 * N : ℕ) : ℝ) ^ ((7 : ℝ) / 8) ≤ 2 * (N : ℝ) ^ ((7 : ℝ) / 8) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hNR_pos.le]
      have h2le : (2 : ℝ) ^ ((7 : ℝ) / 8) ≤ 2 := by
        calc (2 : ℝ) ^ ((7 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (by positivity)
    have htot_N : (smallRejectedPrimeGapSum N : ℝ) ≤
        (40000000 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 18) := by
      calc (smallRejectedPrimeGapSum N : ℝ)
          ≤ ((20000000 : ℝ) * ((2 * N : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) * (N : ℝ) ^ ((5 : ℝ) / 72) :=
            hsum_le.trans (mul_le_mul_of_nonneg_right h2N_bound (by positivity))
      _ ≤ ((20000000 : ℝ) * (2 * (N : ℝ) ^ ((7 : ℝ) / 8))) * (N : ℝ) ^ ((5 : ℝ) / 72) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_78 (by norm_num)) (by positivity)
      _ = (40000000 : ℝ) * ((N : ℝ) ^ ((7 : ℝ) / 8) * (N : ℝ) ^ ((5 : ℝ) / 72)) := by ring
      _ = (40000000 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 18) := by
            rw [← Real.rpow_add hNR_pos]; norm_num
    have hN18_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 18) := Real.rpow_pos_of_pos hNR_pos _
    rw [div_le_div_iff₀ hNR_pos hN18_pos]
    calc (smallRejectedPrimeGapSum N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 18)
        ≤ ((40000000 : ℝ) * (N : ℝ) ^ ((17 : ℝ) / 18)) * (N : ℝ) ^ ((1 : ℝ) / 18) :=
          mul_le_mul_of_nonneg_right htot_N hN18_pos.le
    _ = (40000000 : ℝ) * ((N : ℝ) ^ ((17 : ℝ) / 18) * (N : ℝ) ^ ((1 : ℝ) / 18)) := by ring
    _ = (40000000 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hNR_pos]; norm_num
    _ = (40000000 : ℝ) * (N : ℝ) := by rw [Real.rpow_one]

end Erdos421Proofs
