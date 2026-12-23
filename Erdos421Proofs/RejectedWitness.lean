/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Erdos421Proofs.Construction

/-!
# Pratt Sections 4 & 5a — Rejected-Interval Dichotomy, Length Bounds, and Multiplier Inequalities

Formalizes Section 4 (`Lemma 4.1` and `Lemma 4.2`) and the predecessor multiplier geometry of
Section 5 (`Lemma 5.1`, `Lemma 5.2`, and `Lemma 5.3`) of Kyle Pratt's *A "Digested" Proof of Erdős
Problem #421* (`421-Pratt.pdf`, pp. 7–12) at `θ = 5 / 72`:
1. **`lemma_4_1_rejected_dichotomy`**: Every rejected prime gap `(p_k, p_{k+1})` produces an
   equality of nonempty consecutive products with `1 ≤ K < L`, `p_k < m`, `m + K - 1 < p_{k+1}`,
   where either:
   - *(No Predecessor)* `∏_{ℓ < L} (x + ℓ) = ∏_{j < K} (m + j)` for some `2 ≤ x` with
     `x + L - 1 < p_{k+1}`, or
   - *(Has Predecessor)* `∏_{ℓ < L} prattSeq (u + ℓ) = ∏_{j < K} (m + j)` with
     `prattSeq (u + L - 1) < p_k` and an index `i ∈ [u, u + L - 1)` where
     `prattSeq i = p_t` and `prattSeq (i + 1) = p_{t+1}` for an earlier rejected prime gap `t < k`.
2. **`lemma_4_2_length_bounds`**: Whenever `IsSmallPrimeGap k` (`p_{k+1} - p_k ≤ p_k^{5/72}`),
   `K ≤ ⌊p_{k+1}^{5/72}⌋₊` and `L ≤ 2 * ⌈15 * p_{k+1}^{5/72}⌉₊`.
3. **`lemma_5_1_multipliers`**, **`lemma_5_2_distinct_multipliers`**, and
   **`lemma_5_3_small_large_distinct_multipliers`**.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos421Proofs

/-- A prime gap `(primeAt k, primeAt (k + 1))` is *small* if `p_{k+1} - p_k ≤ p_k^{5/72}`. -/
def IsSmallPrimeGap (k : ℕ) : Prop :=
  ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤ (primeAt k : ℝ) ^ ((5 : ℝ) / 72)

/-! ## Enumeration of Candidate Set `B = prattFinset k ∪ Ioc (primeAt k) (primeAt (k + 1))` -/

lemma enumFinset_candidate_split (k : ℕ) :
    let r := (prattFinset k).card
    let g := primeAt (k + 1) - primeAt k
    let B := prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1))
    B.card = r + g ∧
    (∀ i < r, enumFinset B i = prattSeq i) ∧
    (∀ j < g, enumFinset B (r + j) = primeAt k + 1 + j) := by
  intro r g B
  have hlt_p : primeAt k < primeAt (k + 1) := primeAt_strictMono (Nat.lt_succ_self k)
  have hdisj : Disjoint (prattFinset k) (Finset.Ioc (primeAt k) (primeAt (k + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (prattFinset_subset_Icc k x hx1).2
    have h2 := (Finset.mem_Ioc.mp hx2).1
    omega
  have hcardB : B.card = r + g := by
    dsimp [B, r, g]
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc]
  have hinit : ∀ a ∈ prattFinset k, ∀ b ∈ B, b ∉ prattFinset k → a < b := by
    intro a ha b hb hbnot
    have ha_le := (prattFinset_subset_Icc k a ha).2
    rcases Finset.mem_union.mp hb with hbk | hbIoc
    · exact False.elim (hbnot hbk)
    · have hb_gt := (Finset.mem_Ioc.mp hbIoc).1
      omega
  have hprefix : ∀ i < r, enumFinset B i = prattSeq i := by
    intro i hi
    rw [enumFinset_eq_of_initial_segment Finset.subset_union_left hinit i hi,
      prattSeq_eq_enumFinset_prattFinset k i hi]
  refine ⟨hcardB, hprefix, ?_⟩
  -- For the suffix `0 ≤ j < g`, define the explicit strictly increasing enumeration of `B`!
  let f : Fin B.card → ℕ := fun idx =>
    if idx.1 < r then enumFinset (prattFinset k) idx.1 else primeAt k + 1 + (idx.1 - r)
  have hf_mem : ∀ idx : Fin B.card, f idx ∈ B := by
    intro idx
    dsimp only [f]
    split_ifs with hlt
    · exact Finset.mem_union_left _ (enumFinset_mem (prattFinset k) hlt)
    · refine Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, ?_⟩)
      have hidx : idx.1 < r + g := hcardB ▸ idx.2
      omega
  have hf_strict : StrictMono f := by
    intro i1 i2 h12
    have h12' : i1.1 < i2.1 := Fin.mk_lt_mk.mp h12
    dsimp only [f]
    split_ifs with h1 h2 h2'
    · exact enumFinset_strictMonoOn (prattFinset k) h12' h2
    · have hle : enumFinset (prattFinset k) i1.1 ≤ primeAt k :=
        (prattFinset_subset_Icc k _ (enumFinset_mem (prattFinset k) h1)).2
      omega
    · omega
    · omega
  have huniq := Finset.orderEmbOfFin_unique (s := B) (h := rfl) (f := f) hf_mem hf_strict
  intro j hj
  have hrj : r + j < B.card := by omega
  simp only [enumFinset, hrj, ↓reduceDIte]
  have heq := (congrFun huniq ⟨r + j, hrj⟩).symm
  rw [heq]
  dsimp only [f]
  have hnot : ¬ (r + j < r) := by omega
  simp only [hnot, ↓reduceIte]
  omega

/-- Canceling overlapping indices from two non-nested intervals `[α, β]` and `[α', β']` with equal
products of elements `≥ 2` produces two **disjoint** nonempty intervals `u₀ ≤ v₀ < e₀ ≤ f₀` with
equal products! -/
lemma disjoint_equal_block_products_of_not_productDistinct {B : Finset ℕ}
    (h2 : ∀ x ∈ B, 2 ≤ x) (hnot : ¬ IsProductDistinctFinset B) :
    ∃ u0 v0 e0 f0 : ℕ,
      u0 ≤ v0 ∧ v0 < e0 ∧ e0 ≤ f0 ∧ f0 < B.card ∧
      (∏ i ∈ Finset.Icc u0 v0, enumFinset B i) = ∏ j ∈ Finset.Icc e0 f0, enumFinset B j := by
  unfold IsProductDistinctFinset at hnot
  -- Negate universal quantifier cleanly via `Classical.not_forall`
  have hex : ∃ α β α' β' : ℕ,
      α ≤ β ∧ β < B.card ∧ α' ≤ β' ∧ β' < B.card ∧
      (∏ i ∈ Finset.Icc α β, enumFinset B i) = (∏ j ∈ Finset.Icc α' β', enumFinset B j) ∧
      ¬ (α = α' ∧ β = β') := by
    by_contra hall
    apply hnot
    intro α β α' β' h1 h2' h3 h4 h5
    by_contra hne
    exact hall ⟨α, β, α', β', h1, h2', h3, h4, h5, hne⟩
  rcases hex with ⟨α, β, α', β', hαβ, hβ, hα'β', hβ', hprod, hne⟩
  have henum2 : ∀ i < B.card, 2 ≤ enumFinset B i := fun i hi => h2 _ (enumFinset_mem B hi)
  -- Helper: `[a, b]` cannot be properly contained in `[c, d]` if their products are equal!
  have no_proper_sub : ∀ {a b c d : ℕ},
      c ≤ a → a ≤ b → b ≤ d → d < B.card → (a ≠ c ∨ b ≠ d) →
      (∏ i ∈ Finset.Icc a b, enumFinset B i) ≠ (∏ j ∈ Finset.Icc c d, enumFinset B j) := by
    intro a b c d hca hab hbd hd hproper heq
    have hsub : Finset.Icc a b ⊆ Finset.Icc c d := fun x hx =>
      Finset.mem_Icc.mpr ⟨le_trans hca (Finset.mem_Icc.mp hx).1,
        le_trans (Finset.mem_Icc.mp hx).2 hbd⟩
    have hsplit : (∏ j ∈ Finset.Icc c d, enumFinset B j) =
        (∏ j ∈ Finset.Icc c d \ Finset.Icc a b, enumFinset B j) *
          (∏ i ∈ Finset.Icc a b, enumFinset B i) :=
      (Finset.prod_sdiff hsub).symm
    have hpos : 0 < ∏ i ∈ Finset.Icc a b, enumFinset B i := by
      refine Finset.prod_pos fun i hi => ?_
      have := henum2 i (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 (lt_of_le_of_lt hbd hd))
      omega
    have hrem1 : (∏ j ∈ Finset.Icc c d \ Finset.Icc a b, enumFinset B j) = 1 := by
      have hmul : 1 * (∏ i ∈ Finset.Icc a b, enumFinset B i) =
          (∏ j ∈ Finset.Icc c d \ Finset.Icc a b, enumFinset B j) *
            (∏ i ∈ Finset.Icc a b, enumFinset B i) := by
        calc 1 * (∏ i ∈ Finset.Icc a b, enumFinset B i)
            = ∏ i ∈ Finset.Icc a b, enumFinset B i := one_mul _
        _ = ∏ j ∈ Finset.Icc c d, enumFinset B j := heq
        _ = (∏ j ∈ Finset.Icc c d \ Finset.Icc a b, enumFinset B j) *
              (∏ i ∈ Finset.Icc a b, enumFinset B i) := hsplit
      exact (Nat.eq_of_mul_eq_mul_right hpos hmul).symm
    -- Yet `Icc c d \ Icc a b` contains either `c` (if `c < a`) or `d` (if `b < d`), which has value `≥ 2`!
    obtain ⟨w, hw_mem⟩ : ∃ w, w ∈ Finset.Icc c d \ Finset.Icc a b := by
      rcases hproper with hne1 | hne2
      · refine ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
        rw [Finset.mem_Icc]; omega
      · refine ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
        rw [Finset.mem_Icc]; omega
    have hw_le : enumFinset B w ≤ ∏ j ∈ Finset.Icc c d \ Finset.Icc a b, enumFinset B j := by
      refine Nat.le_of_dvd (by rw [hrem1]; omega) ?_
      exact Finset.dvd_prod_of_mem _ hw_mem
    have hw_lt : w < B.card :=
      lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hw_mem).1).2 hd
    have := henum2 w hw_lt
    omega
  -- Symmetric reduction to `a < a'` and `b < b'`
  have reduce_ordered : ∀ {a b a' b' : ℕ},
      a ≤ b → b < B.card → a' ≤ b' → b' < B.card →
      a < a' → b < b' →
      (∏ i ∈ Finset.Icc a b, enumFinset B i) = (∏ j ∈ Finset.Icc a' b', enumFinset B j) →
      ∃ u0 v0 e0 f0 : ℕ,
        u0 ≤ v0 ∧ v0 < e0 ∧ e0 ≤ f0 ∧ f0 < B.card ∧
        (∏ i ∈ Finset.Icc u0 v0, enumFinset B i) = ∏ j ∈ Finset.Icc e0 f0, enumFinset B j := by
    intro a b a' b' hab hb ha'b' hb' haa' hbb' heq
    by_cases hdisj : b < a'
    · exact ⟨a, b, a', b', hab, hdisj, ha'b', hb', heq⟩
    · have ha'b : a' ≤ b := by omega
      -- Cancel `∏ k ∈ Icc a' b, enumFinset B k`!
      have hsplit1 : Finset.Icc a b = Finset.Icc a (a' - 1) ∪ Finset.Icc a' b := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj1 : Disjoint (Finset.Icc a (a' - 1)) (Finset.Icc a' b) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hsplit2 : Finset.Icc a' b' = Finset.Icc a' b ∪ Finset.Icc (b + 1) b' := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj2 : Disjoint (Finset.Icc a' b) (Finset.Icc (b + 1) b') := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit1, Finset.prod_union hdisj1, hsplit2, Finset.prod_union hdisj2,
        mul_comm (∏ x ∈ Finset.Icc a' b, enumFinset B x)] at heq
      have hpos : 0 < ∏ x ∈ Finset.Icc a' b, enumFinset B x := by
        refine Finset.prod_pos fun x hx => ?_
        have := henum2 x (lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 hb)
        omega
      have hcancel := Nat.eq_of_mul_eq_mul_right hpos heq
      exact ⟨a, a' - 1, b + 1, b', by omega, by omega, by omega, hb', hcancel⟩
  rcases lt_trichotomy α α' with hlt | rfl | hgt
  · have hbb' : β < β' := by
      by_contra hge
      have hβ'β : β' ≤ β := by omega
      exact no_proper_sub (le_of_lt hlt) hα'β' hβ'β hβ (Or.inl (by omega)) hprod.symm
    exact reduce_ordered hαβ hβ hα'β' hβ' hlt hbb' hprod
  · rcases lt_trichotomy β β' with hblt | rfl | hbgt
    · exact False.elim (no_proper_sub le_rfl hαβ (le_of_lt hblt) hβ' (Or.inr (by omega)) hprod)
    · exact False.elim (hne ⟨rfl, rfl⟩)
    · exact False.elim (no_proper_sub le_rfl hα'β' (le_of_lt hbgt) hβ (Or.inr (by omega)) hprod.symm)
  · have hbb' : β' < β := by
      by_contra hge
      have hββ' : β ≤ β' := by omega
      exact no_proper_sub (le_of_lt hgt) hαβ hββ' hβ' (Or.inl (by omega)) hprod
    exact reduce_ordered hα'β' hβ' hαβ hβ hgt hbb' hprod.symm

/-- Reindexing helper: `∏ i ∈ Icc u (u + M - 1), f i = ∏ l ∈ range M, f (u + l)` for `1 ≤ M`. -/
lemma prod_Icc_eq_prod_range_add (f : ℕ → ℕ) (u M : ℕ) (hM : 1 ≤ M) :
    (∏ i ∈ Finset.Icc u (u + M - 1), f i) = ∏ l ∈ Finset.range M, f (u + l) := by
  have hbij : Finset.Icc u (u + M - 1) = (Finset.range M).image (fun l => u + l) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x - u, by omega, by omega⟩
    · rintro ⟨l, hl, rfl⟩
      omega
  rw [hbij, Finset.prod_image (fun a _ b _ h => by omega)]

/-- **Pratt Lemma 4.1 + Predecessor Dichotomy (`421-Pratt.pdf`, pp. 7–9):**
Every rejected prime gap `k` (`IsRejectedPrimeGap k`) yields `1 ≤ K < L` and `m` with
`primeAt k < m` and `m + K - 1 < primeAt (k + 1)` such that either:
- *(Left: No Predecessor)* `∃ x ≥ 2, x + L - 1 < primeAt (k + 1) ∧ ∏_{l < L} (x + l) = ∏_{j < K} (m + j)`, or
- *(Right: Has Predecessor)* `∃ u t i, i ∈ [u, u + L - 1) ∧ IsRejectedPrimeGap t ∧ t < k ∧ prattSeq i = primeAt t ∧ prattSeq (i + 1) = primeAt (t + 1) ∧ prattSeq (u + L - 1) < primeAt k ∧ ∏_{l < L} prattSeq (u + l) = ∏_{j < K} (m + j)`. -/
theorem lemma_4_1_rejected_dichotomy {k : ℕ} (hrej : IsRejectedPrimeGap k) :
    ∃ K L m : ℕ,
      1 ≤ K ∧ K < L ∧ primeAt k < m ∧ m + K - 1 < primeAt (k + 1) ∧
      ((∃ x : ℕ, 2 ≤ x ∧ x + L - 1 < primeAt (k + 1) ∧
          (∏ l ∈ Finset.range L, (x + l)) = ∏ j ∈ Finset.range K, (m + j)) ∨
       (∃ u t i : ℕ,
          u ≤ i ∧ i + 1 < u + L ∧ IsRejectedPrimeGap t ∧ t < k ∧
          prattSeq i = primeAt t ∧ prattSeq (i + 1) = primeAt (t + 1) ∧
          prattSeq (u + L - 1) < primeAt k ∧
          (∏ l ∈ Finset.range L, prattSeq (u + l)) = ∏ j ∈ Finset.range K, (m + j))) := by
  let r := (prattFinset k).card
  let g := primeAt (k + 1) - primeAt k
  let B := prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1))
  obtain ⟨hcardB, hprefix, hsuffix⟩ := enumFinset_candidate_split k
  have hB2 : ∀ x ∈ B, 2 ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxk | hxIoc
    · exact (prattFinset_subset_Icc k x hxk).1
    · have := two_le_primeAt k
      have := (Finset.mem_Ioc.mp hxIoc).1
      omega
  obtain ⟨u0, v0, e0, f0, huv0, hve0, hef0, hf0, hprod⟩ :=
    disjoint_equal_block_products_of_not_productDistinct hB2 hrej
  -- Step 1: No `enumFinset B j` (`e0 ≤ j ≤ f0`) is prime!
  have hno_prime_rhs : ∀ j ∈ Finset.Icc e0 f0, ¬ (enumFinset B j).Prime := by
    intro j hj hjp
    have hdvd_rhs : enumFinset B j ∣ ∏ idx ∈ Finset.Icc e0 f0, enumFinset B idx :=
      Finset.dvd_prod_of_mem _ hj
    have hdvd_lhs : enumFinset B j ∣ ∏ idx ∈ Finset.Icc u0 v0, enumFinset B idx :=
      hprod ▸ hdvd_rhs
    rcases (prime_dvd_finset_prod_iff _ _ hjp).mp hdvd_lhs with ⟨i, hi, hidvd⟩
    have hi_lt_j : i < j := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2
      (lt_of_lt_of_le hve0 (Finset.mem_Icc.mp hj).1)
    have hj_lt : j < B.card := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hf0
    have hlt_val : enumFinset B i < enumFinset B j := enumFinset_strictMonoOn B hi_lt_j hj_lt
    have hipos : 0 < enumFinset B i := by
      have := hB2 _ (enumFinset_mem B (lt_trans hi_lt_j hj_lt)); omega
    have hle_val := Nat.le_of_dvd hipos hidvd
    omega
  -- Step 2: `r ≤ e0` and `f0 < r + g - 1` (i.e. `primeAt k < enumFinset B e0` and `enumFinset B f0 < primeAt (k + 1)`)!
  have hf0_ge_r : r ≤ f0 := by
    by_contra hlt_r
    have hf0_lt : f0 < r := by omega
    -- Then both blocks lie inside `prattFinset k`, contradicting Proposition 2.1!
    have hrew1 : (∏ i ∈ Finset.Icc u0 v0, enumFinset B i) =
        ∏ i ∈ Finset.Icc u0 v0, enumFinset (prattFinset k) i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_r : i < r := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [hprefix i hi_r, prattSeq_eq_enumFinset_prattFinset k i hi_r]
    have hrew2 : (∏ j ∈ Finset.Icc e0 f0, enumFinset B j) =
        ∏ j ∈ Finset.Icc e0 f0, enumFinset (prattFinset k) j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_r : j < r := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [hprefix j hj_r, prattSeq_eq_enumFinset_prattFinset k j hj_r]
    rw [hrew1, hrew2] at hprod
    have heq := prattFinset_isProductDistinct k huv0 (by omega) hef0 hf0_lt hprod
    omega
  --Note `enumFinset B (r - 1) = primeAt k`!
  have hr_pos : 1 ≤ r := by have := card_prattFinset_ge_succ k; omega
  have henum_pk : enumFinset B (r - 1) = primeAt k := by
    have hr1_lt : r - 1 < r := by omega
    rw [hprefix (r - 1) hr1_lt, prattSeq_eq_enumFinset_prattFinset k (r - 1) hr1_lt]
    -- `primeAt k ∈ prattFinset k` and every element of `prattFinset k` is `≤ primeAt k`!
    rcases (mem_iff_exists_enumFinset (prattFinset k) (primeAt k)).mp
      (primeAt_mem_prattFinset k) with ⟨idx, hidx, hidx_eq⟩
    rcases eq_or_lt_of_le (show idx ≤ r - 1 by omega) with rfl | hlt_idx
    · exact hidx_eq
    · have h1 := enumFinset_strictMonoOn (prattFinset k) hlt_idx hr1_lt
      have h2 := (prattFinset_subset_Icc k _ (enumFinset_mem (prattFinset k) hr1_lt)).2
      omega
  have he0_ge_r : r ≤ e0 := by
    by_contra hlt_r
    -- Then `e0 ≤ r - 1 ≤ f0`, so `r - 1 ∈ Icc e0 f0`, making `enumFinset B (r - 1) = primeAt k` prime!
    have hmem : r - 1 ∈ Finset.Icc e0 f0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hno_prime_rhs (r - 1) hmem (henum_pk ▸ primeAt_prime k)
  have hf0_lt_last : f0 - r + 1 < g := by
    have hf0_rg : f0 < r + g := hcardB ▸ hf0
    have hlt_pk : primeAt k < primeAt (k + 1) := primeAt_strictMono (Nat.lt_succ_self k)
    have hf0_lt : f0 - r < g := by omega
    rcases eq_or_lt_of_le (show f0 - r + 1 ≤ g by omega) with heq_last | hlt_last
    · have hf0_val : enumFinset B f0 = primeAt (k + 1) := by
        have h1 := hsuffix (f0 - r) hf0_lt
        have hr_add : r + (f0 - r) = f0 := by omega
        rw [hr_add] at h1
        dsimp only [B]
        rw [h1]
        dsimp only [g] at heq_last
        omega
      have hmem : f0 ∈ Finset.Icc e0 f0 := Finset.mem_Icc.mpr ⟨hef0, le_rfl⟩
      exact False.elim (hno_prime_rhs f0 hmem (hf0_val ▸ primeAt_prime (k + 1)))
    · exact hlt_last
  -- Write `m = enumFinset B e0 = primeAt k + 1 + (e0 - r)` and `K = f0 - e0 + 1`, `L = v0 - u0 + 1`!
  let K := f0 - e0 + 1
  let L := v0 - u0 + 1
  let m := primeAt k + 1 + (e0 - r)
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := by omega
  have hm_gt_pk : primeAt k < m := by omega
  have hmK_lt : m + K - 1 < primeAt (k + 1) := by
    dsimp only [m, K]
    dsimp only [g] at hf0_lt_last
    omega
  have hrhs_eq : (∏ j ∈ Finset.Icc e0 f0, enumFinset B j) = ∏ j ∈ Finset.range K, (m + j) := by
    have hf0_eq : e0 + K - 1 = f0 := by omega
    rw [← hf0_eq, prod_Icc_eq_prod_range_add (enumFinset B) e0 K hK1]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjK : j < K := Finset.mem_range.mp hj
    have hej_lt : (e0 - r) + j < g := by omega
    have hr_add : r + ((e0 - r) + j) = e0 + j := by omega
    have hs := hsuffix ((e0 - r) + j) hej_lt
    rw [hr_add] at hs
    rw [hs]
    dsimp only [m]
    omega
  -- Step 3: Show `K < L` (`f0 - e0 < v0 - u0`) because every factor on LHS is `< m`!
  have hKL : K < L := by
    by_contra hge
    have hLK : L ≤ K := by omega
    have hlhs_reidx : (∏ i ∈ Finset.Icc u0 v0, enumFinset B i) =
        ∏ l ∈ Finset.range L, enumFinset B (u0 + l) := by
      have hv0_eq : u0 + L - 1 = v0 := by omega
      rw [← hv0_eq, prod_Icc_eq_prod_range_add (enumFinset B) u0 L hL1]
    -- Strictly compare `enumFinset B (u0 + l) < m + l`!
    -- Indeed `u0 + l ≤ v0 < e0`, so `e0 - (u0 + l) ≥ L - l`, hence by strict monotonicity
    -- `enumFinset B (u0 + l) ≤ enumFinset B e0 - (e0 - (u0 + l)) < m ≤ m + l`!
    have hfactor_lt : ∀ l < L, enumFinset B (u0 + l) < m + l := by
      intro l hl
      have hul_lt_e0 : u0 + l < e0 := by omega
      have he0_lt : e0 < B.card := lt_of_le_of_lt hef0 hf0
      have hlt_m : enumFinset B (u0 + l) < enumFinset B e0 :=
        enumFinset_strictMonoOn B hul_lt_e0 he0_lt
      have he0_val : enumFinset B e0 = m := by
        have hs := hsuffix (e0 - r) (by omega)
        have hr_add : r + (e0 - r) = e0 := by omega
        rw [hr_add] at hs
        exact hs
      omega
    have h0 : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hstrict_L : (∏ l ∈ Finset.range L, enumFinset B (u0 + l)) <
        ∏ l ∈ Finset.range L, (m + l) := by
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
      have hlt0 : enumFinset B (u0 + 0) < m + 0 := hfactor_lt 0 (by omega)
      have hle_rest : (∏ l ∈ (Finset.range L).erase 0, enumFinset B (u0 + l)) ≤
          ∏ l ∈ (Finset.range L).erase 0, (m + l) :=
        Finset.prod_le_prod fun l hl =>
          le_of_lt (hfactor_lt l (Finset.mem_range.mp (Finset.mem_of_mem_erase hl)))
      have hpos_rest : 0 < ∏ l ∈ (Finset.range L).erase 0, (m + l) :=
        Finset.prod_pos fun l _ => by omega
      calc enumFinset B (u0 + 0) * ∏ l ∈ (Finset.range L).erase 0, enumFinset B (u0 + l)
          ≤ enumFinset B (u0 + 0) * ∏ l ∈ (Finset.range L).erase 0, (m + l) :=
            Nat.mul_le_mul_left _ hle_rest
      _ < (m + 0) * ∏ l ∈ (Finset.range L).erase 0, (m + l) :=
          Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest
    have hsub_KL : (∏ l ∈ Finset.range L, (m + l)) ≤ ∏ j ∈ Finset.range K, (m + j) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hLK) ?_
      intro j _ _; omega
    rw [hlhs_reidx, hrhs_eq] at hprod
    omega
  refine ⟨K, L, m, hK1, hKL, hm_gt_pk, hmK_lt, ?_⟩
  -- Step 4: Dichotomy on `u0` vs `r` (`enumFinset B u0 > primeAt k` vs `enumFinset B u0 ≤ primeAt k`)
  by_cases hu0_ge_r : r ≤ u0
  · -- Case 1: `r ≤ u0 ≤ v0 < e0`, so left block is consecutive integers in `(primeAt k, m)`!
    left
    let x := primeAt k + 1 + (u0 - r)
    have hx2 : 2 ≤ x := by have := two_le_primeAt k; omega
    have hxL_lt : x + L - 1 < primeAt (k + 1) := by
      dsimp only [x, L]
      omega
    have hlhs_eq : (∏ i ∈ Finset.Icc u0 v0, enumFinset B i) = ∏ l ∈ Finset.range L, (x + l) := by
      have hv0_eq : u0 + L - 1 = v0 := by omega
      rw [← hv0_eq, prod_Icc_eq_prod_range_add (enumFinset B) u0 L hL1]
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlL : l < L := Finset.mem_range.mp hl
      have hul_lt : (u0 - r) + l < g := by omega
      have hr_add : r + ((u0 - r) + l) = u0 + l := by omega
      have hs := hsuffix ((u0 - r) + l) hul_lt
      rw [hr_add] at hs
      rw [hs]
      dsimp only [x]
      omega
    exact ⟨x, hx2, hxL_lt, hlhs_eq.symm.trans (hprod.trans hrhs_eq)⟩
  · -- Case 2: `u0 ≤ r - 1`! By Bertrand's postulate (`primeAt (k + 1) < 2 * primeAt k`),
    -- `v0 < r - 1` MUST hold (since `r - 1 ∈ Icc u0 v0` would make `primeAt k ∣ ∏ (m + j)`!)
    have hv0_lt_r1 : v0 < r - 1 := by
      by_contra hge_r1
      have hmem_pk : r - 1 ∈ Finset.Icc u0 v0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdvd_lhs : primeAt k ∣ ∏ i ∈ Finset.Icc u0 v0, enumFinset B i := by
        have hd := Finset.dvd_prod_of_mem (enumFinset B) hmem_pk
        rwa [henum_pk] at hd
      have hdvd_rhs : primeAt k ∣ ∏ j ∈ Finset.range K, (m + j) :=
        (hprod.trans hrhs_eq) ▸ hdvd_lhs
      rcases (prime_dvd_finset_prod_iff _ _ (primeAt_prime k)).mp hdvd_rhs with ⟨j, hj, hjdvd⟩
      have hjK : j < K := Finset.mem_range.mp hj
      have hbert := primeAt_succ_lt_two_mul k
      -- `primeAt k < m + j ≤ m + K - 1 < primeAt (k + 1) < 2 * primeAt k`, impossible if `primeAt k ∣ m + j`!
      rcases hjdvd with ⟨q, hq⟩
      have hq_gt1 : 1 < q := by
        by_contra hq1
        have hqle : q ≤ 1 := by omega
        have : primeAt k * q ≤ primeAt k * 1 := Nat.mul_le_mul_left _ hqle
        omega
      have : 2 * primeAt k ≤ primeAt k * q := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega : 2 ≤ q)
      omega
    -- Thus `u0 ≤ v0 < r - 1 < r`, so `enumFinset B (u0 + l) = prattSeq (u0 + l)` for all `l < L`,
    -- and `prattSeq (u0 + L - 1) = prattSeq v0 < primeAt k`!
    have hlhs_pratt : (∏ i ∈ Finset.Icc u0 v0, enumFinset B i) =
        ∏ l ∈ Finset.range L, prattSeq (u0 + l) := by
      have hv0_eq : u0 + L - 1 = v0 := by omega
      rw [← hv0_eq, prod_Icc_eq_prod_range_add (enumFinset B) u0 L hL1]
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlL : l < L := Finset.mem_range.mp hl
      exact hprefix (u0 + l) (by omega)
    have hv0_lt_pk : prattSeq (u0 + L - 1) < primeAt k := by
      calc prattSeq (u0 + L - 1)
          = prattSeq v0 := by congr 1; omega
      _ = enumFinset B v0 := (hprefix v0 (by omega)).symm
      _ < enumFinset B (r - 1) := enumFinset_strictMonoOn B hv0_lt_r1 (by omega)
      _ = primeAt k := henum_pk
    -- Check whether `prattSeq u0, ..., prattSeq (u0 + L - 1)` are all consecutive integers!
    by_cases hconsec : ∀ l < L, prattSeq (u0 + l) = prattSeq u0 + l
    · left
      let x := prattSeq u0
      have hx2 : 2 ≤ x := by
        have := prattSeq_zero_eq_two
        have := prattSeq_strictMono.monotone (Nat.zero_le u0)
        omega
      have hxL_lt : x + L - 1 < primeAt (k + 1) := by
        have hlast := hconsec (L - 1) (by omega)
        have hL_sub : u0 + (L - 1) = u0 + L - 1 := by omega
        rw [hL_sub] at hlast
        have hlt_p : primeAt k < primeAt (k + 1) := primeAt_strictMono (Nat.lt_succ_self k)
        dsimp only [x]
        omega
      have hrew_x : (∏ l ∈ Finset.range L, prattSeq (u0 + l)) = ∏ l ∈ Finset.range L, (x + l) :=
        Finset.prod_congr rfl fun l hl => hconsec l (Finset.mem_range.mp hl)
      exact ⟨x, hx2, hxL_lt, (hlhs_pratt.trans hrew_x).symm.trans (hprod.trans hrhs_eq)⟩
    · -- Not all consecutive: find the first gap `i ∈ [u0, u0 + L - 1)` with `prattSeq i + 1 < prattSeq (i + 1)`!
      right
      have hex_gap : ∃ l < L - 1, prattSeq (u0 + l) + 1 < prattSeq (u0 + l + 1) := by
        by_contra hnogap
        apply hconsec
        intro l hl
        induction l with
        | zero => simp
        | succ l ih =>
          have ih' := ih (by omega)
          have hstep : prattSeq (u0 + l + 1) ≤ prattSeq (u0 + l) + 1 := by
            by_contra hgt
            exact hnogap ⟨l, by omega, by omega⟩
          have hmono : prattSeq (u0 + l) < prattSeq (u0 + (l + 1)) :=
            prattSeq_strictMono (by omega)
          have hassoc : u0 + (l + 1) = u0 + l + 1 := by omega
          rw [hassoc] at hmono ⊢
          omega
      rcases hex_gap with ⟨l0, hl0, hgap⟩
      let i := u0 + l0
      let w := prattSeq i + 1
      have hw2 : 2 ≤ w := by
        have := prattSeq_zero_eq_two
        have := prattSeq_strictMono.monotone (Nat.zero_le i)
        omega
      have hw_not_mem : w ∉ prattSet := by
        intro hw_mem
        rw [← range_prattSeq] at hw_mem
        rcases hw_mem with ⟨idx, hidx⟩
        have h1 : i < idx := by
          by_contra hle
          have := prattSeq_strictMono.monotone (show idx ≤ i by omega)
          dsimp only [w] at hidx
          omega
        have h2 : idx < i + 1 := by
          by_contra hge
          have hmono_ge := prattSeq_strictMono.monotone (show i + 1 ≤ idx by omega)
          have hi1 : prattSeq (u0 + l0 + 1) = prattSeq (i + 1) := rfl
          have hwi : w = prattSeq (u0 + l0) + 1 := rfl
          omega
        omega
      obtain ⟨t, hrej_t, hpt_lt_w, hw_lt_pt1⟩ := exists_rejected_primeGap_of_not_mem hw2 hw_not_mem
      -- Show `prattSeq i = primeAt t` and `prattSeq (i + 1) = primeAt (t + 1)`!
      have hno_interior : ∀ z : ℕ, primeAt t < z → z < primeAt (t + 1) → z ∉ prattSet := by
        intro z hz1 hz2 hz_mem
        have hz_le : z ≤ primeAt (t + 1) := le_of_lt hz2
        have hz_fin : z ∈ prattFinset (t + 1) :=
          (mem_prattSet_iff_mem_prattFinset hz_le).mp hz_mem
        rw [prattFinset_succ_of_rejected hrej_t] at hz_fin
        rcases Finset.mem_insert.mp hz_fin with rfl | hzt
        · omega
        · have := (prattFinset_subset_Icc t z hzt).2
          omega
      have hseq_i : prattSeq i = primeAt t := by
        have hi_mem : prattSeq i ∈ prattSet := range_prattSeq ▸ ⟨i, rfl⟩
        have hpt_le : primeAt t ≤ prattSeq i := by dsimp [w] at hpt_lt_w; omega
        rcases eq_or_lt_of_le hpt_le with heq | hlt
        · exact heq.symm
        · exact False.elim (hno_interior (prattSeq i) hlt (by dsimp [w] at hw_lt_pt1; omega) hi_mem)
      have hseq_i1 : prattSeq (i + 1) = primeAt (t + 1) := by
        have hi1_mem : prattSeq (i + 1) ∈ prattSet := range_prattSeq ▸ ⟨i + 1, rfl⟩
        have hpt1_mem : primeAt (t + 1) ∈ Set.range prattSeq :=
          range_prattSeq.symm ▸ prime_mem_prattSet (primeAt_prime (t + 1))
        rcases hpt1_mem with ⟨idx1, hidx1⟩
        have hi_lt_idx1 : i < idx1 := by
          by_contra hle
          have := prattSeq_strictMono.monotone (show idx1 ≤ i by omega)
          have hlt_p := primeAt_strictMono (Nat.lt_succ_self t)
          omega
        have hi1_le_pt1 : prattSeq (i + 1) ≤ primeAt (t + 1) := by
          rw [← hidx1]
          exact prattSeq_strictMono.monotone (by omega : i + 1 ≤ idx1)
        rcases eq_or_lt_of_le hi1_le_pt1 with heq | hlt
        · exact heq
        · have hgt : primeAt t < prattSeq (i + 1) := by
            rw [← hseq_i]
            exact prattSeq_strictMono (Nat.lt_succ_self i)
          exact False.elim (hno_interior (prattSeq (i + 1)) hgt hlt hi1_mem)
      have ht_lt_k : t < k := by
        have hi1_le_last : prattSeq (i + 1) ≤ prattSeq (u0 + L - 1) :=
          prattSeq_strictMono.monotone (by omega)
        have hpt1_lt_pk : primeAt (t + 1) < primeAt k := by omega
        by_contra hge
        have := primeAt_strictMono.monotone (show k ≤ t + 1 by omega)
        omega
      refine ⟨u0, t, i, by omega, by omega, hrej_t, ht_lt_k, hseq_i, hseq_i1, hv0_lt_pk, ?_⟩
      exact hlhs_pratt.symm.trans (hprod.trans hrhs_eq)

/-! ## Pratt Lemma 4.2 (`lemma_4_2_length_bounds` — Stirling-Free Explicit `rpow` Bound) -/

/-- **Pratt Lemma 4.2 (`421-Pratt.pdf`, p. 9):**
If `f : ℕ → ℕ` satisfies `l + 2 ≤ f l` for all `l < L`, `∏_{l < L} f l = ∏_{j < K} (m + j)`,
`m + K - 1 < p` (`2 ≤ p`), and `(K : ℝ) ≤ (p : ℝ) ^ (5 / 72)`, then
`L < 2 * ⌈15 * (p : ℝ) ^ (5 / 72)⌉₊`. -/
theorem lemma_4_2_length_bound {K L m p : ℕ} (hp2 : 2 ≤ p)
    (hmK : m + K - 1 < p) (hK_pos : 1 ≤ K)
    (hK_small : (K : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 72))
    {f : ℕ → ℕ} (hf : ∀ l < L, l + 2 ≤ f l)
    (hprod : (∏ l ∈ Finset.range L, f l) = ∏ j ∈ Finset.range K, (m + j)) :
    L < 2 * ⌈(15 : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 72)⌉₊ := by
  set s : ℕ := ⌈(15 : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 72)⌉₊
  by_contra hge
  have hL_ge : 2 * s ≤ L := by omega
  have hpR_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp_theta_gt1 : (1 : ℝ) < (p : ℝ) ^ ((5 : ℝ) / 72) :=
    Real.one_lt_rpow hpR_gt1 (by norm_num)
  have hsR_ge : (15 : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 72) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_pos : 1 ≤ s := by
    have h0s : (0 : ℝ) < (s : ℝ) := by linarith
    have : 0 < s := Nat.cast_pos.mp h0s
    omega
  -- Lower bound LHS by the top `s` factors `s ≤ l < 2 * s`, each `≥ s + 2 > s`: `LHS ≥ s^s`!
  have hlhs_ge : s ^ s ≤ ∏ l ∈ Finset.range L, f l := by
    have hsub : Finset.Ico s (2 * s) ⊆ Finset.range L := fun l hl =>
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 hL_ge)
    calc s ^ s = ∏ _l ∈ Finset.Ico s (2 * s), s := by
          rw [Finset.prod_const, Nat.card_Ico, show 2 * s - s = s by omega]
    _ ≤ ∏ l ∈ Finset.Ico s (2 * s), f l := by
          refine Finset.prod_le_prod fun l hl => ?_
          have hl1 := (Finset.mem_Ico.mp hl).1
          have hl2 := lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 hL_ge
          have := hf l hl2
          omega
    _ ≤ ∏ l ∈ Finset.range L, f l := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub fun l hl _ => ?_
          have := hf l (Finset.mem_range.mp hl)
          omega
  -- Upper bound RHS: `∏_{j < K} (m + j) < p^K` (since every `m + j ≤ m + K - 1 < p` and `K ≥ 1`)!
  have hrhs_lt : (∏ j ∈ Finset.range K, (m + j)) < p ^ K := by
    have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hpK : p ^ K = ∏ _j ∈ Finset.range K, p := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpK, ← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
    have hlt0 : m + 0 < p := by omega
    have hle_rest : (∏ j ∈ (Finset.range K).erase 0, (m + j)) ≤
        ∏ _j ∈ (Finset.range K).erase 0, p :=
      Finset.prod_le_prod fun j hj => by
        have hjK := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
        omega
    have hpos_rest : 0 < ∏ _j ∈ (Finset.range K).erase 0, p :=
      Finset.prod_pos fun _ _ => by omega
    calc (m + 0) * ∏ j ∈ (Finset.range K).erase 0, (m + j)
        ≤ (m + 0) * ∏ _j ∈ (Finset.range K).erase 0, p := Nat.mul_le_mul_left _ hle_rest
    _ < p * ∏ _j ∈ (Finset.range K).erase 0, p := Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest
  -- Compare in `ℝ`: `(p : ℝ)^K ≤ p^(p^(5/72)) < p^((5/72)*s) = (p^(5/72))^s < s^s`!
  have hsR_gt_pt : (p : ℝ) ^ ((5 : ℝ) / 72) < (s : ℝ) := by linarith
  have hexp_gt : (K : ℝ) < ((5 : ℝ) / 72) * (s : ℝ) := by
    calc (K : ℝ) ≤ (p : ℝ) ^ ((5 : ℝ) / 72) := hK_small
    _ < ((75 : ℝ) / 72) * (p : ℝ) ^ ((5 : ℝ) / 72) := by linarith
    _ = ((5 : ℝ) / 72) * ((15 : ℝ) * (p : ℝ) ^ ((5 : ℝ) / 72)) := by ring
    _ ≤ ((5 : ℝ) / 72) * (s : ℝ) := by linarith
  have hrpow_chain : ((p ^ K : ℕ) : ℝ) < ((s ^ s : ℕ) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (p : ℝ) K, ← Real.rpow_natCast (s : ℝ) s]
    calc (p : ℝ) ^ (K : ℝ)
        < (p : ℝ) ^ (((5 : ℝ) / 72) * (s : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt hpR_gt1 hexp_gt
    _ = ((p : ℝ) ^ ((5 : ℝ) / 72)) ^ (s : ℝ) :=
          Real.rpow_mul (by positivity) _ _
    _ ≤ (s : ℝ) ^ (s : ℝ) :=
          Real.rpow_le_rpow (by positivity) (le_of_lt hsR_gt_pt) (by positivity)
  have hnat_lt : p ^ K < s ^ s := by exact_mod_cast hrpow_chain
  omega

/-! ## Pratt Section 5a — Predecessor Multipliers (`Lemmas 5.1, 5.2, and 5.3`) -/

/-- **Pratt Lemma 5.1 (`421-Pratt.pdf`, p. 11):**
If `(p_k, p_{k+1})` has predecessor `(p_t, p_{t+1})` with witness block `∏_{j < K} (m + j)`, then
there exist integers `α, β ≥ 2` such that `α * p_t ∈ [m, m + K - 1]` and
`β * p_{t+1} ∈ [m, m + K - 1]`. -/
theorem lemma_5_1_multipliers {K L m u t i k : ℕ}
    (_hK : 1 ≤ K) (hm_gt : primeAt k < m)
    (hui : u ≤ i) (hiL : i + 1 < u + L) (htk : t < k)
    (hi_eq : prattSeq i = primeAt t) (hi1_eq : prattSeq (i + 1) = primeAt (t + 1))
    (hprod : (∏ l ∈ Finset.range L, prattSeq (u + l)) = ∏ j ∈ Finset.range K, (m + j)) :
    ∃ α β : ℕ, 2 ≤ α ∧ 2 ≤ β ∧
      m ≤ α * primeAt t ∧ α * primeAt t ≤ m + K - 1 ∧
      m ≤ β * primeAt (t + 1) ∧ β * primeAt (t + 1) ≤ m + K - 1 := by
  have hdvd_pt : primeAt t ∣ ∏ j ∈ Finset.range K, (m + j) := by
    rw [← hprod, ← hi_eq]
    have hmem : i - u ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hd := Finset.dvd_prod_of_mem (fun l => prattSeq (u + l)) hmem
    rwa [show u + (i - u) = i by omega] at hd
  have hdvd_pt1 : primeAt (t + 1) ∣ ∏ j ∈ Finset.range K, (m + j) := by
    rw [← hprod, ← hi1_eq]
    have hmem : i + 1 - u ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hd := Finset.dvd_prod_of_mem (fun l => prattSeq (u + l)) hmem
    rwa [show u + (i + 1 - u) = i + 1 by omega] at hd
  rcases (prime_dvd_finset_prod_iff _ _ (primeAt_prime t)).mp hdvd_pt with ⟨j1, hj1, ⟨α, hα⟩⟩
  rcases (prime_dvd_finset_prod_iff _ _ (primeAt_prime (t + 1))).mp hdvd_pt1 with
    ⟨j2, hj2, ⟨β, hβ⟩⟩
  rw [mul_comm] at hα hβ
  have hj1K : j1 < K := Finset.mem_range.mp hj1
  have hj2K : j2 < K := Finset.mem_range.mp hj2
  have hpt_le_pk : primeAt t < primeAt (t + 1) := primeAt_strictMono (Nat.lt_succ_self t)
  have hpt1_le_pk : primeAt (t + 1) ≤ primeAt k := primeAt_strictMono.monotone (by omega)
  have hα2 : 2 ≤ α := by
    by_contra hlt2
    have hα1 : α ≤ 1 := by omega
    have : α * primeAt t ≤ 1 * primeAt t := Nat.mul_le_mul_right _ hα1
    omega
  have hβ2 : 2 ≤ β := by
    by_contra hlt2
    have hβ1 : β ≤ 1 := by omega
    have : β * primeAt (t + 1) ≤ 1 * primeAt (t + 1) := Nat.mul_le_mul_right _ hβ1
    omega
  exact ⟨α, β, hα2, hβ2, by omega, by omega, by omega, by omega⟩

/-- **Pratt Lemma 5.2 (`421-Pratt.pdf`, p. 11):**
1. If `α ≠ β`, `m ≤ α * p_t ≤ m + K - 1`, `m ≤ β * p_{t+1} ≤ m + K - 1`, `p_k < m`, and
   `m + K - 1 < p_{k+1}`, then
   `p_t ^ 2 ≤ p_t * (p_{k+1} - p_k) + p_{k+1} * (p_{t+1} - p_t)`.
2. If in addition both `(p_k, p_{k+1})` and `(p_t, p_{t+1})` are small prime gaps, then
   `(p_t : ℝ) ≤ 2 * (p_{k+1} : ℝ) ^ (11 / 20)`. -/
theorem lemma_5_2_distinct_multipliers {k t m K α β : ℕ}
    (_hK : 1 ≤ K) (hm_gt : primeAt k < m) (hmK : m + K - 1 < primeAt (k + 1))
    (_hα2 : 2 ≤ α) (_hβ2 : 2 ≤ β) (hne : α ≠ β)
    (hα_lo : m ≤ α * primeAt t) (hα_hi : α * primeAt t ≤ m + K - 1)
    (hβ_lo : m ≤ β * primeAt (t + 1)) (hβ_hi : β * primeAt (t + 1) ≤ m + K - 1) :
    primeAt t ^ 2 ≤
      primeAt t * (primeAt (k + 1) - primeAt k) +
      primeAt (k + 1) * (primeAt (t + 1) - primeAt t) ∧
    (IsSmallPrimeGap k → IsSmallPrimeGap t →
      (primeAt t : ℝ) ≤ 2 * (primeAt (k + 1) : ℝ) ^ ((11 : ℝ) / 20)) := by
  have hpt_lt : primeAt t < primeAt (t + 1) := primeAt_strictMono (Nat.lt_succ_self t)
  have hquad : primeAt t ^ 2 ≤
      primeAt t * (primeAt (k + 1) - primeAt k) +
      primeAt (k + 1) * (primeAt (t + 1) - primeAt t) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `α < β`: `p_t < (β - α) p_t + β (p_{t+1} - p_t) = β p_{t+1} - α p_t ≤ K - 1 ≤ p_{k+1} - p_k`!
      have h1 : primeAt t ≤ β * primeAt (t + 1) - α * primeAt t := by
        have hba : 1 ≤ β - α := by omega
        have hmul : 1 * primeAt t ≤ (β - α) * primeAt t := Nat.mul_le_mul_right _ hba
        have hle_pt : β * primeAt t ≤ β * primeAt (t + 1) := Nat.mul_le_mul_left β (le_of_lt hpt_lt)
        have hsub : (β - α) * primeAt t = β * primeAt t - α * primeAt t := Nat.sub_mul β α _
        omega
      have h2 : β * primeAt (t + 1) - α * primeAt t ≤ primeAt (k + 1) - primeAt k := by omega
      calc primeAt t ^ 2 = primeAt t * primeAt t := sq _
      _ ≤ primeAt t * (primeAt (k + 1) - primeAt k) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ ≤ primeAt t * (primeAt (k + 1) - primeAt k) +
          primeAt (k + 1) * (primeAt (t + 1) - primeAt t) := Nat.le_add_right _ _
    · -- `β < α`: `(α - β) p_t + β p_t = α p_t`, so `(α - β) p_t ≤ (α p_t - β p_{t+1}) + β (p_{t+1} - p_t)`?
      --Careful with `ℕ` subtraction (`α p_t` could be `< β p_{t+1}`!): do the rearrangement without subtraction!
      -- `p_t + β * p_{t+1} ≤ (α - β) * p_t + β * p_{t+1} = α * p_t + β * (p_{t+1} - p_t)`!
      have hab : 1 ≤ α - β := by omega
      have h1 : primeAt t + β * primeAt (t + 1) ≤
          α * primeAt t + β * (primeAt (t + 1) - primeAt t) := by
        have hmul : 1 * primeAt t ≤ (α - β) * primeAt t := Nat.mul_le_mul_right _ hab
        have hdist : β * (primeAt (t + 1) - primeAt t) =
            β * primeAt (t + 1) - β * primeAt t := Nat.mul_sub_left_distrib _ _ _
        have hle_pt : β * primeAt t ≤ β * primeAt (t + 1) := Nat.mul_le_mul_left β (le_of_lt hpt_lt)
        have hadd_α : (α - β) * primeAt t + β * primeAt t = α * primeAt t := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgt)]
        omega
      -- Also `α * p_t ≤ β * p_{t+1} + (p_{k+1} - p_k)`!
      have hdiff : α * primeAt t ≤ β * primeAt (t + 1) + (primeAt (k + 1) - primeAt k) := by omega
      have hpt_le : primeAt t ≤
          (primeAt (k + 1) - primeAt k) + β * (primeAt (t + 1) - primeAt t) := by omega
      -- Multiply by `p_t`, using `(β * p_t) ≤ (α * p_t) ≤ p_{k+1}`!
      have hβpt_le : β * primeAt t ≤ primeAt (k + 1) := by
        calc β * primeAt t ≤ α * primeAt t := Nat.mul_le_mul_right _ (le_of_lt hgt)
        _ ≤ primeAt (k + 1) := by omega
      calc primeAt t ^ 2 = primeAt t * primeAt t := sq _
      _ ≤ primeAt t * ((primeAt (k + 1) - primeAt k) + β * (primeAt (t + 1) - primeAt t)) :=
          Nat.mul_le_mul_left _ hpt_le
      _ = primeAt t * (primeAt (k + 1) - primeAt k) +
          (β * primeAt t) * (primeAt (t + 1) - primeAt t) := by ring
      _ ≤ primeAt t * (primeAt (k + 1) - primeAt k) +
          primeAt (k + 1) * (primeAt (t + 1) - primeAt t) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hβpt_le) _
  refine ⟨hquad, fun hsk hst => ?_⟩
  -- Real exponent bound when both gaps are small (`5/72` and `1 / (2 - 5/72) = 72 / 139 ≤ 11 / 20`)!
  unfold IsSmallPrimeGap at hsk hst
  have hpk_le : (primeAt k : ℝ) ≤ (primeAt (k + 1) : ℝ) :=
    Nat.cast_le.mpr (le_of_lt (primeAt_strictMono (Nat.lt_succ_self k)))
  have hpk1_ge1 : (1 : ℝ) ≤ (primeAt (k + 1) : ℝ) := by
    have := two_le_primeAt (k + 1); exact_mod_cast (show 1 ≤ primeAt (k + 1) by omega)
  have hpt_ge1 : (1 : ℝ) ≤ (primeAt t : ℝ) := by
    have := two_le_primeAt t; exact_mod_cast (show 1 ≤ primeAt t by omega)
  have hpt_pos : (0 : ℝ) < (primeAt t : ℝ) := by linarith
  by_cases hcase : (primeAt t : ℝ) ≤ 2 * (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72)
  · calc (primeAt t : ℝ) ≤ 2 * (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) := hcase
    _ ≤ 2 * (primeAt (k + 1) : ℝ) ^ ((11 : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hpk1_ge1 (by norm_num)) (by norm_num)
  · have hcase' : 2 * (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) < (primeAt t : ℝ) :=
      lt_of_not_ge hcase
    have hquadR : (primeAt t : ℝ) ^ 2 ≤
        (primeAt t : ℝ) * ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) +
        (primeAt (k + 1) : ℝ) * ((primeAt (t + 1) - primeAt t : ℕ) : ℝ) := by
      exact_mod_cast hquad
    have hsk' : ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤ (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) :=
      hsk.trans (Real.rpow_le_rpow (by positivity) hpk_le (by norm_num))
    have hhalf : (1 / 2 : ℝ) * (primeAt t : ℝ) ^ 2 ≤
        (primeAt (k + 1) : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) := by
      have h1 : (primeAt t : ℝ) * ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) ≤
          (primeAt t : ℝ) * (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) :=
        mul_le_mul_of_nonneg_left hsk' hpt_pos.le
      have h2 : (primeAt (k + 1) : ℝ) * ((primeAt (t + 1) - primeAt t : ℕ) : ℝ) ≤
          (primeAt (k + 1) : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) :=
        mul_le_mul_of_nonneg_left hst (by positivity)
      have h3 : (primeAt t : ℝ) * (primeAt (k + 1) : ℝ) ^ ((5 : ℝ) / 72) ≤
          (1 / 2 : ℝ) * (primeAt t : ℝ) ^ 2 := by nlinarith
      nlinarith
    -- Divide by `(1 / 2) * p_t^{5/72}` to get `p_t^{139/72} ≤ 2 * p_{k+1}`!
    have hrpow_div : (primeAt t : ℝ) ^ ((139 : ℝ) / 72) ≤ 2 * (primeAt (k + 1) : ℝ) := by
      have hsplit : (primeAt t : ℝ) ^ 2 =
          (primeAt t : ℝ) ^ ((139 : ℝ) / 72) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) := by
        rw [← Real.rpow_add hpt_pos]
        norm_num
      rw [hsplit] at hhalf
      have hpt5_pos : 0 < (primeAt t : ℝ) ^ ((5 : ℝ) / 72) := Real.rpow_pos_of_pos hpt_pos _
      nlinarith
    -- Raise both sides to `72 / 139`, noting `2^{72/139} ≤ 2^1 = 2` and `72/139 ≤ 11/20`!
    calc (primeAt t : ℝ)
        = ((primeAt t : ℝ) ^ ((139 : ℝ) / 72)) ^ ((72 : ℝ) / 139) := by
          rw [← Real.rpow_mul hpt_pos.le]; norm_num
    _ ≤ (2 * (primeAt (k + 1) : ℝ)) ^ ((72 : ℝ) / 139) :=
          Real.rpow_le_rpow (by positivity) hrpow_div (by norm_num)
    _ = (2 : ℝ) ^ ((72 : ℝ) / 139) * ((primeAt (k + 1) : ℝ) ^ ((72 : ℝ) / 139)) :=
          Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 * (primeAt (k + 1) : ℝ) ^ ((11 : ℝ) / 20) := by
          have h2le : (2 : ℝ) ^ ((72 : ℝ) / 139) ≤ 2 := by
            calc (2 : ℝ) ^ ((72 : ℝ) / 139) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
          have hple : (primeAt (k + 1) : ℝ) ^ ((72 : ℝ) / 139) ≤
              (primeAt (k + 1) : ℝ) ^ ((11 : ℝ) / 20) :=
            Real.rpow_le_rpow_of_exponent_le hpk1_ge1 (by norm_num)
          exact mul_le_mul h2le hple (by positivity) (by norm_num)

/-- **Pratt Lemma 5.3 (`421-Pratt.pdf`, p. 12):**
If `(p_k, p_{k+1})` is small (`IsSmallPrimeGap k`) and its predecessor `(p_t, p_{t+1})` is large
(`¬ IsSmallPrimeGap t`), then the multipliers `α, β ≥ 2` from Lemma 5.1 are distinct (`α ≠ β`). -/
theorem lemma_5_3_small_large_distinct_multipliers {k t m K α β : ℕ}
    (hm_gt : primeAt k < m) (hmK : m + K - 1 < primeAt (k + 1))
    (hα2 : 2 ≤ α)
    (hα_lo : m ≤ α * primeAt t) (_hα_hi : α * primeAt t ≤ m + K - 1)
    (_hβ_lo : m ≤ β * primeAt (t + 1)) (hβ_hi : β * primeAt (t + 1) ≤ m + K - 1)
    (hsk : IsSmallPrimeGap k) (hlt : ¬ IsSmallPrimeGap t) :
    α ≠ β := by
  rintro rfl
  unfold IsSmallPrimeGap at hsk hlt
  have hlt' : (primeAt t : ℝ) ^ ((5 : ℝ) / 72) < ((primeAt (t + 1) - primeAt t : ℕ) : ℝ) :=
    lt_of_not_ge hlt
  -- `p_{k+1} - p_k ≥ α * (p_{t+1} - p_t)` since `p_k < m ≤ α p_t < α p_{t+1} ≤ m + K - 1 < p_{k+1}`!
  have hgap_nat : α * (primeAt (t + 1) - primeAt t) ≤ primeAt (k + 1) - primeAt k := by
    have hpt_lt : primeAt t < primeAt (t + 1) := primeAt_strictMono (Nat.lt_succ_self t)
    have hdist : α * (primeAt (t + 1) - primeAt t) = α * primeAt (t + 1) - α * primeAt t :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  have hgapR : (α : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) <
      ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by
    have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (α : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72)
        < (α : ℝ) * ((primeAt (t + 1) - primeAt t : ℕ) : ℝ) := mul_lt_mul_of_pos_left hlt' hα_pos
    _ ≤ ((primeAt (k + 1) - primeAt k : ℕ) : ℝ) := by exact_mod_cast hgap_nat
  -- On the other hand `p_k < α * p_t`, so `p_k^{5/72} < α^{5/72} * p_t^{5/72} ≤ α * p_t^{5/72}`!
  have hpk_lt : (primeAt k : ℝ) < (α : ℝ) * (primeAt t : ℝ) := by
    exact_mod_cast (show primeAt k < α * primeAt t by omega)
  have hα_ge1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (show 1 ≤ α by omega)
  have hpt_pos : (0 : ℝ) < (primeAt t : ℝ) := Nat.cast_pos.mpr (by have := two_le_primeAt t; omega)
  have hpk_rpow : (primeAt k : ℝ) ^ ((5 : ℝ) / 72) ≤
      (α : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) := by
    calc (primeAt k : ℝ) ^ ((5 : ℝ) / 72)
        ≤ ((α : ℝ) * (primeAt t : ℝ)) ^ ((5 : ℝ) / 72) :=
          Real.rpow_le_rpow (by positivity) (le_of_lt hpk_lt) (by norm_num)
    _ = (α : ℝ) ^ ((5 : ℝ) / 72) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) :=
          Real.mul_rpow (by positivity) hpt_pos.le
    _ ≤ (α : ℝ) ^ (1 : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hα_ge1 (by norm_num))
            (by positivity)
    _ = (α : ℝ) * (primeAt t : ℝ) ^ ((5 : ℝ) / 72) := by rw [Real.rpow_one]
  linarith

end Erdos421Proofs
