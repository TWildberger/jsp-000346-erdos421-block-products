/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Bertrand
public import Erdos421Proofs.Basic

/-!
# Pratt's Greedy Prime-Interval Construction and Proposition 2.1 (`421-Pratt.pdf`, Section 2)

Formalizes Section 2 of Kyle Pratt's *A "Digested" Proof of Erdős Problem #421*:
1. `primeAt k = Nat.nth Nat.Prime k` (`p₀ = 2, p₁ = 3, p₂ = 5, ...`) and Bertrand's postulate gap
   bound `primeAt (k + 1) < 2 * primeAt k`.
2. `IsProductDistinctFinset B`: distinct nonempty consecutive blocks of `B` (listed in increasing
   order via `enumFinset B`) have distinct products.
3. Greedy prime-interval finite approximations `prattFinset k` (`𝒜_{p_k}`), infinite union
   `prattSet` (`𝒜 = ⋃_k 𝒜_{p_k}`), ordered enumeration `prattSeq : ℕ → ℕ`, and rejected-gap
   predicate `IsRejectedPrimeGap k`.
4. **Pratt Proposition 2.1 (`prattFinset_isProductDistinct`):** Every `prattFinset k` is
   product-distinct, and consequently `prattSeq` is strictly increasing, begins at `prattSeq 0 = 2`,
   contains every prime, and has pairwise distinct consecutive-block products unconditionally.
5. **Complement Decomposition (`compl_Icc_prattSet_ncard_le`):**
   `|(Set.Icc 1 N \ prattSet)| ≤ 1 + ∑_{p_k ≤ N, (p_k, p_{k+1}) rejected} (p_{k+1} - p_k)`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos421Proofs

/-- The `k`-th prime number (`primeAt 0 = 2`, `primeAt 1 = 3`, ...). -/
noncomputable def primeAt (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime k

lemma infinite_setOf_prime : {p : ℕ | p.Prime}.Infinite :=
  Nat.infinite_setOfPred_prime

lemma primeAt_prime (k : ℕ) : (primeAt k).Prime :=
  Nat.nth_mem_of_infinite infinite_setOf_prime k

lemma primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono infinite_setOf_prime

lemma primeAt_zero : primeAt 0 = 2 :=
  Nat.nth_prime_zero_eq_two

lemma two_le_primeAt (k : ℕ) : 2 ≤ primeAt k :=
  (primeAt_prime k).two_le

lemma add_two_le_primeAt (k : ℕ) : k + 2 ≤ primeAt k := by
  induction k with
  | zero => simp [primeAt_zero]
  | succ k ih =>
    have hlt : primeAt k < primeAt (k + 1) := primeAt_strictMono (Nat.lt_succ_self k)
    omega

/-- No prime lies strictly between `primeAt k` and `primeAt (k + 1)`. -/
lemma not_prime_of_gt_primeAt_of_lt_succ {k n : ℕ}
    (h1 : primeAt k < n) (h2 : n < primeAt (k + 1)) : ¬ n.Prime := by
  intro hnp
  have hc : Nat.count Nat.Prime n ≤ k := by
    by_contra hgt
    have hk1 : k + 1 ≤ Nat.count Nat.Prime n := by omega
    have hle : primeAt (k + 1) ≤ primeAt (Nat.count Nat.Prime n) :=
      primeAt_strictMono.monotone hk1
    have heq : primeAt (Nat.count Nat.Prime n) = n :=
      Nat.nth_count hnp
    omega
  have hge : k + 1 ≤ Nat.count Nat.Prime n := by
    have hcnt : Nat.count Nat.Prime (primeAt k) = k :=
      Nat.count_nth_of_infinite infinite_setOf_prime k
    have hlt_cnt : Nat.count Nat.Prime (primeAt k) < Nat.count Nat.Prime n :=
      Nat.count_strict_mono (primeAt_prime k) h1
    omega
  omega

/-- Every prime `p` equals `primeAt k` for `k = Nat.count Nat.Prime p`. -/
lemma exists_primeAt_eq {p : ℕ} (hp : p.Prime) : ∃ k : ℕ, primeAt k = p :=
  ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩

/-- Every integer `n ≥ 2` lies in `[primeAt k, primeAt (k + 1))` for some prime index `k`. -/
lemma exists_primeAt_le_and_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, primeAt k ≤ n ∧ n < primeAt (k + 1) := by
  have hex : ∃ m : ℕ, n < primeAt m := ⟨n, by have := add_two_le_primeAt n; omega⟩
  classical
  let m := Nat.find hex
  have hm_spec : n < primeAt m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, primeAt_zero] at hm_spec
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hgt
    have hlt : n < primeAt (m - 1) := by omega
    exact Nat.find_min hex (by omega : m - 1 < m) hlt
  · simpa [Nat.sub_add_cancel hm_pos] using hm_spec

/-- **Bertrand's Postulate for consecutive primes:** `primeAt (k + 1) < 2 * primeAt k`. -/
lemma primeAt_succ_lt_two_mul (k : ℕ) : primeAt (k + 1) < 2 * primeAt k := by
  have hk2 : 2 ≤ primeAt k := two_le_primeAt k
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (primeAt k) (by omega)
  obtain ⟨m, rfl⟩ := exists_primeAt_eq hp
  have hkm : k < m := by
    by_contra hnot
    have hmk : m ≤ k := by omega
    have := primeAt_strictMono.monotone hmk
    omega
  have hk1m : k + 1 ≤ m := by omega
  have hle1 : primeAt (k + 1) ≤ primeAt m := primeAt_strictMono.monotone hk1m
  have hne : primeAt m ≠ 2 * primeAt k := by
    intro heq
    have hp2 : (2 * primeAt k).Prime := heq ▸ primeAt_prime m
    have hdvd : primeAt k ∣ 2 * primeAt k := dvd_mul_left _ _
    rcases (Nat.dvd_prime hp2).mp hdvd with h1 | h2
    · omega
    · omega
  omega

/-- Euclid's lemma on finite products for `Nat.Prime`. -/
lemma prime_dvd_finset_prod_iff {α : Type*} (s : Finset α) (f : α → ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ x ∈ s, f x) ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hd
    have := Nat.le_of_dvd Nat.one_pos hd
    have := hp.two_le
    omega
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (hda | ⟨x, hxs, hdx⟩)
      · exact ⟨a, Finset.mem_insert_self a s, hda⟩
      · exact ⟨x, Finset.mem_insert_of_mem hxs, hdx⟩
    · rintro ⟨x, hx, hdx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Or.inl hdx
      · exact Or.inr ⟨x, hxs, hdx⟩

/-! ## Ordered Enumeration of Finite Sets & Product-Distinctness (`Definition 1.2`) -/

/-- `0`-indexed increasing enumeration of `B : Finset ℕ` (returning `0` out of bounds). -/
noncomputable def enumFinset (B : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < B.card then B.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma enumFinset_mem (B : Finset ℕ) {i : ℕ} (hi : i < B.card) :
    enumFinset B i ∈ B := by
  simp only [enumFinset, hi, ↓reduceDIte]
  exact B.orderEmbOfFin_mem rfl ⟨i, hi⟩

lemma enumFinset_strictMonoOn (B : Finset ℕ) :
    ∀ {i j : ℕ}, i < j → j < B.card → enumFinset B i < enumFinset B j := by
  intro i j hij hj
  have hi : i < B.card := lt_trans hij hj
  simp only [enumFinset, hi, hj, ↓reduceDIte]
  exact (B.orderEmbOfFin rfl).strictMono hij

lemma enumFinset_monoOn (B : Finset ℕ) :
    ∀ {i j : ℕ}, i ≤ j → j < B.card → enumFinset B i ≤ enumFinset B j := by
  intro i j hij hj
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (enumFinset_strictMonoOn B hlt hj)

lemma mem_iff_exists_enumFinset (B : Finset ℕ) (x : ℕ) :
    x ∈ B ↔ ∃ i < B.card, enumFinset B i = x := by
  constructor
  · intro hx
    have hx' : x ∈ Set.range (B.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    rcases hx' with ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, hi, by simp only [enumFinset, hi, ↓reduceDIte]⟩
  · rintro ⟨i, hi, rfl⟩
    exact enumFinset_mem B hi

/-- Initial-segment stability of `enumFinset`: if `A ⊆ B` and every element of `B \ A` exceeds
every element of `A`, then `enumFinset B` agrees with `enumFinset A` on `i < A.card`. -/
lemma enumFinset_eq_of_initial_segment {A B : Finset ℕ} (hsub : A ⊆ B)
    (hinit : ∀ a ∈ A, ∀ b ∈ B, b ∉ A → a < b) :
    ∀ i < A.card, enumFinset B i = enumFinset A i := by
  have hcard : A.card ≤ B.card := Finset.card_le_card hsub
  have hg_mem : ∀ j : Fin A.card, B.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 hcard⟩ ∈ A := by
    intro j
    by_contra hnotA
    have hmemB : B.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 hcard⟩ ∈ B :=
      B.orderEmbOfFin_mem rfl _
    have hA_sub : A ⊆ (Finset.univ.filter fun k : Fin B.card => k.1 < j.1).image
        (fun k => B.orderEmbOfFin rfl k) := by
      intro a ha
      have haB : a ∈ B := hsub ha
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin B rfl] at haB
      rcases haB with ⟨k, rfl⟩
      have hlt : B.orderEmbOfFin rfl k < B.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 hcard⟩ :=
        hinit _ ha _ hmemB hnotA
      have hk_lt : k.1 < j.1 := by
        by_contra hge
        have hjk : (⟨j.1, lt_of_lt_of_le j.2 hcard⟩ : Fin B.card) ≤ k :=
          Fin.mk_le_mk.mpr (by omega)
        have := (B.orderEmbOfFin rfl).monotone hjk
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
    have hcardA := Finset.card_le_card hA_sub
    have himg : ((Finset.univ.filter fun k : Fin B.card => k.1 < j.1).image
        (fun k => B.orderEmbOfFin rfl k)).card ≤ j.1 := by
      calc ((Finset.univ.filter fun k : Fin B.card => k.1 < j.1).image _).card
          ≤ (Finset.univ.filter fun k : Fin B.card => k.1 < j.1).card := Finset.card_image_le
      _ ≤ (Finset.range j.1).card := by
        refine Finset.card_le_card_of_injOn (fun k : Fin B.card => k.1) ?_ ?_
        · intro k hk
          have hk' : k ∈ Finset.univ.filter (fun k : Fin B.card => k.1 < j.1) := hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          exact Finset.mem_range.mpr hk'
        · intro k1 _ k2 _ heq
          exact Fin.ext heq
      _ = j.1 := Finset.card_range j.1
    have hjlt := j.2
    omega
  have huniq := Finset.orderEmbOfFin_unique (s := A) (h := rfl)
    (f := fun j : Fin A.card => B.orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 hcard⟩)
    hg_mem
    (fun j1 j2 hlt => (B.orderEmbOfFin rfl).strictMono hlt)
  intro i hi
  have hiB : i < B.card := lt_of_lt_of_le hi hcard
  simp only [enumFinset, hi, hiB, ↓reduceDIte]
  exact congrFun huniq ⟨i, hi⟩

/-- **Pratt Definition 1.2 (Finite Set Product-Distinctness):**
A finite subset `B ⊆ ℕ` is product-distinct if distinct nonempty consecutive blocks of `B`
(listed in strictly increasing order) have distinct products. -/
def IsProductDistinctFinset (B : Finset ℕ) : Prop :=
  ∀ ⦃u v u' v' : ℕ⦄,
    u ≤ v → v < B.card → u' ≤ v' → v' < B.card →
    (∏ i ∈ Finset.Icc u v, enumFinset B i) = (∏ j ∈ Finset.Icc u' v', enumFinset B j) →
    u = u' ∧ v = v'

lemma two_le_prod_Icc_of_two_le {f : ℕ → ℕ} {u v : ℕ} (huv : u ≤ v)
    (h2 : ∀ i ∈ Finset.Icc u v, 2 ≤ f i) :
    2 ≤ ∏ i ∈ Finset.Icc u v, f i := by
  have hu_mem : u ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨le_rfl, huv⟩
  rw [← Finset.mul_prod_erase (Finset.Icc u v) f hu_mem]
  have hpos : 1 ≤ ∏ i ∈ (Finset.Icc u v).erase u, f i := by
    refine Finset.one_le_prod fun i hi => ?_
    have := h2 i (Finset.mem_of_mem_erase hi)
    omega
  have hu2 := h2 u hu_mem
  calc 2 = 2 * 1 := by omega
  _ ≤ f u * ∏ i ∈ (Finset.Icc u v).erase u, f i := Nat.mul_le_mul hu2 hpos

/-- Adjoining a prime `p` strictly greater than every element of a product-distinct `A ⊆ [2, p - 1]`
preserves product-distinctness (**core step of Pratt Proposition 2.1**). -/
theorem isProductDistinctFinset_insert_prime {A : Finset ℕ} {p : ℕ}
    (hA : IsProductDistinctFinset A) (hp : p.Prime)
    (hA_two : ∀ a ∈ A, 2 ≤ a) (hA_lt : ∀ a ∈ A, a < p) :
    IsProductDistinctFinset (insert p A) := by
  have hp_not_mem : p ∉ A := fun hm => Nat.lt_irrefl p (hA_lt p hm)
  have hsub : A ⊆ insert p A := Finset.subset_insert p A
  have hcardB : (insert p A).card = A.card + 1 := Finset.card_insert_of_notMem hp_not_mem
  have hinit : ∀ a ∈ A, ∀ b ∈ insert p A, b ∉ A → a < b := by
    intro a ha b hb hbnot
    rcases Finset.mem_insert.mp hb with rfl | hbA
    · exact hA_lt a ha
    · exact False.elim (hbnot hbA)
  have henum_lt : ∀ i < A.card, enumFinset (insert p A) i = enumFinset A i :=
    enumFinset_eq_of_initial_segment hsub hinit
  have henum_last : enumFinset (insert p A) A.card = p := by
    have hlast_lt : A.card < (insert p A).card := by omega
    have hmem : enumFinset (insert p A) A.card ∈ insert p A := enumFinset_mem (insert p A) hlast_lt
    rcases Finset.mem_insert.mp hmem with h_eq | hmemA
    · exact h_eq
    · rcases (mem_iff_exists_enumFinset A _).mp hmemA with ⟨i, hi, hi_eq⟩
      rw [← henum_lt i hi] at hi_eq
      have hlt := enumFinset_strictMonoOn (insert p A) hi hlast_lt
      omega
  have hp_not_dvd_prefix : ∀ {a b : ℕ}, b < A.card →
      ¬ (p ∣ ∏ i ∈ Finset.Icc a b, enumFinset (insert p A) i) := by
    intro a b hb hdvd
    rcases (prime_dvd_finset_prod_iff _ _ hp).mp hdvd with ⟨i, hi, hidvd⟩
    have hi_lt : i < A.card := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hb
    rw [henum_lt i hi_lt] at hidvd
    have hiA : enumFinset A i ∈ A := enumFinset_mem A hi_lt
    have hpos : 0 < enumFinset A i := by have := hA_two _ hiA; omega
    have hle := Nat.le_of_dvd hpos hidvd
    have hlt := hA_lt _ hiA
    omega
  intro u v u' v' huv hv hu'v' hv' hprod
  by_cases hv_last : v = A.card
  · subst hv_last
    have hp_dvd_lhs : p ∣ ∏ i ∈ Finset.Icc u A.card, enumFinset (insert p A) i := by
      have hv_mem : A.card ∈ Finset.Icc u A.card := Finset.mem_Icc.mpr ⟨huv, le_rfl⟩
      have hd := Finset.dvd_prod_of_mem (fun i => enumFinset (insert p A) i) hv_mem
      rwa [henum_last] at hd
    have hp_dvd_rhs : p ∣ ∏ j ∈ Finset.Icc u' v', enumFinset (insert p A) j :=
      hprod ▸ hp_dvd_lhs
    have hv'_last : v' = A.card := by
      by_contra hne
      have hv'_lt : v' < A.card := by omega
      exact hp_not_dvd_prefix hv'_lt hp_dvd_rhs
    subst hv'_last
    have split_ico : ∀ {a : ℕ}, a ≤ A.card →
        (∏ i ∈ Finset.Icc a A.card, enumFinset (insert p A) i) =
          p * (∏ i ∈ Finset.Ico a A.card, enumFinset (insert p A) i) := by
      intro a ha
      have hset : Finset.Icc a A.card = insert A.card (Finset.Ico a A.card) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hset, Finset.prod_insert (by simp), henum_last]
    rw [split_ico huv, split_ico hu'v'] at hprod
    have hprod_cancel : (∏ i ∈ Finset.Ico u A.card, enumFinset (insert p A) i) =
        (∏ j ∈ Finset.Ico u' A.card, enumFinset (insert p A) j) :=
      Nat.eq_of_mul_eq_mul_left hp.pos hprod
    by_cases hu_eq : u = A.card
    · by_cases hu'_eq : u' = A.card
      · exact ⟨by omega, by omega⟩
      · have hu'_lt : u' < A.card := by omega
        rw [hu_eq, Finset.Ico_self, Finset.prod_empty] at hprod_cancel
        have hico : Finset.Ico u' A.card = Finset.Icc u' (A.card - 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hico] at hprod_cancel
        have h2le : 2 ≤ ∏ j ∈ Finset.Icc u' (A.card - 1), enumFinset (insert p A) j := by
          refine two_le_prod_Icc_of_two_le (by omega) fun j hj => ?_
          have hj_lt : j < A.card := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [henum_lt j hj_lt]
          exact hA_two _ (enumFinset_mem A hj_lt)
        omega
    · by_cases hu'_eq : u' = A.card
      · have hu_lt : u < A.card := by omega
        rw [hu'_eq, Finset.Ico_self, Finset.prod_empty] at hprod_cancel
        have hico : Finset.Ico u A.card = Finset.Icc u (A.card - 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hico] at hprod_cancel
        have h2le : 2 ≤ ∏ i ∈ Finset.Icc u (A.card - 1), enumFinset (insert p A) i := by
          refine two_le_prod_Icc_of_two_le (by omega) fun i hi => ?_
          have hi_lt : i < A.card := by have := (Finset.mem_Icc.mp hi).2; omega
          rw [henum_lt i hi_lt]
          exact hA_two _ (enumFinset_mem A hi_lt)
        omega
      · have hu_lt : u < A.card := by omega
        have hu'_lt : u' < A.card := by omega
        have hico1 : Finset.Ico u A.card = Finset.Icc u (A.card - 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        have hico2 : Finset.Ico u' A.card = Finset.Icc u' (A.card - 1) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hico1, hico2] at hprod_cancel
        have hrew1 : (∏ i ∈ Finset.Icc u (A.card - 1), enumFinset (insert p A) i) =
            (∏ i ∈ Finset.Icc u (A.card - 1), enumFinset A i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          exact henum_lt i (by have := (Finset.mem_Icc.mp hi).2; omega)
        have hrew2 : (∏ j ∈ Finset.Icc u' (A.card - 1), enumFinset (insert p A) j) =
            (∏ j ∈ Finset.Icc u' (A.card - 1), enumFinset A j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          exact henum_lt j (by have := (Finset.mem_Icc.mp hj).2; omega)
        rw [hrew1, hrew2] at hprod_cancel
        have hIH := hA (by omega : u ≤ A.card - 1) (by omega : A.card - 1 < A.card)
          (by omega : u' ≤ A.card - 1) (by omega : A.card - 1 < A.card) hprod_cancel
        exact ⟨hIH.1, by omega⟩
  · have hv_lt : v < A.card := by omega
    by_cases hv'_last : v' = A.card
    · subst hv'_last
      have hp_dvd_rhs : p ∣ ∏ j ∈ Finset.Icc u' A.card, enumFinset (insert p A) j := by
        have hv'_mem : A.card ∈ Finset.Icc u' A.card := Finset.mem_Icc.mpr ⟨hu'v', le_rfl⟩
        have hd := Finset.dvd_prod_of_mem (fun j => enumFinset (insert p A) j) hv'_mem
        rwa [henum_last] at hd
      exact False.elim (hp_not_dvd_prefix hv_lt (hprod.symm ▸ hp_dvd_rhs))
    · have hv'_lt : v' < A.card := by omega
      have hrew1 : (∏ i ∈ Finset.Icc u v, enumFinset (insert p A) i) =
          (∏ i ∈ Finset.Icc u v, enumFinset A i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        exact henum_lt i (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hv_lt)
      have hrew2 : (∏ j ∈ Finset.Icc u' v', enumFinset (insert p A) j) =
          (∏ j ∈ Finset.Icc u' v', enumFinset A j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        exact henum_lt j (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hv'_lt)
      rw [hrew1, hrew2] at hprod
      exact hA huv hv_lt hu'v' hv'_lt hprod

/-! ## Pratt's Greedy Prime-Interval Sequence (`𝒜_{p_k}`, `𝒜`, `prattSeq`) -/

/-- Greedy finite sets `𝒜_{p_k}` (`k = 0` corresponds to `p_0 = 2`, `𝒜_2 = {2}`), following
equation `(2.1)` of `421-Pratt.pdf`. -/
noncomputable def prattFinset : ℕ → Finset ℕ
  | 0 => {2}
  | k + 1 =>
    by
      classical
      let cand := prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1))
      exact if IsProductDistinctFinset cand then cand else insert (primeAt (k + 1)) (prattFinset k)

/-- The prime gap `(primeAt k, primeAt (k + 1))` is rejected iff adjoining the full block
`(primeAt k, primeAt (k + 1)]` destroys product-distinctness. -/
def IsRejectedPrimeGap (k : ℕ) : Prop :=
  ¬ IsProductDistinctFinset (prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1)))

lemma prattFinset_succ_of_not_rejected {k : ℕ} (h : ¬ IsRejectedPrimeGap k) :
    prattFinset (k + 1) = prattFinset k ∪ Finset.Ioc (primeAt k) (primeAt (k + 1)) := by
  classical
  rw [IsRejectedPrimeGap, not_not] at h
  simp [prattFinset, h]

lemma prattFinset_succ_of_rejected {k : ℕ} (h : IsRejectedPrimeGap k) :
    prattFinset (k + 1) = insert (primeAt (k + 1)) (prattFinset k) := by
  classical
  rw [IsRejectedPrimeGap] at h
  simp [prattFinset, h]

lemma prattFinset_subset_Icc (k : ℕ) :
    ∀ a ∈ prattFinset k, 2 ≤ a ∧ a ≤ primeAt k := by
  induction k with
  | zero =>
    intro a ha
    simp only [prattFinset, Finset.mem_singleton] at ha
    subst ha
    simp [primeAt_zero]
  | succ k ih =>
    intro a ha
    have hlt_p : primeAt k < primeAt (k + 1) := primeAt_strictMono (Nat.lt_succ_self k)
    by_cases hrej : IsRejectedPrimeGap k
    · rw [prattFinset_succ_of_rejected hrej] at ha
      rcases Finset.mem_insert.mp ha with rfl | hak
      · exact ⟨two_le_primeAt (k + 1), le_rfl⟩
      · exact ⟨(ih a hak).1, le_trans (ih a hak).2 (le_of_lt hlt_p)⟩
    · rw [prattFinset_succ_of_not_rejected hrej] at ha
      rcases Finset.mem_union.mp ha with hak | haIoc
      · exact ⟨(ih a hak).1, le_trans (ih a hak).2 (le_of_lt hlt_p)⟩
      · simp only [Finset.mem_Ioc] at haIoc
        have h2 := two_le_primeAt k
        exact ⟨by omega, haIoc.2⟩

lemma primeAt_mem_prattFinset (k : ℕ) : primeAt k ∈ prattFinset k := by
  cases k with
  | zero => simp [prattFinset, primeAt_zero]
  | succ k =>
    by_cases hrej : IsRejectedPrimeGap k
    · rw [prattFinset_succ_of_rejected hrej]
      exact Finset.mem_insert_self _ _
    · rw [prattFinset_succ_of_not_rejected hrej]
      refine Finset.mem_union_right _ ?_
      simp [primeAt_strictMono (Nat.lt_succ_self k)]

lemma prattFinset_subset_succ (k : ℕ) : prattFinset k ⊆ prattFinset (k + 1) := by
  by_cases hrej : IsRejectedPrimeGap k
  · rw [prattFinset_succ_of_rejected hrej]
    exact Finset.subset_insert _ _
  · rw [prattFinset_succ_of_not_rejected hrej]
    exact Finset.subset_union_left

lemma prattFinset_mono {k m : ℕ} (hkm : k ≤ m) : prattFinset k ⊆ prattFinset m := by
  induction hkm with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact ih.trans (prattFinset_subset_succ m)

lemma prattFinset_initial_segment_succ (k : ℕ) :
    ∀ a ∈ prattFinset k, ∀ b ∈ prattFinset (k + 1), b ∉ prattFinset k → a < b := by
  intro a ha b hb hbnot
  have ha_le : a ≤ primeAt k := (prattFinset_subset_Icc k a ha).2
  by_cases hrej : IsRejectedPrimeGap k
  · rw [prattFinset_succ_of_rejected hrej] at hb
    rcases Finset.mem_insert.mp hb with rfl | hbk
    · exact lt_of_le_of_lt ha_le (primeAt_strictMono (Nat.lt_succ_self k))
    · exact False.elim (hbnot hbk)
  · rw [prattFinset_succ_of_not_rejected hrej] at hb
    rcases Finset.mem_union.mp hb with hbk | hbIoc
    · exact False.elim (hbnot hbk)
    · exact lt_of_le_of_lt ha_le (Finset.mem_Ioc.mp hbIoc).1

lemma prattFinset_initial_segment {k m : ℕ} (hkm : k ≤ m) :
    ∀ a ∈ prattFinset k, ∀ b ∈ prattFinset m, b ∉ prattFinset k → a < b := by
  induction hkm with
  | refl =>
    intro a _ b hb hbnot
    exact False.elim (hbnot hb)
  | @step m hkm' ih =>
    intro a ha b hb hbnot
    by_cases hbm : b ∈ prattFinset m
    · exact ih a ha b hbm hbnot
    · exact prattFinset_initial_segment_succ m a (prattFinset_mono hkm' ha) b hb hbm

lemma prattFinset_eq_inter_Icc {k m : ℕ} (hkm : k ≤ m) :
    prattFinset k = (prattFinset m).filter (· ≤ primeAt k) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · intro hx
    exact ⟨prattFinset_mono hkm hx, (prattFinset_subset_Icc k x hx).2⟩
  · rintro ⟨hxm, hxle⟩
    by_contra hxnot
    have hpk : primeAt k ∈ prattFinset k := primeAt_mem_prattFinset k
    have hlt := prattFinset_initial_segment hkm (primeAt k) hpk x hxm hxnot
    omega

/-- **Pratt Proposition 2.1 (`421-Pratt.pdf`, Section 2):**
For every `k : ℕ`, `prattFinset k` (`𝒜_{p_k}`) is product-distinct. -/
theorem prattFinset_isProductDistinct (k : ℕ) : IsProductDistinctFinset (prattFinset k) := by
  induction k with
  | zero =>
    intro u v u' v' huv hv hu'v' hv' _
    have hcard : (prattFinset 0).card = 1 := by simp [prattFinset]
    omega
  | succ k ih =>
    by_cases hrej : IsRejectedPrimeGap k
    · rw [prattFinset_succ_of_rejected hrej]
      refine isProductDistinctFinset_insert_prime ih (primeAt_prime (k + 1)) ?_ ?_
      · intro a ha
        exact (prattFinset_subset_Icc k a ha).1
      · intro a ha
        exact lt_of_le_of_lt (prattFinset_subset_Icc k a ha).2
          (primeAt_strictMono (Nat.lt_succ_self k))
    · rw [prattFinset_succ_of_not_rejected hrej]
      rw [IsRejectedPrimeGap, not_not] at hrej
      exact hrej

/-- Pratt's infinite product-distinct subset `𝒜 = ⋃_k 𝒜_{p_k} ⊆ ℕ`. -/
noncomputable def prattSet : Set ℕ :=
  ⋃ k : ℕ, (prattFinset k : Set ℕ)

/-- Increasing enumeration `0 ↦ a₀ < a₁ < a₂ < ...` of `prattSet`. -/
noncomputable def prattSeq : ℕ → ℕ :=
  Nat.nth (· ∈ prattSet)

lemma prime_mem_prattSet {p : ℕ} (hp : p.Prime) : p ∈ prattSet := by
  obtain ⟨k, rfl⟩ := exists_primeAt_eq hp
  exact Set.mem_iUnion.mpr ⟨k, primeAt_mem_prattFinset k⟩

lemma prattSet_infinite : prattSet.Infinite :=
  infinite_setOf_prime.mono fun _ hp => prime_mem_prattSet hp

lemma two_le_of_mem_prattSet {x : ℕ} (hx : x ∈ prattSet) : 2 ≤ x := by
  rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
  exact (prattFinset_subset_Icc k x hxk).1

lemma mem_prattSet_iff_mem_prattFinset {x k : ℕ} (hx : x ≤ primeAt k) :
    x ∈ prattSet ↔ x ∈ prattFinset k := by
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨m, hxm⟩
    by_cases hmk : m ≤ k
    · exact prattFinset_mono hmk hxm
    · have hkm : k ≤ m := by omega
      rw [prattFinset_eq_inter_Icc hkm]
      exact Finset.mem_filter.mpr ⟨hxm, hx⟩
  · intro hxk
    exact Set.mem_iUnion.mpr ⟨k, hxk⟩

lemma prattSeq_strictMono : StrictMono prattSeq :=
  Nat.nth_strictMono prattSet_infinite

lemma range_prattSeq : Set.range prattSeq = prattSet :=
  Nat.range_nth_of_infinite prattSet_infinite

lemma prattSeq_zero_eq_two : prattSeq 0 = 2 := by
  have h2mem : (2 : ℕ) ∈ prattSet := prime_mem_prattSet Nat.prime_two
  have h0mem : prattSeq 0 ∈ prattSet := Nat.nth_mem_of_infinite prattSet_infinite 0
  have h2le : 2 ≤ prattSeq 0 := two_le_of_mem_prattSet h0mem
  have hle2 : prattSeq 0 ≤ 2 := by
    obtain ⟨i, hi⟩ := range_prattSeq ▸ h2mem
    calc prattSeq 0 ≤ prattSeq i := prattSeq_strictMono.monotone (Nat.zero_le i)
    _ = 2 := hi
  omega

/-- Exact initial-segment agreement between `prattSeq` and `enumFinset (prattFinset k)`. -/
lemma prattSeq_eq_enumFinset_prattFinset (k : ℕ) :
    ∀ i < (prattFinset k).card, prattSeq i = enumFinset (prattFinset k) i := by
  have hsub : ∀ j < (prattFinset k).card, prattSeq j ∈ prattFinset k := by
    intro j hj
    have hj_mem : prattSeq j ∈ prattSet := Nat.nth_mem_of_infinite prattSet_infinite j
    by_contra hnot
    have hgt : primeAt k < prattSeq j := by
      by_contra hle
      have hle' : prattSeq j ≤ primeAt k := by omega
      exact hnot ((mem_prattSet_iff_mem_prattFinset hle').mp hj_mem)
    have hinj : prattFinset k ⊆ (Finset.range j).image prattSeq := by
      intro a ha
      have ha_mem : a ∈ Set.range prattSeq := by
        rw [range_prattSeq]
        exact Set.mem_iUnion.mpr ⟨k, ha⟩
      rcases ha_mem with ⟨idx, rfl⟩
      have ha_le : prattSeq idx ≤ primeAt k := (prattFinset_subset_Icc k _ ha).2
      have hidx_lt : idx < j := by
        by_contra hge
        have := prattSeq_strictMono.monotone (show j ≤ idx by omega)
        omega
      exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx_lt, rfl⟩
    have hcard_le := (Finset.card_le_card hinj).trans Finset.card_image_le
    rw [Finset.card_range] at hcard_le
    omega
  have huniq := Finset.orderEmbOfFin_unique (s := prattFinset k) (h := rfl)
    (f := fun j : Fin (prattFinset k).card => prattSeq j.1)
    (fun j => hsub j.1 j.2)
    (fun j1 j2 hlt => prattSeq_strictMono hlt)
  intro i hi
  simp only [enumFinset, hi, ↓reduceDIte]
  exact congrFun huniq ⟨i, hi⟩

lemma card_prattFinset_ge_succ (k : ℕ) : k + 1 ≤ (prattFinset k).card := by
  have hsub : (Finset.range (k + 1)).image primeAt ⊆ prattFinset k := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    exact prattFinset_mono hjk (primeAt_mem_prattFinset j)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ primeAt_strictMono.injective, Finset.card_range] at hcard
  exact hcard

/-- **Unconditional Consecutive-Block Product Injectivity of `prattSeq`:**
Follows immediately from **Proposition 2.1** (`prattFinset_isProductDistinct`) by choosing
`k = max v v'`. -/
theorem prattSeq_blockProd_injOn :
    {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, prattSeq i := by
  rintro ⟨u, v⟩ huv ⟨u', v'⟩ hu'v' hprod
  have huv' : u ≤ v := huv
  have hu'v'' : u' ≤ v' := hu'v'
  dsimp only at hprod
  let k := max v v'
  have hvk : v < (prattFinset k).card := by
    have := card_prattFinset_ge_succ k
    have : v ≤ k := le_max_left v v'
    omega
  have hv'k : v' < (prattFinset k).card := by
    have := card_prattFinset_ge_succ k
    have : v' ≤ k := le_max_right v v'
    omega
  have hrew1 : (∏ i ∈ Finset.Icc u v, prattSeq i) =
      (∏ i ∈ Finset.Icc u v, enumFinset (prattFinset k) i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    exact prattSeq_eq_enumFinset_prattFinset k i
      (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hvk)
  have hrew2 : (∏ j ∈ Finset.Icc u' v', prattSeq j) =
      (∏ j ∈ Finset.Icc u' v', enumFinset (prattFinset k) j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    exact prattSeq_eq_enumFinset_prattFinset k j
      (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hv'k)
  rw [hrew1, hrew2] at hprod
  have heq := prattFinset_isProductDistinct k huv' hvk hu'v'' hv'k hprod
  exact Prod.ext heq.1 heq.2

/-! ## Complement Decomposition `[1, N] \ 𝒜` via Rejected Prime Gaps (`421-Pratt.pdf`, p. 5) -/

/-- Every integer `n ≥ 2` missing from `prattSet` lies strictly inside a rejected prime interval
`(primeAt k, primeAt (k + 1))` (`primeAt k < n < primeAt (k + 1)` with `IsRejectedPrimeGap k`). -/
lemma exists_rejected_primeGap_of_not_mem {n : ℕ} (hn2 : 2 ≤ n) (hnot : n ∉ prattSet) :
    ∃ k : ℕ, IsRejectedPrimeGap k ∧ primeAt k < n ∧ n < primeAt (k + 1) := by
  obtain ⟨k, hle, hlt⟩ := exists_primeAt_le_and_lt_succ hn2
  have hne : primeAt k ≠ n := by
    rintro rfl
    exact hnot (prime_mem_prattSet (primeAt_prime k))
  have hgt : primeAt k < n := lt_of_le_of_ne hle hne
  have hrej : IsRejectedPrimeGap k := by
    by_contra hacc
    have hmem : n ∈ prattFinset (k + 1) := by
      rw [prattFinset_succ_of_not_rejected hacc]
      exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨hgt, le_of_lt hlt⟩)
    exact hnot (Set.mem_iUnion.mpr ⟨k + 1, hmem⟩)
  exact ⟨k, hrej, hgt, hlt⟩

/-- Decidable sum of lengths of rejected prime gaps `(primeAt k, primeAt (k + 1))` with
`primeAt k ≤ N`. -/
noncomputable def rejectedPrimeGapSum (N : ℕ) : ℕ :=
  haveI : DecidablePred (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k) := Classical.decPred _
  ∑ k ∈ (Finset.range (N + 1)).filter (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k),
    (primeAt (k + 1) - primeAt k)

/-- **Pratt Section 2 Complement Bound (`421-Pratt.pdf`, p. 5):**
`(Set.Icc 1 N \ prattSet).ncard ≤ 1 + rejectedPrimeGapSum N`. -/
theorem compl_Icc_prattSet_ncard_le (N : ℕ) :
    (Set.Icc 1 N \ prattSet).ncard ≤ 1 + rejectedPrimeGapSum N := by
  classical
  rw [ncard_Icc_diff_eq_card_filter]
  unfold rejectedPrimeGapSum
  convert_to ((Finset.Icc 1 N).filter (· ∉ prattSet)).card ≤
      1 + ∑ k ∈ (Finset.range (N + 1)).filter (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k),
        (primeAt (k + 1) - primeAt k)
  · congr 2; ext k; simp
  let rejIdx := (Finset.range (N + 1)).filter (fun k => primeAt k ≤ N ∧ IsRejectedPrimeGap k)
  have hsub : (Finset.Icc 1 N).filter (· ∉ prattSet) ⊆
      insert 1 (rejIdx.biUnion fun k => Finset.Ioo (primeAt k) (primeAt (k + 1))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases hn1 : n = 1
    · simp [hn1]
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨k, hrej, hgt, hlt⟩ := exists_rejected_primeGap_of_not_mem hn2 hn.2
      have hpk_le : primeAt k ≤ N := by omega
      have hk_lt : k < N + 1 := by
        have := add_two_le_primeAt k
        omega
      refine Finset.mem_insert_of_mem ?_
      refine Finset.mem_biUnion.mpr ⟨k, ?_, Finset.mem_Ioo.mpr ⟨hgt, hlt⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hpk_le, hrej⟩
  calc ((Finset.Icc 1 N).filter (· ∉ prattSet)).card
      ≤ (insert 1 (rejIdx.biUnion fun k => Finset.Ioo (primeAt k) (primeAt (k + 1)))).card :=
        Finset.card_le_card hsub
  _ ≤ 1 + (rejIdx.biUnion fun k => Finset.Ioo (primeAt k) (primeAt (k + 1))).card := by
        have := Finset.card_insert_le 1
          (rejIdx.biUnion fun k => Finset.Ioo (primeAt k) (primeAt (k + 1)))
        omega
  _ ≤ 1 + ∑ k ∈ rejIdx, (Finset.Ioo (primeAt k) (primeAt (k + 1))).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1
  _ ≤ 1 + ∑ k ∈ rejIdx, (primeAt (k + 1) - primeAt k) := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ?_) 1
        simp only [Nat.card_Ioo]
        omega

end Erdos421Proofs
