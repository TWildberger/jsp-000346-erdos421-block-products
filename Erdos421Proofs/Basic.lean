/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Basic Natural Density Bridges, Boundary Obstructions, and Pratt Proposition 7.1

Establishes:
1. Natural-density (`Set.partialDensity` / `Set.HasDensity` matching
   `FormalConjecturesForMathlib/Data/Set/Density.lean`) equivalence with `o(N)` complement size
   `(Set.Icc 1 N \ A).ncard / N → 0`.
2. Sharp boundary obstructions for consecutive-block product injectivity:
   - `1 ∉ Set.range d` (and `2 ≤ d 0`) for any sequence `d` with injective consecutive-block
     products (`1 * d (k + 1) = d (k + 1)`).
   - Explicit failure of naive consecutive sequences `fun i => i + 1` and `fun i => i + 2`
     (`2 * 3 = 6`).
3. **Pratt Proposition 7.1 (`421-Pratt.pdf`, Section 7):** Every strictly increasing positive
   integer sequence with distinct consecutive-block products omits at least `(1/3 - o(1)) √N`
   integers in `[1, N]` unconditionally, and at least `(1 - o(1)) √N` integers if it has natural
   density `1`.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Erdos421Proofs

/-- Partial density mirroring `Set.partialDensity` in `FormalConjecturesForMathlib`. -/
noncomputable def partialDensityAux (A : Set ℕ) (S : Set ℕ := Set.univ) (n : ℕ) : ℝ :=
  (((A ∩ S) ∩ Set.Iio n).ncard : ℝ) / ((S ∩ Set.Iio n).ncard : ℝ)

/-- Natural density mirroring `Set.HasDensity` in `FormalConjecturesForMathlib`. -/
def HasDensityAux (A : Set ℕ) (α : ℝ) (S : Set ℕ := Set.univ) : Prop :=
  Tendsto (partialDensityAux A S) atTop (𝓝 α)

/-- Cardinality of `Set.Iio n` as `Set.ncard`. -/
lemma ncard_Iio_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  have h : Set.Iio n = ((Finset.range n : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

/-- Link between `(A ∩ Set.Iio n).ncard` and `((Finset.range n).filter (· ∈ A)).card`. -/
lemma ncard_inter_Iio_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    (A ∩ Set.Iio n).ncard = ((Finset.range n).filter (· ∈ A)).card := by
  have h : A ∩ Set.Iio n = (((Finset.range n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

/-- Link between `(Set.Icc 1 n \ A).ncard` and `((Finset.Icc 1 n).filter (· ∉ A)).card`. -/
lemma ncard_Icc_diff_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    (Set.Icc 1 n \ A).ncard = ((Finset.Icc 1 n).filter (· ∉ A)).card := by
  have h : Set.Icc 1 n \ A = (((Finset.Icc 1 n).filter (· ∉ A) : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset]

/-- If `((Set.Icc 1 N \ A).ncard : ℝ) / N → 0` as `N → ∞`, then `A` has natural density `1`. -/
theorem hasDensityAux_one_of_compl_Icc_o (A : Set ℕ)
    (ho : Tendsto (fun N : ℕ => ((Set.Icc 1 N \ A).ncard : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    HasDensityAux A 1 Set.univ := by
  classical
  unfold HasDensityAux partialDensityAux
  have h1n : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ =>
      (1 : ℝ) - (((Set.Icc 1 n \ A).ncard : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    have hsum : Tendsto (fun n : ℕ =>
        ((Set.Icc 1 n \ A).ncard : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using ho.add h1n
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  have hup : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Set.inter_univ, Set.univ_inter, ncard_Iio_nat, ncard_inter_Iio_eq_card_filter,
      ncard_Icc_diff_eq_card_filter]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcover : n ≤ ((Finset.range n).filter (· ∈ A)).card +
        ((Finset.Icc 1 n).filter (· ∉ A)).card + 1 := by
      have hpart : ((Finset.range n).filter (· ∈ A)).card +
          ((Finset.range n).filter (· ∉ A)).card = n := by
        simpa using Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := (· ∈ A))
      have hle : ((Finset.range n).filter (· ∉ A)).card ≤
          ((Finset.Icc 1 n).filter (· ∉ A)).card + 1 := by
        have hsub_fs : (Finset.range n).filter (· ∉ A) ⊆
            insert 0 ((Finset.Icc 1 n).filter (· ∉ A)) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_range] at hx
          by_cases hx0 : x = 0
          · simp [hx0]
          · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
            right
            exact ⟨⟨by omega, by omega⟩, hx.2⟩
        exact (Finset.card_le_card hsub_fs).trans (Finset.card_insert_le _ _)
      omega
    have hreal : (n : ℝ) ≤ (((Finset.range n).filter (· ∈ A)).card : ℝ) +
        (((Finset.Icc 1 n).filter (· ∉ A)).card : ℝ) + 1 := by
      exact_mod_cast hcover
    rw [le_div_iff₀ hn_pos]
    have hcalc : (1 - ((((Finset.Icc 1 n).filter (· ∉ A)).card : ℝ) / (n : ℝ) + 1 / (n : ℝ))) *
        (n : ℝ) = (n : ℝ) - (((Finset.Icc 1 n).filter (· ∉ A)).card : ℝ) - 1 := by
      field_simp [hn_pos.ne']
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Set.inter_univ, Set.univ_inter, ncard_Iio_nat, ncard_inter_Iio_eq_card_filter]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((Finset.range n).filter (· ∈ A)).card ≤ n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hleR : (((Finset.range n).filter (· ∈ A)).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have h1 : (((Finset.range n).filter (· ∈ A)).card : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
    linarith

/-- Conversely, if `HasDensityAux A 1 Set.univ`, then `((Set.Icc 1 N \ A).ncard : ℝ) / N → 0`. -/
theorem compl_Icc_o_of_hasDensityAux_one (A : Set ℕ) (hd : HasDensityAux A 1 Set.univ) :
    Tendsto (fun N : ℕ => ((Set.Icc 1 N \ A).ncard : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  classical
  unfold HasDensityAux partialDensityAux at hd
  have h1 : Tendsto (fun N : ℕ =>
      (1 : ℝ) - (((A ∩ Set.univ) ∩ Set.Iio (N + 1)).ncard : ℝ) /
        (((Set.univ : Set ℕ) ∩ Set.Iio (N + 1)).ncard : ℝ)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun N : ℕ =>
        (((A ∩ Set.univ) ∩ Set.Iio (N + 1)).ncard : ℝ) /
          (((Set.univ : Set ℕ) ∩ Set.Iio (N + 1)).ncard : ℝ)) atTop (𝓝 1) :=
      hd.comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hshift
  have hup : Tendsto (fun N : ℕ =>
      ((N + 1 : ℝ) / (N : ℝ)) *
        ((1 : ℝ) - (((A ∩ Set.univ) ∩ Set.Iio (N + 1)).ncard : ℝ) /
          (((Set.univ : Set ℕ) ∩ Set.Iio (N + 1)).ncard : ℝ))) atTop (𝓝 0) := by
    have hrat : Tendsto (fun N : ℕ => (N + 1 : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have h1n : Tendsto (fun N : ℕ => (1 : ℝ) + (1 : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
      refine h1n.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    simpa using hrat.mul h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [Set.inter_univ, Set.univ_inter, ncard_Iio_nat, ncard_inter_Iio_eq_card_filter,
      ncard_Icc_diff_eq_card_filter]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hsub_fs : (Finset.Icc 1 N).filter (· ∉ A) ⊆
        (Finset.range (N + 1)).filter (· ∉ A) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    have hcard_le : ((Finset.Icc 1 N).filter (· ∉ A)).card +
        ((Finset.range (N + 1)).filter (· ∈ A)).card ≤ N + 1 := by
      have hpart : ((Finset.range (N + 1)).filter (· ∈ A)).card +
          ((Finset.range (N + 1)).filter (· ∉ A)).card = N + 1 := by
        simpa using Finset.card_filter_add_card_filter_not
          (s := Finset.range (N + 1)) (p := (· ∈ A))
      have hle := Finset.card_le_card hsub_fs
      omega
    have hreal : (((Finset.Icc 1 N).filter (· ∉ A)).card : ℝ) ≤
        ((N : ℝ) + 1) - (((Finset.range (N + 1)).filter (· ∈ A)).card : ℝ) := by
      have hcast : (((Finset.Icc 1 N).filter (· ∉ A)).card : ℝ) +
          (((Finset.range (N + 1)).filter (· ∈ A)).card : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    have hcalc : ((N + 1 : ℝ) / (N : ℝ)) *
        (1 - (((Finset.range (N + 1)).filter (· ∈ A)).card : ℝ) / ((N + 1 : ℕ) : ℝ)) =
        (((N : ℝ) + 1) - (((Finset.range (N + 1)).filter (· ∈ A)).card : ℝ)) / (N : ℝ) := by
      push_cast
      field_simp [hN_pos.ne', hN1_pos.ne']
    rw [hcalc]
    exact div_le_div_of_nonneg_right hreal hN_pos.le

/-! ## Sharp Boundary Lemmas & Naive Counterexamples -/

/-- **Unit Exclusion Boundary Lemma:** If `d : ℕ → ℕ` has injective consecutive-block products on
`{(u, v) | u ≤ v}`, then `1 ∉ Set.range d` (since `1 * d (k + 1) = d (k + 1)` gives equal products
for `(k, k + 1)` and `(k + 1, k + 1)`). -/
theorem one_not_mem_range_of_blockProd_injOn {d : ℕ → ℕ}
    (hinj : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i) :
    1 ∉ Set.range d := by
  rintro ⟨k, hk⟩
  have hmem1 : (k, k + 1) ∈ {(u, v) : ℕ × ℕ | u ≤ v} := by simp
  have hmem2 : (k + 1, k + 1) ∈ {(u, v) : ℕ × ℕ | u ≤ v} := by simp
  have hIcc : Finset.Icc k (k + 1) = {k, k + 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hprod : (fun (u, v) => ∏ i ∈ Finset.Icc u v, d i) (k, k + 1) =
      (fun (u, v) => ∏ i ∈ Finset.Icc u v, d i) (k + 1, k + 1) := by
    dsimp only
    rw [hIcc, Finset.prod_pair (by omega), hk, one_mul, Finset.Icc_self, Finset.prod_singleton]
  have heq := hinj hmem1 hmem2 hprod
  have hfirst : k = k + 1 := congrArg Prod.fst heq
  omega

/-- Neither the positive integers `d i = i + 1` nor the integers starting at `2` (`d i = i + 2`)
have injective consecutive-block products (`2 * 3 = 6`). -/
theorem identity_and_shifted_sequences_not_blockProd_injOn :
    (¬ {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, (i + 1)) ∧
    (¬ {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, (i + 2)) := by
  constructor
  · intro hinj
    exact one_not_mem_range_of_blockProd_injOn hinj ⟨0, rfl⟩
  · intro hinj
    have hm1 : ((0 : ℕ), (1 : ℕ)) ∈ {(u, v) : ℕ × ℕ | u ≤ v} := by simp
    have hm2 : ((4 : ℕ), (4 : ℕ)) ∈ {(u, v) : ℕ × ℕ | u ≤ v} := by simp
    have h01 : Finset.Icc (0 : ℕ) 1 = {0, 1} := by decide
    have hprod : (fun (u, v) => ∏ i ∈ Finset.Icc u v, (i + 2)) (0, 1) =
        (fun (u, v) => ∏ i ∈ Finset.Icc u v, (i + 2)) (4, 4) := by
      dsimp only
      rw [h01]
      decide
    have heq := hinj hm1 hm2 hprod
    have h04 : (0 : ℕ) = 4 := congrArg Prod.fst heq
    omega

/-! ## Pratt Section 7 Proposition 7.1 — Sharp `√N` Complement Lower Bound -/

/-- If `StrictMono d` and `n - 1 ∈ Set.range d` and `n ∈ Set.range d` with `n ≥ 1`, then `n - 1`
and `n` appear at consecutive indices `d u = n - 1` and `d (u + 1) = n`. -/
lemma consecutive_values_consecutive_indices {d : ℕ → ℕ} (hmono : StrictMono d) {n : ℕ}
    (hn1 : 1 ≤ n) (hprev : n - 1 ∈ Set.range d) (hcurr : n ∈ Set.range d) :
    ∃ u : ℕ, d u = n - 1 ∧ d (u + 1) = n := by
  rcases hprev with ⟨u, hu⟩
  rcases hcurr with ⟨v, hv⟩
  have huv : u < v := by
    by_contra hnot
    have hvu : v ≤ u := Nat.le_of_not_lt hnot
    have hd : d v ≤ d u := hmono.monotone hvu
    omega
  have hv_le : v ≤ u + 1 := by
    by_contra hgt
    have hu1 : u + 1 < v := Nat.lt_of_not_ge hgt
    have h1 : d u < d (u + 1) := hmono (Nat.lt_succ_self u)
    have h2 : d (u + 1) < d v := hmono hu1
    omega
  have hveq : v = u + 1 := by omega
  subst hveq
  exact ⟨u, hu, hv⟩

/-- If `d` is `StrictMono` with injective consecutive-block products and `n ≥ 3` satisfies
`n - 1 ∈ Set.range d` and `n ∈ Set.range d`, then `n * (n - 1) ∉ Set.range d`. -/
lemma mul_pred_not_mem_range_of_mem {d : ℕ → ℕ} (hmono : StrictMono d)
    (hinj : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i)
    {n : ℕ} (hn3 : 3 ≤ n) (hprev : n - 1 ∈ Set.range d) (hcurr : n ∈ Set.range d) :
    n * (n - 1) ∉ Set.range d := by
  rcases consecutive_values_consecutive_indices hmono (by omega) hprev hcurr with ⟨u, hu, hu1⟩
  rintro ⟨w, hw⟩
  have hm1 : (u, u + 1) ∈ {(a, b) : ℕ × ℕ | a ≤ b} := by simp
  have hm2 : (w, w) ∈ {(a, b) : ℕ × ℕ | a ≤ b} := by simp
  have hIcc : Finset.Icc u (u + 1) = {u, u + 1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hprod : (fun (a, b) => ∏ i ∈ Finset.Icc a b, d i) (u, u + 1) =
      (fun (a, b) => ∏ i ∈ Finset.Icc a b, d i) (w, w) := by
    dsimp only
    rw [hIcc, Finset.prod_pair (by omega), hu, hu1, Finset.Icc_self, Finset.prod_singleton, hw,
      mul_comm]
  have heq := hinj hm1 hm2 hprod
  have h1 : u = w := congrArg Prod.fst heq
  have h2 : u + 1 = w := congrArg Prod.snd heq
  omega

/-- Injectivity of `n ↦ n * (n - 1)` on `{n | 1 ≤ n}`. -/
lemma mul_pred_injOn_Ici_one :
    ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a * (a - 1) = b * (b - 1) → a = b := by
  intro a b ha hb heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : a ≤ b - 1 := by omega
    have hmul : a * (a - 1) < b * (b - 1) := by
      calc a * (a - 1) ≤ (b - 1) * (a - 1) := Nat.mul_le_mul_right _ h1
      _ < (b - 1) * b := by
        rw [mul_comm (b - 1) (a - 1), mul_comm (b - 1) b]
        exact Nat.mul_lt_mul_of_pos_right (by omega : a - 1 < b) (by omega : 0 < b - 1)
      _ = b * (b - 1) := mul_comm _ _
    omega
  · have h1 : b ≤ a - 1 := by omega
    have hmul : b * (b - 1) < a * (a - 1) := by
      calc b * (b - 1) ≤ (a - 1) * (b - 1) := Nat.mul_le_mul_right _ h1
      _ < (a - 1) * a := by
        rw [mul_comm (a - 1) (b - 1), mul_comm (a - 1) a]
        exact Nat.mul_lt_mul_of_pos_right (by omega : b - 1 < a) (by omega : 0 < a - 1)
      _ = a * (a - 1) := mul_comm _ _
    omega

/-- Key finite inclusion-exclusion inequality underlying **Pratt Proposition 7.1** (eq. `7.1`):
`Nat.sqrt N ≤ (Set.Icc 1 N \ range d).ncard + 2 * (Set.Icc 1 (Nat.sqrt N) \ range d).ncard + 2`. -/
theorem complement_card_ge_sqrt_sub_two_sqrt {d : ℕ → ℕ} (hmono : StrictMono d)
    (hinj : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i)
    (N : ℕ) :
    Nat.sqrt N ≤
      (Set.Icc 1 N \ Set.range d).ncard +
      2 * (Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard + 2 := by
  classical
  rw [ncard_Icc_diff_eq_card_filter, ncard_Icc_diff_eq_card_filter]
  set S := Nat.sqrt N
  by_cases hS : S ≤ 2
  · omega
  have hS3 : 3 ≤ S := by omega
  let good := (Finset.Icc 3 S).filter fun n => (n - 1) ∈ Set.range d ∧ n ∈ Set.range d
  let bad := (Finset.Icc 3 S).filter fun n => ¬ ((n - 1) ∈ Set.range d ∧ n ∈ Set.range d)
  have hpart : good.card + bad.card = S - 2 := by
    have hp : good.card + bad.card = (Finset.Icc 3 S).card :=
      Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 3 S) (p := fun n => (n - 1) ∈ Set.range d ∧ n ∈ Set.range d)
    have hcard : (Finset.Icc 3 S).card = S - 2 := by
      rw [Nat.card_Icc]
      omega
    omega
  have hgood_le : good.card ≤ ((Finset.Icc 1 N).filter (· ∉ Set.range d)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n * (n - 1)) ?_ ?_
    · intro n hn
      have hn' : n ∈ good := hn
      simp only [good, Finset.mem_filter, Finset.mem_Icc] at hn'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
        have : 1 * 1 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega,
        calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
        _ ≤ S * S := Nat.mul_le_mul hn'.1.2 hn'.1.2
        _ ≤ N := Nat.sqrt_le N⟩,
        mul_pred_not_mem_range_of_mem hmono hinj hn'.1.1 hn'.2.1 hn'.2.2⟩
    · intro a ha b hb heq
      have ha' : a ∈ good := ha
      have hb' : b ∈ good := hb
      simp only [good, Finset.mem_filter, Finset.mem_Icc] at ha' hb'
      exact mul_pred_injOn_Ici_one (by omega) (by omega) heq
  have hbad_le : bad.card ≤ 2 * ((Finset.Icc 1 S).filter (· ∉ Set.range d)).card := by
    let bad1 := (Finset.Icc 3 S).filter fun n => (n - 1) ∉ Set.range d
    let bad2 := (Finset.Icc 3 S).filter fun n => n ∉ Set.range d
    have hsub : bad ⊆ bad1 ∪ bad2 := by
      intro n hn
      simp only [bad, bad1, bad2, Finset.mem_union, Finset.mem_filter] at hn ⊢
      tauto
    have hb1 : bad1.card ≤ ((Finset.Icc 1 S).filter (· ∉ Set.range d)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n - 1) ?_ ?_
      · intro n hn
        have hn' : n ∈ bad1 := hn
        simp only [bad1, Finset.mem_filter, Finset.mem_Icc] at hn'
        dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn'.2⟩
      · intro a ha b hb heq
        have ha' : a ∈ bad1 := ha
        have hb' : b ∈ bad1 := hb
        simp only [bad1, Finset.mem_filter, Finset.mem_Icc] at ha' hb'
        dsimp only at heq
        omega
    have hb2 : bad2.card ≤ ((Finset.Icc 1 S).filter (· ∉ Set.range d)).card := by
      refine Finset.card_le_card ?_
      intro n hn
      simp only [bad2, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    calc bad.card ≤ (bad1 ∪ bad2).card := Finset.card_le_card hsub
    _ ≤ bad1.card + bad2.card := Finset.card_union_le _ _
    _ ≤ 2 * ((Finset.Icc 1 S).filter (· ∉ Set.range d)).card := by omega
  omega

/-- **Pratt Proposition 7.1 (`421-Pratt.pdf`, Section 7):**
1. Unconditionally for every `N : ℕ`,
   `Nat.sqrt N ≤ 3 * (Set.Icc 1 N \ Set.range d).ncard + 2`.
2. If in addition `HasDensityAux (Set.range d) 1 Set.univ`, then for every `ε > 0`, eventually
   `(1 - ε) * √N ≤ (Set.Icc 1 N \ Set.range d).ncard`. -/
theorem pratt_prop_7_1_aux {d : ℕ → ℕ} (hmono : StrictMono d)
    (hinj : {(u, v) : ℕ × ℕ | u ≤ v}.InjOn fun (u, v) => ∏ i ∈ Finset.Icc u v, d i) :
    (∀ N : ℕ, Nat.sqrt N ≤ 3 * (Set.Icc 1 N \ Set.range d).ncard + 2) ∧
    (HasDensityAux (Set.range d) 1 Set.univ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        ((1 : ℝ) - ε) * Real.sqrt (N : ℝ) ≤ ((Set.Icc 1 N \ Set.range d).ncard : ℝ)) := by
  classical
  constructor
  · intro N
    have hmain := complement_card_ge_sqrt_sub_two_sqrt hmono hinj N
    have hmono_E : (Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard ≤
        (Set.Icc 1 N \ Set.range d).ncard := by
      rw [ncard_Icc_diff_eq_card_filter, ncard_Icc_diff_eq_card_filter]
      refine Finset.card_le_card ?_
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.trans (Nat.sqrt_le_self N)⟩, hx.2⟩
    omega
  · intro hd ε hε
    have ho := compl_Icc_o_of_hasDensityAux_one (Set.range d) hd
    have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun n hn => ?_⟩
      simpa using Nat.sqrt_le_sqrt hn
    have ho_sqrt : Tendsto (fun N : ℕ =>
        ((Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard : ℝ) /
          (Nat.sqrt N : ℝ)) atTop (𝓝 0) :=
      ho.comp hsqrt_atTop
    have hev1 : ∀ᶠ N : ℕ in atTop,
        ((Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard : ℝ) /
          (Nat.sqrt N : ℝ) < ε / 4 :=
      (tendsto_order.mp ho_sqrt).2 (ε / 4) (by linarith)
    have h3_div : Tendsto (fun N : ℕ => (3 : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro b
          refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
          have hb0 : 0 ≤ max 0 b := le_max_left 0 b
          calc b ≤ max 0 b := le_max_right 0 b
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq hb0).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
        exact h1.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsq
    have hev2 : ∀ᶠ N : ℕ in atTop, (3 : ℝ) / Real.sqrt (N : ℝ) < ε / 2 :=
      (tendsto_order.mp h3_div).2 (ε / 2) (by linarith)
    filter_upwards [hev1, hev2, eventually_ge_atTop 4] with N h1 h2 hN4
    have hmain := complement_card_ge_sqrt_sub_two_sqrt hmono hinj N
    have hS_pos : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
    have hSR_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) := Nat.cast_pos.mpr hS_pos
    have hsqrtR_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsqrt_lt : Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      have hNlt : (N : ℝ) ≤ ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
        have hnat : N ≤ (Nat.sqrt N + 1) ^ 2 := le_of_lt (Nat.lt_succ_sqrt' N)
        exact_mod_cast hnat
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (((Nat.sqrt N : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hNlt
      _ = (Nat.sqrt N : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hSR_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hnat : (Nat.sqrt N) ^ 2 ≤ N := by
        simpa [sq] using Nat.sqrt_le N
      have hreal : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hnat
      calc (Nat.sqrt N : ℝ) = Real.sqrt (((Nat.sqrt N : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hreal
    have hE_small : ((Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard : ℝ) <
        (ε / 4) * Real.sqrt (N : ℝ) := by
      rw [div_lt_iff₀ hSR_pos] at h1
      calc ((Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard : ℝ)
          < (ε / 4) * (Nat.sqrt N : ℝ) := h1
      _ ≤ (ε / 4) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hSR_le (by positivity)
    have h3_small : (3 : ℝ) < (ε / 2) * Real.sqrt (N : ℝ) := by
      rwa [div_lt_iff₀ hsqrtR_pos] at h2
    have hmainR : (Nat.sqrt N : ℝ) ≤
        ((Set.Icc 1 N \ Set.range d).ncard : ℝ) +
        2 * ((Set.Icc 1 (Nat.sqrt N) \ Set.range d).ncard : ℝ) + 2 := by
      exact_mod_cast hmain
    linarith

end Erdos421Proofs
