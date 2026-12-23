/-
Copyright 2026 Tyler Wildberger and Anugya Sood.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary Logarithmic-Convexity & Jarník Secant-Slope Point Bound (`JarnikConvexity.lean`)

Completely eliminates the external algebro-geometric Dimension Growth Conjecture dependency
(`Lemma 6.1`: Castryck, Cluckers, Dittmann, and Nguyen, *Algebra & Number Theory* 14, 2020,
Theorem 3) from Section 6 of Kyle Pratt's *A "Digested" Proof of Erdős Problem #421*:

For all integers `1 ≤ K < L` and `1 ≤ Z`, the positive integer solution set to
`∏ ℓ ∈ range L, (x + ℓ) = ∏ k ∈ range K, (y + k)` with `1 ≤ x`, `1 ≤ y ≤ Z` has cardinality at
most `2 * L ^ 2 + 2 * (⌊((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2 = O(L^2 + Z^{2/3})`:
1. On `[2 L^2, ∞) ⊂ (1, ∞)` (`2 L^2 ≥ 8 > 1` since `1 ≤ K < L ⇒ 2 ≤ L`), the implicit real curve
   `logBlockSum K (g x) = logBlockSum L x` is twice differentiable with strictly positive second
   derivative `g''(x) > 0` by Cauchy–Schwarz.
2. Hence `g'` is strictly increasing on `[2 L^2, ∞)`, so consecutive integer solutions
   `2 L^2 ≤ x_0 < x_1 < ... < x_{M-1}` determine strictly increasing secant slopes and therefore
   `M - 1` pairwise distinct reduced positive integer direction vectors `(ã_r, b̃_r)` whose
   coordinate sum is bounded by `2 Z + L`.
3. Pigeonhole partitioning of `(ã_r, b̃_r)` against `[1, T] × [1, T]` (`T = ⌊(2 Z + L)^{1/3}⌋₊ + 1`)
   yields `M ≤ 2 T^2`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Erdos421Proofs

/-- Logarithmic block sum `A_M(x) = ∑_{j=0}^{M-1} log(x + j)`. -/
noncomputable def logBlockSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, Real.log (x + (j : ℝ))

/-- First derivative `A_M'(x) = ∑_{j=0}^{M-1} 1 / (x + j)`. -/
noncomputable def invBlockSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (1 : ℝ) / (x + (j : ℝ))

/-- Negated second derivative `-A_M''(x) = ∑_{j=0}^{M-1} 1 / (x + j)^2`. -/
noncomputable def invSqBlockSum (M : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (1 : ℝ) / (x + (j : ℝ)) ^ 2

lemma invBlockSum_pos {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    0 < invBlockSum M x := by
  unfold invBlockSum
  have h0 : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  have hfirst : 0 < (1 : ℝ) / (x + ((0 : ℕ) : ℝ)) := by positivity
  have hrest : 0 ≤ ∑ j ∈ (Finset.range M).erase 0, (1 : ℝ) / (x + (j : ℝ)) :=
    Finset.sum_nonneg fun j _ => by positivity
  linarith

lemma invSqBlockSum_pos {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    0 < invSqBlockSum M x := by
  unfold invSqBlockSum
  have h0 : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0]
  have hfirst : 0 < (1 : ℝ) / (x + ((0 : ℕ) : ℝ)) ^ 2 := by positivity
  have hrest : 0 ≤ ∑ j ∈ (Finset.range M).erase 0, (1 : ℝ) / (x + (j : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun j _ => by positivity
  linarith

lemma hasDerivAt_logBlockSum (M : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logBlockSum M) (invBlockSum M x) x := by
  unfold logBlockSum invBlockSum
  induction M with
  | zero =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    have hpos : x + (M : ℝ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t + (M : ℝ)) 1 x := (hasDerivAt_id x).add_const (M : ℝ)
    exact ih.add (by simpa [one_div] using h1.log hpos)

lemma hasDerivAt_invBlockSum (M : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (invBlockSum M) (-invSqBlockSum M x) x := by
  unfold invBlockSum invSqBlockSum
  rw [← Finset.sum_neg_distrib]
  induction M with
  | zero =>
    simpa using hasDerivAt_const x (0 : ℝ)
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    have hpos : x + (M : ℝ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t + (M : ℝ)) 1 x := (hasDerivAt_id x).add_const (M : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) / (t + (M : ℝ)))
        (-(1 : ℝ) / (x + (M : ℝ)) ^ 2) x := by
      simpa [one_div] using h1.fun_inv hpos
    exact ih.add (by simpa [neg_div] using h2)

lemma continuousOn_logBlockSum (M : ℕ) : ContinuousOn (logBlockSum M) (Ioi 0) :=
  fun _ hx => (hasDerivAt_logBlockSum M hx).continuousAt.continuousWithinAt

lemma strictMonoOn_logBlockSum {M : ℕ} (hM : 1 ≤ M) : StrictMonoOn (logBlockSum M) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_logBlockSum M) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_logBlockSum M hx).deriv]
  exact invBlockSum_pos hM hx

/-! ## Key Cauchy–Schwarz & Second-Derivative Inequality on `x ≥ 2 L^2` -/

/-- Upper Cauchy–Schwarz bound: `(invBlockSum K y)^2 ≤ K * invSqBlockSum K y` for all `y > 0`. -/
lemma sq_invBlockSum_le_mul_invSqBlockSum (K : ℕ) {y : ℝ} (_hy : 0 < y) :
    invBlockSum K y ^ 2 ≤ (K : ℝ) * invSqBlockSum K y := by
  unfold invBlockSum invSqBlockSum
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
    (f := fun j : ℕ => (1 : ℝ) / (y + (j : ℝ)))
  simpa [Finset.card_range, one_div, inv_pow] using hcs

/-- Lower uniformity bound on `x ≥ 2 L^2` (`L ≥ 2`):
`(L - 1 : ℝ) * invSqBlockSum L x < invBlockSum L x ^ 2`. -/
lemma mul_invSqBlockSum_lt_sq_invBlockSum {L : ℕ} (hL : 2 ≤ L) {x : ℝ}
    (hx : 2 * (L : ℝ) ^ 2 ≤ x) :
    ((L : ℝ) - 1) * invSqBlockSum L x < invBlockSum L x ^ 2 := by
  have hx_pos : 0 < x := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hlow : (L : ℝ) / (x + (L : ℝ)) ≤ invBlockSum L x := by
    unfold invBlockSum
    have hterm : ∀ j ∈ Finset.range L,
        (1 : ℝ) / (x + (L : ℝ)) ≤ (1 : ℝ) / (x + (j : ℝ)) := by
      intro j hj
      have hjL : (j : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (L : ℝ) / (x + (L : ℝ))
        = ∑ _j ∈ Finset.range L, (1 : ℝ) / (x + (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ Finset.range L, (1 : ℝ) / (x + (j : ℝ)) := Finset.sum_le_sum hterm
  have hhigh : invSqBlockSum L x ≤ (L : ℝ) / x ^ 2 := by
    unfold invSqBlockSum
    have hterm : ∀ j ∈ Finset.range L, (1 : ℝ) / (x + (j : ℝ)) ^ 2 ≤ (1 : ℝ) / x ^ 2 := by
      intro j _
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hsq : x ^ 2 ≤ (x + (j : ℝ)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      exact one_div_le_one_div_of_le (by positivity) hsq
    calc ∑ j ∈ Finset.range L, (1 : ℝ) / (x + (j : ℝ)) ^ 2
        ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) / x ^ 2 := Finset.sum_le_sum hterm
    _ = (L : ℝ) / x ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  have hcore : ((L : ℝ) - 1) * ((L : ℝ) / x ^ 2) < ((L : ℝ) / (x + (L : ℝ))) ^ 2 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((L : ℝ) - 2),
      mul_nonneg (show (0 : ℝ) ≤ x - 2 * (L : ℝ) ^ 2 by linarith) hx_pos.le]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hnonneg_low : -(invBlockSum L x) ≤ (L : ℝ) / (x + (L : ℝ)) := by
    have h1 : 0 ≤ invBlockSum L x := (invBlockSum_pos (by omega) hx_pos).le
    have h2 : 0 ≤ (L : ℝ) / (x + (L : ℝ)) := by positivity
    linarith
  calc ((L : ℝ) - 1) * invSqBlockSum L x
      ≤ ((L : ℝ) - 1) * ((L : ℝ) / x ^ 2) :=
        mul_le_mul_of_nonneg_left hhigh (by linarith)
  _ < ((L : ℝ) / (x + (L : ℝ))) ^ 2 := hcore
  _ ≤ invBlockSum L x ^ 2 := sq_le_sq' hnonneg_low hlow

/-! ## Implicit Real Curve `implicitCurve K L : ℝ → ℝ` on `[1, ∞)` -/

lemma exists_logBlockSum_eq {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) {x : ℝ} (hx : 1 ≤ x) :
    ∃ y : ℝ, 1 ≤ y ∧ y ≤ (x + (L : ℝ)) ^ L + 1 ∧ logBlockSum K y = logBlockSum L x := by
  let yHi : ℝ := (x + (L : ℝ)) ^ L + 1
  have hyHi : 1 ≤ yHi := by
    have : (0 : ℝ) ≤ (x + (L : ℝ)) ^ L := by positivity
    linarith
  have hlo : logBlockSum K 1 ≤ logBlockSum L x := by
    have h1 : logBlockSum K 1 ≤ logBlockSum L 1 := by
      unfold logBlockSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hKL)) ?_
      intro j _ _
      exact Real.log_nonneg (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
    have h2 : logBlockSum L 1 ≤ logBlockSum L x :=
      (strictMonoOn_logBlockSum (by omega)).monotoneOn
        (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr (by linarith)) hx
    exact h1.trans h2
  have hhi : logBlockSum L x ≤ logBlockSum K yHi := by
    have hL_le : logBlockSum L x ≤ (L : ℝ) * Real.log (x + (L : ℝ)) := by
      unfold logBlockSum
      calc ∑ j ∈ Finset.range L, Real.log (x + (j : ℝ))
          ≤ ∑ _j ∈ Finset.range L, Real.log (x + (L : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjL : (j : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
            exact Real.log_le_log (by positivity) (by linarith)
      _ = (L : ℝ) * Real.log (x + (L : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_ge : (L : ℝ) * Real.log (x + (L : ℝ)) ≤ logBlockSum K yHi := by
      unfold logBlockSum
      have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0]
      have hrest : 0 ≤ ∑ j ∈ (Finset.range K).erase 0, Real.log (yHi + (j : ℝ)) := by
        refine Finset.sum_nonneg fun j _ => Real.log_nonneg ?_
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hfirst : (L : ℝ) * Real.log (x + (L : ℝ)) ≤ Real.log (yHi + ((0 : ℕ) : ℝ)) := by
        rw [Nat.cast_zero, add_zero, ← Real.log_pow]
        exact Real.log_le_log (by positivity) (by dsimp [yHi]; linarith)
      linarith
    exact hL_le.trans hK_ge
  have hcont : ContinuousOn (logBlockSum K) (Icc 1 yHi) :=
    (continuousOn_logBlockSum K).mono fun z hz => mem_Ioi.mpr (by linarith [hz.1])
  obtain ⟨y, hyIcc, hyeq⟩ := intermediate_value_Icc hyHi hcont ⟨hlo, hhi⟩
  exact ⟨y, hyIcc.1, hyIcc.2, hyeq⟩

/-- Implicit solution curve `y = implicitCurve K L x` (`B_K(y) = A_L(x)`) for `x ≥ 1`. -/
noncomputable def implicitCurve (K L : ℕ) (x : ℝ) : ℝ :=
  if h : 1 ≤ K ∧ K < L ∧ 1 ≤ x then
    Classical.choose (exists_logBlockSum_eq h.1 h.2.1 h.2.2)
  else 1

lemma implicitCurve_spec {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ implicitCurve K L x ∧
    implicitCurve K L x ≤ (x + (L : ℝ)) ^ L + 1 ∧
    logBlockSum K (implicitCurve K L x) = logBlockSum L x := by
  have h : 1 ≤ K ∧ K < L ∧ 1 ≤ x := ⟨hK, hKL, hx⟩
  simp only [implicitCurve, h]
  exact Classical.choose_spec (exists_logBlockSum_eq hK hKL hx)

lemma implicitCurve_unique {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) {x y : ℝ}
    (hx : 1 ≤ x) (hy : 0 < y) (heq : logBlockSum K y = logBlockSum L x) :
    implicitCurve K L x = y := by
  have hspec := implicitCurve_spec hK hKL hx
  have hpos1 : (implicitCurve K L x) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [hspec.1])
  have hpos2 : y ∈ Ioi (0 : ℝ) := hy
  exact (strictMonoOn_logBlockSum hK).injOn hpos1 hpos2 (hspec.2.2.trans heq.symm)

lemma strictMonoOn_implicitCurve {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) :
    StrictMonoOn (implicitCurve K L) (Ici 1) := by
  intro x1 hx1 x2 hx2 hlt
  have hs1 := implicitCurve_spec hK hKL hx1
  have hs2 := implicitCurve_spec hK hKL hx2
  by_contra hnot
  have hge : implicitCurve K L x2 ≤ implicitCurve K L x1 := le_of_not_gt hnot
  have hB : logBlockSum K (implicitCurve K L x2) ≤ logBlockSum K (implicitCurve K L x1) :=
    (strictMonoOn_logBlockSum hK).monotoneOn
      (mem_Ioi.mpr (by linarith [hs2.1])) (mem_Ioi.mpr (by linarith [hs1.1])) hge
  rw [hs1.2.2, hs2.2.2] at hB
  have hA : logBlockSum L x1 < logBlockSum L x2 :=
    strictMonoOn_logBlockSum (by omega)
      (mem_Ioi.mpr (by linarith [mem_Ici.mp hx1]))
      (mem_Ioi.mpr (by linarith [mem_Ici.mp hx2])) hlt
  linarith

/-- Local Lipschitz continuity of `implicitCurve K L` at every `x > 1`. -/
lemma continuousAt_implicitCurve {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) {x : ℝ} (hx : 1 < x) :
    ContinuousAt (implicitCurve K L) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let X0 : ℝ := x + 1
  let Y0 : ℝ := (X0 + (L : ℝ)) ^ L + 1
  have hYK_pos : 0 < Y0 + (K : ℝ) := by
    have : (1 : ℝ) ≤ x := le_of_lt hx
    positivity
  -- Since `logBlockSum L` is continuous at `x`, choose `δ₁ > 0`
  have hcontA : ContinuousAt (logBlockSum L) x :=
    (hasDerivAt_logBlockSum L (by linarith)).continuousAt
  rw [Metric.continuousAt_iff] at hcontA
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcontA (ε / (Y0 + (K : ℝ))) (by positivity)
  refine ⟨min δ₁ (min ((x - 1) / 2) 1), by positivity, fun x' hx' => ?_⟩
  have hdist1 : dist x' x < δ₁ := lt_of_lt_of_le hx' (min_le_left _ _)
  have hdist2 : dist x' x < (x - 1) / 2 :=
    lt_of_lt_of_le hx' ((min_le_right _ _).trans (min_le_left _ _))
  have hdist3 : dist x' x < 1 :=
    lt_of_lt_of_le hx' ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.dist_eq] at hdist2 hdist3 ⊢
  have hx'1 : 1 ≤ x' := by linarith [(abs_lt.mp hdist2).1]
  have hx'X0 : x' ≤ X0 := by dsimp [X0]; linarith [(abs_lt.mp hdist3).2]
  have hsx := implicitCurve_spec hK hKL (le_of_lt hx)
  have hsx' := implicitCurve_spec hK hKL hx'1
  have hy_le : implicitCurve K L x ≤ Y0 := by
    dsimp [Y0, X0]
    have hpow : (x + (L : ℝ)) ^ L ≤ (x + 1 + (L : ℝ)) ^ L := by
      gcongr
      linarith
    linarith [hsx.2.1]
  have hy'_le : implicitCurve K L x' ≤ Y0 := by
    dsimp [Y0]
    have hpow : (x' + (L : ℝ)) ^ L ≤ (X0 + (L : ℝ)) ^ L := by gcongr
    linarith [hsx'.2.1]
  -- Lower bound `|B_K(y') - B_K(y)| ≥ |y' - y| / (Y0 + K)` via 1D MVT on `logBlockSum K`!
  have hmvt_bound : |implicitCurve K L x' - implicitCurve K L x| / (Y0 + (K : ℝ)) ≤
      |logBlockSum K (implicitCurve K L x') - logBlockSum K (implicitCurve K L x)| := by
    set y1 := min (implicitCurve K L x') (implicitCurve K L x)
    set y2 := max (implicitCurve K L x') (implicitCurve K L x)
    have hy1_ge : 1 ≤ y1 := le_min hsx'.1 hsx.1
    have hy2_le : y2 ≤ Y0 := max_le hy'_le hy_le
    rcases eq_or_lt_of_le (min_le_max (a := implicitCurve K L x') (b := implicitCurve K L x)) with
      heq_y | hlt_y
    · have heq' : implicitCurve K L x' = implicitCurve K L x := by
        have h1 : y1 ≤ implicitCurve K L x' := min_le_left _ _
        have h2 : implicitCurve K L x' ≤ y2 := le_max_left _ _
        have h3 : y1 ≤ implicitCurve K L x := min_le_right _ _
        have h4 : implicitCurve K L x ≤ y2 := le_max_right _ _
        linarith
      simp [heq']
    · have hc : ContinuousOn (logBlockSum K) (Icc y1 y2) :=
        (continuousOn_logBlockSum K).mono fun z hz => mem_Ioi.mpr (by linarith [hz.1])
      have hd : ∀ z ∈ Ioo y1 y2, HasDerivAt (logBlockSum K) (invBlockSum K z) z :=
        fun z hz => hasDerivAt_logBlockSum K (by linarith [hz.1])
      obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope (logBlockSum K) (invBlockSum K)
        hlt_y hc hd
      have hc_pos : 0 < c := by linarith [hcIoo.1]
      have hc_le : c ≤ Y0 := by linarith [hcIoo.2]
      have hinv_ge : (1 : ℝ) / (Y0 + (K : ℝ)) ≤ invBlockSum K c := by
        unfold invBlockSum
        have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0]
        have hrest : 0 ≤ ∑ j ∈ (Finset.range K).erase 0, (1 : ℝ) / (c + (j : ℝ)) :=
          Finset.sum_nonneg fun j _ => by positivity
        have hfirst : (1 : ℝ) / (Y0 + (K : ℝ)) ≤ (1 : ℝ) / (c + ((0 : ℕ) : ℝ)) := by
          rw [Nat.cast_zero, add_zero]
          refine one_div_le_one_div_of_le hc_pos ?_
          have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
          linarith
        linarith
      have hdiff_y : |implicitCurve K L x' - implicitCurve K L x| = y2 - y1 := by
        dsimp only [y1, y2]
        rcases le_total (implicitCurve K L x') (implicitCurve K L x) with hle | hge
        · rw [abs_of_nonpos (by linarith), min_eq_left hle, max_eq_right hle]; ring
        · rw [abs_of_nonneg (by linarith), min_eq_right hge, max_eq_left hge]
      have hdiff_B : |logBlockSum K (implicitCurve K L x') - logBlockSum K (implicitCurve K L x)| =
          logBlockSum K y2 - logBlockSum K y1 := by
        dsimp only [y1, y2]
        have hmonoB := (strictMonoOn_logBlockSum hK).monotoneOn
        rcases le_total (implicitCurve K L x') (implicitCurve K L x) with hle | hge
        · have hBle : logBlockSum K (implicitCurve K L x') ≤ logBlockSum K (implicitCurve K L x) :=
            hmonoB (mem_Ioi.mpr (by linarith [hsx'.1])) (mem_Ioi.mpr (by linarith [hsx.1])) hle
          rw [abs_of_nonpos (by linarith), min_eq_left hle, max_eq_right hle]; ring
        · have hBge : logBlockSum K (implicitCurve K L x) ≤ logBlockSum K (implicitCurve K L x') :=
            hmonoB (mem_Ioi.mpr (by linarith [hsx.1])) (mem_Ioi.mpr (by linarith [hsx'.1])) hge
          rw [abs_of_nonneg (by linarith), min_eq_right hge, max_eq_left hge]
      rw [hdiff_y, hdiff_B]
      have hy21_pos : 0 < y2 - y1 := by linarith
      have hBeq : logBlockSum K y2 - logBlockSum K y1 = invBlockSum K c * (y2 - y1) := by
        rw [hslope, div_mul_cancel₀ _ hy21_pos.ne']
      rw [hBeq, div_eq_mul_one_div, mul_comm (y2 - y1)]
      exact mul_le_mul_of_nonneg_right hinv_ge hy21_pos.le
  rw [hsx'.2.2, hsx.2.2] at hmvt_bound
  have hA_close := hδ₁ hdist1
  rw [Real.dist_eq] at hA_close
  have hlt_div : |implicitCurve K L x' - implicitCurve K L x| / (Y0 + (K : ℝ)) <
      ε / (Y0 + (K : ℝ)) := lt_of_le_of_lt hmvt_bound hA_close
  rwa [div_lt_div_iff_of_pos_right hYK_pos] at hlt_div

/-- First derivative of `implicitCurve K L` at every `x > 1`:
`g'(x) = invBlockSum L x / invBlockSum K (g x)`. -/
lemma hasDerivAt_implicitCurve {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (implicitCurve K L)
      (invBlockSum L x / invBlockSum K (implicitCurve K L x)) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsx := implicitCurve_spec hK hKL (le_of_lt hx)
  have hy_pos : 0 < implicitCurve K L x := by linarith [hsx.1]
  have hnum : Tendsto (slope (logBlockSum L) x) (𝓝[≠] x) (𝓝 (invBlockSum L x)) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_logBlockSum L (by linarith))
  have hg_nhds : Tendsto (implicitCurve K L) (𝓝[≠] x) (𝓝[≠] (implicitCurve K L x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_implicitCurve hK hKL hx).tendsto.mono_left nhdsWithin_le_nhds) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_gt_nhds hx] with x' hx'1 hx'ne
    simp only [mem_compl_singleton_iff] at hx'ne ⊢
    intro heq
    exact hx'ne ((strictMonoOn_implicitCurve hK hKL).injOn
      (mem_Ici.mpr (le_of_lt hx'1)) (mem_Ici.mpr (le_of_lt hx)) heq)
  have hden : Tendsto (fun x' => slope (logBlockSum K) (implicitCurve K L x) (implicitCurve K L x'))
      (𝓝[≠] x) (𝓝 (invBlockSum K (implicitCurve K L x))) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_logBlockSum K hy_pos)).comp hg_nhds
  have hden_ne : invBlockSum K (implicitCurve K L x) ≠ 0 := (invBlockSum_pos hK hy_pos).ne'
  have hquot := hnum.div hden hden_ne
  refine hquot.congr' ?_
  rw [eventuallyEq_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds hx] with x' hx'1 hx'ne
  simp only [mem_compl_singleton_iff] at hx'ne
  have hsx' := implicitCurve_spec hK hKL (le_of_lt hx'1)
  have hy'ne : implicitCurve K L x' ≠ implicitCurve K L x := fun heq =>
    hx'ne ((strictMonoOn_implicitCurve hK hKL).injOn
      (mem_Ici.mpr (le_of_lt hx'1)) (mem_Ici.mpr (le_of_lt hx)) heq)
  have hxdiff : x' - x ≠ 0 := sub_ne_zero.mpr hx'ne
  have hydiff : implicitCurve K L x' - implicitCurve K L x ≠ 0 := sub_ne_zero.mpr hy'ne
  simp only [Pi.div_apply, slope_def_field]
  rw [hsx'.2.2, hsx.2.2]
  have hA_ne_or : logBlockSum L x' - logBlockSum L x ≠ 0 := by
    intro h0
    have heqA : logBlockSum L x' = logBlockSum L x := sub_eq_zero.mp h0
    exact hx'ne ((strictMonoOn_logBlockSum (by omega)).injOn
      (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) heqA)
  field_simp [hxdiff, hydiff, hA_ne_or]

/-- First derivative function `implicitDeriv K L x = A_L'(x) / B_K'(g(x))`. -/
noncomputable def implicitDeriv (K L : ℕ) (x : ℝ) : ℝ :=
  invBlockSum L x / invBlockSum K (implicitCurve K L x)

/-- Second derivative of `implicitCurve K L` is strictly positive on `x ≥ 2 L^2` (`1 ≤ K < L`),
so `implicitDeriv K L` is strictly increasing on `[2 L^2, ∞)`. -/
lemma strictMonoOn_implicitDeriv {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L) :
    StrictMonoOn (implicitDeriv K L) (Ici (2 * (L : ℝ) ^ 2)) := by
  have hL2 : 2 ≤ L := by omega
  have h2L2_gt_one : (1 : ℝ) < 2 * (L : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    nlinarith
  have hhasDeriv2 : ∀ x : ℝ, 2 * (L : ℝ) ^ 2 ≤ x →
      ∃ d2 : ℝ, 0 < d2 ∧ HasDerivAt (implicitDeriv K L) d2 x := by
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le h2L2_gt_one hx
    have hx0 : 0 < x := by linarith
    have hsx := implicitCurve_spec hK hKL (le_of_lt hx1)
    have hy0 : 0 < implicitCurve K L x := by linarith [hsx.1]
    have hdA : HasDerivAt (invBlockSum L) (-invSqBlockSum L x) x :=
      hasDerivAt_invBlockSum L hx0
    have hdg : HasDerivAt (implicitCurve K L) (implicitDeriv K L x) x :=
      hasDerivAt_implicitCurve hK hKL hx1
    have hdB : HasDerivAt (fun t => invBlockSum K (implicitCurve K L t))
        ((-invSqBlockSum K (implicitCurve K L x)) * implicitDeriv K L x) x :=
      (hasDerivAt_invBlockSum K hy0).comp x hdg
    have hB_pos : 0 < invBlockSum K (implicitCurve K L x) := invBlockSum_pos hK hy0
    have hquot := hdA.div hdB hB_pos.ne'
    refine ⟨_, ?_, hquot⟩
    -- Positivity of numerator:
    -- `(-A_2) * B_1 - A_1 * ((-B_2) * (A_1 / B_1)) = (A_1^2 * B_2 - A_2 * B_1^2) / B_1`
    have hcs := sq_invBlockSum_le_mul_invSqBlockSum K hy0
    have hunif := mul_invSqBlockSum_lt_sq_invBlockSum hL2 hx
    have hKL_R : (K : ℝ) ≤ (L : ℝ) - 1 := by
      have : K + 1 ≤ L := by omega
      have hcast : (K : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hB2_pos : 0 < invSqBlockSum K (implicitCurve K L x) := invSqBlockSum_pos hK hy0
    have hA2_pos : 0 < invSqBlockSum L x := invSqBlockSum_pos (by omega) hx0
    have hB_bound : invBlockSum K (implicitCurve K L x) ^ 2 ≤
        ((L : ℝ) - 1) * invSqBlockSum K (implicitCurve K L x) :=
      hcs.trans (mul_le_mul_of_nonneg_right hKL_R hB2_pos.le)
    -- Cross-multiply `hB_bound` (by `invSqBlockSum L x > 0`) and `hunif` (by `invSqBlockSum K y > 0`)!
    have h1 : invSqBlockSum L x * invBlockSum K (implicitCurve K L x) ^ 2 ≤
        invSqBlockSum L x * (((L : ℝ) - 1) * invSqBlockSum K (implicitCurve K L x)) :=
      mul_le_mul_of_nonneg_left hB_bound hA2_pos.le
    have h2 : (((L : ℝ) - 1) * invSqBlockSum L x) * invSqBlockSum K (implicitCurve K L x) <
        invBlockSum L x ^ 2 * invSqBlockSum K (implicitCurve K L x) :=
      mul_lt_mul_of_pos_right hunif hB2_pos
    have hcross : invSqBlockSum L x * invBlockSum K (implicitCurve K L x) ^ 2 <
        invBlockSum L x ^ 2 * invSqBlockSum K (implicitCurve K L x) := by
      linarith
    have hnum_eq : (-invSqBlockSum L x * invBlockSum K (implicitCurve K L x) -
        invBlockSum L x * (-invSqBlockSum K (implicitCurve K L x) * implicitDeriv K L x)) =
        (invBlockSum L x ^ 2 * invSqBlockSum K (implicitCurve K L x) -
          invSqBlockSum L x * invBlockSum K (implicitCurve K L x) ^ 2) /
          invBlockSum K (implicitCurve K L x) := by
      unfold implicitDeriv
      field_simp [hB_pos.ne']
      ring
    rw [hnum_eq]
    have hnum_pos : 0 < invBlockSum L x ^ 2 * invSqBlockSum K (implicitCurve K L x) -
        invSqBlockSum L x * invBlockSum K (implicitCurve K L x) ^ 2 := by linarith
    positivity
  have hcont : ContinuousOn (implicitDeriv K L) (Ici (2 * (L : ℝ) ^ 2)) := by
    intro x hx
    rcases hhasDeriv2 x (mem_Ici.mp hx) with ⟨d2, _, hd2⟩
    exact hd2.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont ?_
  intro x hx
  rw [interior_Ici] at hx
  rcases hhasDeriv2 x (le_of_lt hx) with ⟨d2, hd2_pos, hd2⟩
  rw [hd2.deriv]
  exact hd2_pos

/-- **Strict Secant-Slope Increase for Positive Integer Solutions on `x ≥ 2 L^2`:**
If `(x₁, y₁), (x₂, y₂), (x₃, y₃)` are positive solutions to
`∏ ℓ < L, (x + ℓ) = ∏ k < K, (y + k)` (`1 ≤ K < L`) with `2 * L^2 ≤ x₁ < x₂ < x₃`, then
`(y₂ - y₁) * (x₃ - x₂) < (y₃ - y₂) * (x₂ - x₁)`. -/
lemma secant_cross_mul_lt_of_solutions {K L : ℕ} (hK : 1 ≤ K) (hKL : K < L)
    {x1 y1 x2 y2 x3 y3 : ℕ}
    (hx1_ge : 2 * L ^ 2 ≤ x1) (hx12 : x1 < x2) (hx23 : x2 < x3)
    (hy1 : 1 ≤ y1) (hy2 : 1 ≤ y2) (hy3 : 1 ≤ y3)
    (hsol1 : (∏ j ∈ Finset.range L, (x1 + j)) = ∏ j ∈ Finset.range K, (y1 + j))
    (hsol2 : (∏ j ∈ Finset.range L, (x2 + j)) = ∏ j ∈ Finset.range K, (y2 + j))
    (hsol3 : (∏ j ∈ Finset.range L, (x3 + j)) = ∏ j ∈ Finset.range K, (y3 + j)) :
    (y2 - y1) * (x3 - x2) < (y3 - y2) * (x2 - x1) := by
  have hL2 : 2 ≤ L := by omega
  have hx1_pos : 1 ≤ x1 := by
    have h8 : 8 ≤ 2 * L ^ 2 := by nlinarith
    omega
  -- Helper converting `∏ (x + j) = ∏ (y + j)` to `implicitCurve K L x = y`
  have to_curve : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y →
      (∏ j ∈ Finset.range L, (x + j)) = (∏ j ∈ Finset.range K, (y + j)) →
      implicitCurve K L (x : ℝ) = (y : ℝ) := by
    intro x y hx hy hsol
    refine implicitCurve_unique hK hKL (by exact_mod_cast hx) (by positivity) ?_
    unfold logBlockSum
    have hlog_prod : ∀ (M m : ℕ), 1 ≤ m →
        (∑ j ∈ Finset.range M, Real.log ((m : ℝ) + (j : ℝ))) =
          Real.log ((∏ j ∈ Finset.range M, (m + j) : ℕ) : ℝ) := by
      intro M m hm
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      · intro j _
        have : 1 ≤ m + j := by omega
        exact_mod_cast (show m + j ≠ 0 by omega)
    rw [hlog_prod K y hy, hlog_prod L x hx, hsol]
  have hg1 := to_curve hx1_pos hy1 hsol1
  have hg2 := to_curve (by omega) hy2 hsol2
  have hg3 := to_curve (by omega) hy3 hsol3
  have hx1R_ge : 2 * (L : ℝ) ^ 2 ≤ (x1 : ℝ) := by exact_mod_cast hx1_ge
  have hx12R : (x1 : ℝ) < (x2 : ℝ) := by exact_mod_cast hx12
  have hx23R : (x2 : ℝ) < (x3 : ℝ) := by exact_mod_cast hx23
  have h2L2_gt1 : (1 : ℝ) < 2 * (L : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    nlinarith
  have hcont12 : ContinuousOn (implicitCurve K L) (Icc (x1 : ℝ) (x2 : ℝ)) :=
    fun z hz => (continuousAt_implicitCurve hK hKL (by linarith [hz.1])).continuousWithinAt
  have hder12 : ∀ z ∈ Ioo (x1 : ℝ) (x2 : ℝ),
      HasDerivAt (implicitCurve K L) (implicitDeriv K L z) z :=
    fun z hz => hasDerivAt_implicitCurve hK hKL (by linarith [hz.1])
  obtain ⟨c1, hc1, hsl1⟩ := exists_hasDerivAt_eq_slope (implicitCurve K L) (implicitDeriv K L)
    hx12R hcont12 hder12
  have hcont23 : ContinuousOn (implicitCurve K L) (Icc (x2 : ℝ) (x3 : ℝ)) :=
    fun z hz => (continuousAt_implicitCurve hK hKL (by linarith [hz.1])).continuousWithinAt
  have hder23 : ∀ z ∈ Ioo (x2 : ℝ) (x3 : ℝ),
      HasDerivAt (implicitCurve K L) (implicitDeriv K L z) z :=
    fun z hz => hasDerivAt_implicitCurve hK hKL (by linarith [hz.1])
  obtain ⟨c2, hc2, hsl2⟩ := exists_hasDerivAt_eq_slope (implicitCurve K L) (implicitDeriv K L)
    hx23R hcont23 hder23
  have hlt_deriv : implicitDeriv K L c1 < implicitDeriv K L c2 :=
    strictMonoOn_implicitDeriv hK hKL
      (mem_Ici.mpr (by linarith [hc1.1]))
      (mem_Ici.mpr (by linarith [hc1.1, hc1.2, hc2.1]))
      (by linarith [hc1.2, hc2.1])
  rw [hsl1, hsl2, hg1, hg2, hg3] at hlt_deriv
  have hy12 : y1 < y2 := by
    have hltR : (y1 : ℝ) < (y2 : ℝ) := by
      rw [← hg1, ← hg2]
      exact strictMonoOn_implicitCurve hK hKL (mem_Ici.mpr (by linarith))
        (mem_Ici.mpr (by linarith)) hx12R
    exact_mod_cast hltR
  have hy23 : y2 < y3 := by
    have hltR : (y2 : ℝ) < (y3 : ℝ) := by
      rw [← hg2, ← hg3]
      exact strictMonoOn_implicitCurve hK hKL (mem_Ici.mpr (by linarith))
        (mem_Ici.mpr (by linarith)) hx23R
    exact_mod_cast hltR
  have hd12 : (0 : ℝ) < (x2 : ℝ) - (x1 : ℝ) := by linarith
  have hd23 : (0 : ℝ) < (x3 : ℝ) - (x2 : ℝ) := by linarith
  rw [div_lt_div_iff₀ hd12 hd23] at hlt_deriv
  have hcast : (((y2 - y1) * (x3 - x2) : ℕ) : ℝ) < (((y3 - y2) * (x2 - x1) : ℕ) : ℝ) := by
    push_cast [le_of_lt hy12, le_of_lt hy23, le_of_lt hx12, le_of_lt hx23]
    exact hlt_deriv
  exact_mod_cast hcast

/-! ## Jarník Secant-Step Pigeonhole Theorem (`jarnik_consecutive_prod_solutions_bound`) -/

/-- If `1 ≤ x`, `1 ≤ y ≤ Z`, `1 ≤ K < L`, and `∏ ℓ < L, (x + ℓ) = ∏ k < K, (y + k)`, then
`x ≤ Z + L` and `y` is uniquely determined by `x`. -/
lemma solution_x_le_and_y_unique {K L Z x y : ℕ} (hK : 1 ≤ K) (hKL : K < L)
    (_hx : 1 ≤ x) (hy : 1 ≤ y) (hyZ : y ≤ Z)
    (hsol : (∏ j ∈ Finset.range L, (x + j)) = ∏ j ∈ Finset.range K, (y + j)) :
    x ≤ Z + L ∧ ∀ y' : ℕ, 1 ≤ y' →
      (∏ j ∈ Finset.range L, (x + j)) = (∏ j ∈ Finset.range K, (y' + j)) → y' = y := by
  constructor
  · by_contra hgt
    have hx_gt : y + K ≤ x := by omega
    have h1 : (∏ j ∈ Finset.range K, (y + j)) < ∏ j ∈ Finset.range K, (x + j) := by
      have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
      have hlt0 : y + 0 < x + 0 := by omega
      have hle_rest : (∏ j ∈ (Finset.range K).erase 0, (y + j)) ≤
          ∏ j ∈ (Finset.range K).erase 0, (x + j) :=
        Finset.prod_le_prod fun j _ => by omega
      have hpos_rest : 0 < ∏ j ∈ (Finset.range K).erase 0, (x + j) :=
        Finset.prod_pos fun j _ => by omega
      calc (y + 0) * ∏ j ∈ (Finset.range K).erase 0, (y + j)
          ≤ (y + 0) * ∏ j ∈ (Finset.range K).erase 0, (x + j) := Nat.mul_le_mul_left _ hle_rest
      _ < (x + 0) * ∏ j ∈ (Finset.range K).erase 0, (x + j) :=
          Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest
    have h2 : (∏ j ∈ Finset.range K, (x + j)) ≤ ∏ j ∈ Finset.range L, (x + j) := by
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono (le_of_lt hKL)) ?_
      intro j _ _; omega
    omega
  · intro y' hy' hsol'
    have heq : (∏ j ∈ Finset.range K, (y' + j)) = ∏ j ∈ Finset.range K, (y + j) :=
      hsol'.symm.trans hsol
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      have hstrict : (∏ j ∈ Finset.range K, (y' + j)) < ∏ j ∈ Finset.range K, (y + j) := by
        rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
        have hle_rest : (∏ j ∈ (Finset.range K).erase 0, (y' + j)) ≤
            ∏ j ∈ (Finset.range K).erase 0, (y + j) :=
          Finset.prod_le_prod fun j _ => by omega
        have hpos_rest : 0 < ∏ j ∈ (Finset.range K).erase 0, (y + j) :=
          Finset.prod_pos fun j _ => by omega
        calc (y' + 0) * ∏ j ∈ (Finset.range K).erase 0, (y' + j)
            ≤ (y' + 0) * ∏ j ∈ (Finset.range K).erase 0, (y + j) := Nat.mul_le_mul_left _ hle_rest
        _ < (y + 0) * ∏ j ∈ (Finset.range K).erase 0, (y + j) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
      omega
    · have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      have hstrict : (∏ j ∈ Finset.range K, (y + j)) < ∏ j ∈ Finset.range K, (y' + j) := by
        rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
        have hle_rest : (∏ j ∈ (Finset.range K).erase 0, (y + j)) ≤
            ∏ j ∈ (Finset.range K).erase 0, (y' + j) :=
          Finset.prod_le_prod fun j _ => by omega
        have hpos_rest : 0 < ∏ j ∈ (Finset.range K).erase 0, (y' + j) :=
          Finset.prod_pos fun j _ => by omega
        calc (y + 0) * ∏ j ∈ (Finset.range K).erase 0, (y + j)
            ≤ (y + 0) * ∏ j ∈ (Finset.range K).erase 0, (y' + j) := Nat.mul_le_mul_left _ hle_rest
        _ < (y' + 0) * ∏ j ∈ (Finset.range K).erase 0, (y' + j) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
      omega

/-- Telescoping sum of differences `∑ i < m, (f (i + 1) - f i) = f m - f 0` for monotone `f`. -/
lemma sum_range_sub_of_mono {f : ℕ → ℕ} (m : ℕ) (hmono : ∀ i < m, f i ≤ f (i + 1)) :
    (∑ i ∈ Finset.range m, (f (i + 1) - f i)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hmono i (by omega))]
    have h0m : f 0 ≤ f m := by
      clear ih
      induction m with
      | zero => exact le_rfl
      | succ k ihk =>
        exact (ihk (fun i hi => hmono i (by omega))).trans (hmono k (by omega))
    have hm1 : f m ≤ f (m + 1) := hmono m (Nat.lt_succ_self m)
    omega

/-- **Elementary Jarník Secant-Slope Replacement of Castryck–Cluckers–Dittmann–Nguyen (`Lemma 6.5`):**
For all `1 ≤ K < L` and `1 ≤ Z`, the finite set of positive integer solutions `(x, y)` with
`1 ≤ x ≤ Z + L`, `1 ≤ y ≤ Z`, and `∏ ℓ < L, (x + ℓ) = ∏ k < K, (y + k)` has cardinality at most
`2 * L ^ 2 + 2 * (⌊((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2`. -/
theorem jarnik_consecutive_prod_solutions_bound {K L Z : ℕ} (hK : 1 ≤ K) (hKL : K < L) :
    (((Finset.Icc 1 (Z + L)) ×ˢ (Finset.Icc 1 Z)).filter fun p : ℕ × ℕ =>
      (∏ j ∈ Finset.range L, (p.1 + j)) = ∏ j ∈ Finset.range K, (p.2 + j)).card ≤
    2 * L ^ 2 + 2 * (⌊((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1) ^ 2 := by
  let S := ((Finset.Icc 1 (Z + L)) ×ˢ (Finset.Icc 1 Z)).filter fun p : ℕ × ℕ =>
    (∏ j ∈ Finset.range L, (p.1 + j)) = ∏ j ∈ Finset.range K, (p.2 + j)
  let S_small := S.filter fun p => p.1 < 2 * L ^ 2
  let S_large := S.filter fun p => ¬ (p.1 < 2 * L ^ 2)
  have hpart : S_small.card + S_large.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1 < 2 * L ^ 2)
  -- `S` has unique `y` per `x`, so `Prod.fst` is injective on `S`!
  have hfst_inj : ∀ p1 ∈ S, ∀ p2 ∈ S, p1.1 = p2.1 → p1 = p2 := by
    intro p1 hp1 p2 hp2 hxeq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
    have huniq := (solution_x_le_and_y_unique hK hKL hp1.1.1.1 hp1.1.2.1 hp1.1.2.2 hp1.2).2
    have hyeq : p2.2 = p1.2 := huniq p2.2 hp2.1.2.1 (by rw [hxeq]; exact hp2.2)
    exact Prod.ext hxeq hyeq.symm
  -- 1. `S_small.card ≤ 2 * L^2` via `Prod.fst : S_small → Finset.range (2 * L^2)`
  have hsmall_le : S_small.card ≤ 2 * L ^ 2 := by
    calc S_small.card ≤ (Finset.range (2 * L ^ 2)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            have hp' : p ∈ S_small := hp
            simp only [S_small, Finset.mem_filter] at hp'
            exact Finset.mem_range.mpr hp'.2
          · intro p1 hp1 p2 hp2 heq
            have hp1' : p1 ∈ S := (Finset.mem_filter.mp hp1).1
            have hp2' : p2 ∈ S := (Finset.mem_filter.mp hp2).1
            exact hfst_inj p1 hp1' p2 hp2' heq
    _ = 2 * L ^ 2 := Finset.card_range _
  -- 2. `S_large.card ≤ 2 * T^2` via Jarník secant-slope pigeonhole!
  let T : ℕ := ⌊((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1
  have hlarge_le : S_large.card ≤ 2 * T ^ 2 := by
    let Xset : Finset ℕ := S_large.image Prod.fst
    have hcard_X : S_large.card = Xset.card := by
      symm
      refine Finset.card_image_of_injOn ?_
      intro p1 hp1 p2 hp2 heq
      exact hfst_inj p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 heq
    rw [hcard_X]
    set M := Xset.card
    by_cases hM : M ≤ 1
    · have hT1 : 1 ≤ T := by dsimp [T]; omega
      nlinarith
    have hM2 : 2 ≤ M := by omega
    -- Enumerate `Xset` in strictly increasing order `x 0 < x 1 < ... < x (M - 1)`
    let x : Fin M → ℕ := fun i => Xset.orderEmbOfFin rfl i
    -- For each `i : Fin M`, pick the unique `(x i, y i) ∈ S_large`
    have hex_y : ∀ i : Fin M, ∃ y : ℕ, (x i, y) ∈ S_large := by
      intro i
      have hxi : x i ∈ Xset := Xset.orderEmbOfFin_mem rfl i
      rcases Finset.mem_image.mp hxi with ⟨⟨px, py⟩, hp, hpx⟩
      dsimp only at hpx
      subst hpx
      exact ⟨py, hp⟩
    let y : Fin M → ℕ := fun i => Classical.choose (hex_y i)
    have hy_mem : ∀ i : Fin M, (x i, y i) ∈ S_large := fun i => Classical.choose_spec (hex_y i)
    have hx_strict : StrictMono x := (Xset.orderEmbOfFin rfl).strictMono
    -- Every `(x i, y i)` satisfies `2 * L^2 ≤ x i ≤ Z + L`, `1 ≤ y i ≤ Z`, and the product equation
    have hprop : ∀ i : Fin M,
        2 * L ^ 2 ≤ x i ∧ x i ≤ Z + L ∧ 1 ≤ y i ∧ y i ≤ Z ∧
        (∏ j ∈ Finset.range L, (x i + j)) = ∏ j ∈ Finset.range K, (y i + j) := by
      intro i
      have hm := hy_mem i
      simp only [S_large, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
      exact ⟨by omega, hm.1.1.1.2, hm.1.1.2.1, hm.1.1.2.2, hm.1.2⟩
    -- Also `y` is strictly increasing!
    have hy_strict : ∀ {i j : Fin M}, i < j → y i < y j := by
      intro i j hij
      have hxi := hprop i
      have hxj := hprop j
      have hxij : x i < x j := hx_strict hij
      by_contra hnot
      have hge : y j ≤ y i := by omega
      have h1 : (∏ l ∈ Finset.range K, (y j + l)) ≤ ∏ l ∈ Finset.range K, (y i + l) :=
        Finset.prod_le_prod fun l _ => by omega
      have h0 : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr (by omega)
      have h2 : (∏ l ∈ Finset.range L, (x i + l)) < ∏ l ∈ Finset.range L, (x j + l) := by
        rw [← Finset.mul_prod_erase _ _ h0, ← Finset.mul_prod_erase _ _ h0]
        have hle_rest : (∏ l ∈ (Finset.range L).erase 0, (x i + l)) ≤
            ∏ l ∈ (Finset.range L).erase 0, (x j + l) :=
          Finset.prod_le_prod fun l _ => by omega
        have hpos_rest : 0 < ∏ l ∈ (Finset.range L).erase 0, (x j + l) :=
          Finset.prod_pos fun l _ => by omega
        calc (x i + 0) * ∏ l ∈ (Finset.range L).erase 0, (x i + l)
            ≤ (x i + 0) * ∏ l ∈ (Finset.range L).erase 0, (x j + l) := Nat.mul_le_mul_left _ hle_rest
        _ < (x j + 0) * ∏ l ∈ (Finset.range L).erase 0, (x j + l) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hpos_rest
      omega
    -- Define reduced coprime step vectors `(ã r, b̃ r)` for `r : Fin (M - 1)`
    let dx : Fin (M - 1) → ℕ := fun r =>
      x ⟨r.1 + 1, by omega⟩ - x ⟨r.1, by omega⟩
    let dy : Fin (M - 1) → ℕ := fun r =>
      y ⟨r.1 + 1, by omega⟩ - y ⟨r.1, by omega⟩
    let redDir : Fin (M - 1) → ℕ × ℕ := fun r =>
      (dx r / Nat.gcd (dx r) (dy r), dy r / Nat.gcd (dx r) (dy r))
    have hdx_pos : ∀ r : Fin (M - 1), 1 ≤ dx r := by
      intro r
      have hlt : x ⟨r.1, by omega⟩ < x ⟨r.1 + 1, by omega⟩ :=
        hx_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
      dsimp [dx]; omega
    have hdy_pos : ∀ r : Fin (M - 1), 1 ≤ dy r := by
      intro r
      have hlt : y ⟨r.1, by omega⟩ < y ⟨r.1 + 1, by omega⟩ :=
        hy_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
      dsimp [dy]; omega
    have hred_pos : ∀ r : Fin (M - 1), 1 ≤ (redDir r).1 ∧ 1 ≤ (redDir r).2 := by
      intro r
      have hgx : Nat.gcd (dx r) (dy r) ≤ dx r :=
        Nat.le_of_dvd (by have := hdx_pos r; omega) (Nat.gcd_dvd_left _ _)
      have hgy : Nat.gcd (dx r) (dy r) ≤ dy r :=
        Nat.le_of_dvd (by have := hdy_pos r; omega) (Nat.gcd_dvd_right _ _)
      have hg0 : 0 < Nat.gcd (dx r) (dy r) :=
        Nat.gcd_pos_of_pos_left _ (by have := hdx_pos r; omega)
      exact ⟨Nat.div_pos hgx hg0, Nat.div_pos hgy hg0⟩
    -- Consecutive slopes strictly increase: `dy r * dx (r+1) < dy (r+1) * dx r`, hence by induction
    -- `r < s → dy r * dx s < dy s * dx r`!
    have hslope_step : ∀ (r : ℕ) (hr : r + 1 < M - 1),
        dy ⟨r, by omega⟩ * dx ⟨r + 1, by omega⟩ <
          dy ⟨r + 1, by omega⟩ * dx ⟨r, by omega⟩ := by
      intro r hr
      dsimp only [dx, dy]
      let i0 : Fin M := ⟨r, by omega⟩
      let i1 : Fin M := ⟨r + 1, by omega⟩
      let i2 : Fin M := ⟨r + 2, by omega⟩
      exact secant_cross_mul_lt_of_solutions hK hKL (hprop i0).1
        (hx_strict (show i0 < i1 from Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
        (hx_strict (show i1 < i2 from Fin.mk_lt_mk.mpr (Nat.lt_succ_self (r + 1))))
        (hprop i0).2.2.1 (hprop i1).2.2.1 (hprop i2).2.2.1
        (hprop i0).2.2.2.2 (hprop i1).2.2.2.2 (hprop i2).2.2.2.2
    have hslope_mono : ∀ {r s : Fin (M - 1)}, r < s →
        dy r * dx s < dy s * dx r := by
      intro ⟨r, hr⟩ ⟨s, hs⟩ hrs
      have hrs' : r < s := Fin.mk_lt_mk.mp hrs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hrs'
      clear hrs hrs'
      induction k with
      | zero =>
        exact hslope_step r hs
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hslope_step (r + k + 1) hs
        -- Cross-multiply `dy r * dx (r+k+1) < dy (r+k+1) * dx r` and
        -- `dy (r+k+1) * dx (r+k+2) < dy (r+k+2) * dx (r+k+1)` (all terms `≥ 1`)!
        have hp1 : 0 < dy ⟨r + k + 1, by omega⟩ := by have := hdy_pos ⟨r + k + 1, by omega⟩; omega
        have hp2 : 0 < dx ⟨r + k + 1, by omega⟩ := by have := hdx_pos ⟨r + k + 1, by omega⟩; omega
        have hp3 : 0 < dx ⟨r + k + 2, by omega⟩ := by have := hdx_pos ⟨r + k + 2, by omega⟩; omega
        have hmul1 : (dy ⟨r, hr⟩ * dx ⟨r + k + 1, by omega⟩) * dx ⟨r + k + 2, by omega⟩ <
            (dy ⟨r + k + 1, by omega⟩ * dx ⟨r, hr⟩) * dx ⟨r + k + 2, by omega⟩ :=
          Nat.mul_lt_mul_of_pos_right h1 hp3
        have hmul2 : (dy ⟨r + k + 1, by omega⟩ * dx ⟨r + k + 2, by omega⟩) * dx ⟨r, hr⟩ <
            (dy ⟨r + k + 2, by omega⟩ * dx ⟨r + k + 1, by omega⟩) * dx ⟨r, hr⟩ :=
          Nat.mul_lt_mul_of_pos_right h2 (by have := hdx_pos ⟨r, hr⟩; omega)
        have hcomb : (dy ⟨r, hr⟩ * dx ⟨r + k + 2, by omega⟩) * dx ⟨r + k + 1, by omega⟩ <
            (dy ⟨r + k + 2, by omega⟩ * dx ⟨r, hr⟩) * dx ⟨r + k + 1, by omega⟩ := by
          nlinarith
        exact lt_of_mul_lt_mul_right hcomb (Nat.zero_le _)
    -- Therefore `redDir : Fin (M - 1) → ℕ × ℕ` is INJECTIVE!
    have hred_inj : Function.Injective redDir := by
      intro r s heq
      by_contra hne
      have hcross_eq : dy r * dx s = dy s * dx r := by
        have h1 : (redDir r).1 = (redDir s).1 := congrArg Prod.fst heq
        have h2 : (redDir r).2 = (redDir s).2 := congrArg Prod.snd heq
        set gr := Nat.gcd (dx r) (dy r)
        set gs := Nat.gcd (dx s) (dy s)
        have hdxr : dx r = (redDir r).1 * gr :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hdyr : dy r = (redDir r).2 * gr :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        have hdxs : dx s = (redDir s).1 * gs :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have hdys : dy s = (redDir s).2 * gs :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        rw [hdxr, hdyr, hdxs, hdys, h1, h2]
        ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hslope_mono hlt; omega
      · have := hslope_mono hgt; omega
    -- Bound the sum of reduced coordinates: `∑ r, ((redDir r).1 + (redDir r).2) ≤ 2 * Z + L`
    have hsum_le : (∑ r : Fin (M - 1), ((redDir r).1 + (redDir r).2)) ≤ 2 * Z + L := by
      have hle_raw : (∑ r : Fin (M - 1), ((redDir r).1 + (redDir r).2)) ≤
          ∑ r : Fin (M - 1), (dx r + dy r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)
      -- Telescope `∑ r : Fin (M - 1), dx r` and `∑ r : Fin (M - 1), dy r`
      let fx : ℕ → ℕ := fun i => if h : i < M then x ⟨i, h⟩ else x ⟨M - 1, by omega⟩
      let fy : ℕ → ℕ := fun i => if h : i < M then y ⟨i, h⟩ else y ⟨M - 1, by omega⟩
      have htel_x' : (∑ r : Fin (M - 1), dx r) ≤ Z + L := by
        have hconv : (∑ r : Fin (M - 1), dx r) =
            ∑ i ∈ Finset.range (M - 1), (fx (i + 1) - fx i) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr1 : r.1 + 1 < M := by omega
          have hr0 : r.1 < M := by omega
          simp [dx, fx, hr1, hr0]
        rw [hconv, sum_range_sub_of_mono (M - 1)]
        · have hM1 : M - 1 < M := by omega
          have h0M : 0 < M := by omega
          simp only [fx, hM1, h0M, ↓reduceDIte]
          have hmax := (hprop ⟨M - 1, hM1⟩).2.1
          omega
        · intro i hi
          have hi1 : i + 1 < M := by omega
          have hi0 : i < M := by omega
          simp only [fx, hi1, hi0, ↓reduceDIte]
          exact le_of_lt (hx_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
      have htel_y' : (∑ r : Fin (M - 1), dy r) ≤ Z := by
        have hconv : (∑ r : Fin (M - 1), dy r) =
            ∑ i ∈ Finset.range (M - 1), (fy (i + 1) - fy i) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr1 : r.1 + 1 < M := by omega
          have hr0 : r.1 < M := by omega
          simp [dy, fy, hr1, hr0]
        rw [hconv, sum_range_sub_of_mono (M - 1)]
        · have hM1 : M - 1 < M := by omega
          have h0M : 0 < M := by omega
          simp only [fy, hM1, h0M, ↓reduceDIte]
          have hmax := (hprop ⟨M - 1, hM1⟩).2.2.2.1
          omega
        · intro i hi
          have hi1 : i + 1 < M := by omega
          have hi0 : i < M := by omega
          simp only [fy, hi1, hi0, ↓reduceDIte]
          exact le_of_lt (hy_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
      have hsum_split : (∑ r : Fin (M - 1), (dx r + dy r)) =
          (∑ r : Fin (M - 1), dx r) + (∑ r : Fin (M - 1), dy r) :=
        Finset.sum_add_distrib
      omega
    -- Partition `Finset.univ : Finset (Fin (M - 1))` at coordinate-sum threshold `T`
    let U_small := (Finset.univ : Finset (Fin (M - 1))).filter
      fun r => (redDir r).1 + (redDir r).2 ≤ T
    let U_large := (Finset.univ : Finset (Fin (M - 1))).filter
      fun r => ¬ ((redDir r).1 + (redDir r).2 ≤ T)
    have hU_part : U_small.card + U_large.card = M - 1 := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (M - 1))))
        (p := fun r => (redDir r).1 + (redDir r).2 ≤ T)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      exact hp
    have hU_small_le : U_small.card ≤ T ^ 2 := by
      calc U_small.card ≤ ((Finset.Icc 1 T) ×ˢ (Finset.Icc 1 T)).card := by
            refine Finset.card_le_card_of_injOn redDir ?_ ?_
            · intro r hr
              have hr' : r ∈ U_small := hr
              simp only [U_small, Finset.mem_filter] at hr'
              have hpos := hred_pos r
              exact Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hpos.1, by omega⟩, Finset.mem_Icc.mpr ⟨hpos.2, by omega⟩⟩
            · intro r1 _ r2 _ heq
              exact hred_inj heq
      _ = T ^ 2 := by simp [sq]
    have hT_cube : 2 * Z + L < (T + 1) * T ^ 2 := by
      have hltR : ((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3) < (T : ℝ) := by
        dsimp [T]
        push_cast
        exact Nat.lt_floor_add_one _
      have hpow3 : (((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < (T : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hltR (by positivity) (by omega)
      have hrpow3 : (((2 * Z + L : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = ((2 * Z + L : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hrpow3] at hpow3
      have hnat3 : 2 * Z + L < T ^ 3 := by exact_mod_cast hpow3
      have h3le : T ^ 3 ≤ (T + 1) * T ^ 2 := by nlinarith
      omega
    have hU_large_lt : U_large.card < T ^ 2 := by
      by_contra hge
      have hge' : T ^ 2 ≤ U_large.card := by omega
      have hsum_U : (T + 1) * U_large.card ≤ ∑ r ∈ U_large, ((redDir r).1 + (redDir r).2) := by
        calc (T + 1) * U_large.card
            = ∑ _r ∈ U_large, (T + 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ U_large, ((redDir r).1 + (redDir r).2) := by
              refine Finset.sum_le_sum fun r hr => ?_
              simp only [U_large, Finset.mem_filter] at hr
              omega
      have hsub_all : (∑ r ∈ U_large, ((redDir r).1 + (redDir r).2)) ≤
          ∑ r : Fin (M - 1), ((redDir r).1 + (redDir r).2) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hchain : (T + 1) * T ^ 2 ≤ 2 * Z + L :=
        (Nat.mul_le_mul_left (T + 1) hge').trans (hsum_U.trans (hsub_all.trans hsum_le))
      omega
    omega
  calc S.card = S_small.card + S_large.card := hpart.symm
  _ ≤ 2 * L ^ 2 + 2 * T ^ 2 := Nat.add_le_add hsmall_le hlarge_le

end Erdos421Proofs
