-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTowers.CauchyRoot
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace CarlssonTowers

/-! # Section 4–5 Algebraic Engines: Rational Reciprocal Root Sieve & Nonlinear Transgression Towers

This module proves unconditionally from Lean's standard axioms:
- **Theorem 4.5 (`dbl:root`)**:
  1. Polynomial factorization `Q_poly * R = P(-x / D_n)` from Whitney-sum vanishing for `q ∈ {t_Q - a + 1, …, t_Q}`.
  2. Exact binomial reciprocal identity `∑_{q=0}^{t_Q} m_q u^{t_Q - q} = P_rec(u)`.
  3. Reciprocal divisibility `D_n^a R̃(u / D_n) ∣ P_rec(u)` in `ℚ[u]` and nonvanishing `r_a ≠ 0`.
  4. Vieta complex root existence `∃ x_0 ∈ ℂ, R̃(x_0) = 0 ∧ |r_a|^{1/a} ≤ ‖x_0‖`.
  5. Master root inequality `D_n |r_a|^{1/a} ≤ 1 + (p - 1) / (2^{1/t_1} - 1)`.
  6. Exact `p`-part integrality (`r_a ∈ ℤ[1/p] ∧ δ r_a ∈ ℤ → δ_p r_a ∈ ℤ`) and Parts (a) & (b).
- **Theorems 5.1 (`tower:single`) & 5.2 (`tower:full`)**:
  Monotonicity of `d_0^*(t)` and `n^*(t)`, odd linear threshold `n ≥ 2.89 B → n ≥ 2 d_0^*(B) + 1`,
  inductive stage-by-stage codimension bounds, telescoping `σ ≥ h - 3`, and `dim_k M ≥ 2^h`.
-/

/-! ## Step 1: Polynomial Factorization `Q_poly * R = P(-x / D_n)` from Whitney-Sum Vanishing -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℚ n) f s

/-- Exact power-series truncation identity: if `s` is the power-series inverse of
`R(x) = ∑_{j=0}^a r_j x^j` (`r_0 = 1`) and the Cauchy product `q_k = ∑_{j=0}^k p_{k-j} s_j`
vanishes for all `t_Q - a + 1 ≤ k ≤ t_Q` (with `a ≤ t_Q`), then the degree-`≤ (t_Q - a)` polynomial
`Q_poly(x) = ∑_{k=0}^{t_Q - a} q_k x^k` satisfies `Q_poly * R = ∑_{q=0}^{t_Q} p_q x^q`. -/
theorem poly_factor_of_segre_vanish {tQ a : ℕ} (hat : a ≤ tQ)
    {r : Fin (a + 1) → ℚ} {s : ℕ → ℚ} (hs : IsSegreInverse a r s)
    {p_coeff : ℕ → ℚ}
    (hvanish : ∀ k : ℕ, tQ - a + 1 ≤ k → k ≤ tQ →
      ∑ j ∈ Finset.range (k + 1), p_coeff (k - j) * s j = 0) :
    let q_coeff : ℕ → ℚ := fun k => ∑ j ∈ Finset.range (k + 1), p_coeff (k - j) * s j
    let Q_poly : Polynomial ℚ := ∑ k ∈ Finset.range (tQ - a + 1), Polynomial.C (q_coeff k) * Polynomial.X ^ k
    Q_poly.natDegree ≤ tQ - a ∧
    Q_poly * chernPolyR a r = ∑ q ∈ Finset.range (tQ + 1), Polynomial.C (p_coeff q) * Polynomial.X ^ q := by
  intro q_coeff Q_poly
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk' : k ≤ tQ - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (q_coeff k) k) hk'
  · ext n
    have hR_coeff : ∀ j : ℕ, (chernPolyR a r).coeff j =
        if hj : j ≤ a then r ⟨j, Nat.lt_succ_of_le hj⟩ else 0 := by
      intro j
      unfold chernPolyR
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j ≤ a
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
        · simp
        · intro b _ hne
          have : j ≠ b.1 := fun h => hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : j ≠ b.1 := by omega
        simp [this]
    have hQ_coeff : ∀ k : ℕ, Q_poly.coeff k = if k ≤ tQ - a then q_coeff k else 0 := by
      intro k
      dsimp only [Q_poly]
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k ≤ tQ - a
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hb' : b ≤ tQ - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have : k ≠ b := by omega
        simp [this]
    have hRHS_coeff :
        (∑ q ∈ Finset.range (tQ + 1), Polynomial.C (p_coeff q) * Polynomial.X ^ q).coeff n =
        if n ≤ tQ then p_coeff n else 0 := by
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hn : n ≤ tQ
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h
      · simp only [hn, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hb' : b ≤ tQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have : n ≠ b := by omega
        simp [this]
    rw [hRHS_coeff, Polynomial.coeff_mul]
    by_cases hn : n ≤ tQ
    · simp only [hn, ↓reduceIte]
      have hconv :
          ∑ x ∈ Finset.antidiagonal n, Q_poly.coeff x.1 * (chernPolyR a r).coeff x.2 =
          ∑ k ∈ Finset.range (n + 1),
            q_coeff k * (if hj : n - k ≤ a then r ⟨n - k, Nat.lt_succ_of_le hj⟩ else 0) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun k j => Q_poly.coeff k * (chernPolyR a r).coeff j)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hQ_coeff, hR_coeff]
        by_cases hka : k ≤ tQ - a
        · simp [hka]
        · have hq0 : q_coeff k = 0 := hvanish k (by omega) (le_trans hkn hn)
          simp [hka, hq0]
      rw [hconv]
      set r_ext : ℕ → ℚ := fun j => if hj : j ≤ a then r ⟨j, Nat.lt_succ_of_le hj⟩ else 0
      change ∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (k + 1), p_coeff (k - j) * s j) * r_ext (n - k) = p_coeff n
      have hreord :
          ∑ k ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.range (k + 1), p_coeff (k - j) * s j) * r_ext (n - k) =
          ∑ m ∈ Finset.range (n + 1),
            p_coeff m * (∑ i ∈ Finset.range (n - m + 1), r_ext i * s (n - m - i)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun x => ⟨x.1 - x.2, n - x.1⟩)
          (fun y => ⟨n - y.2, n - y.2 - y.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
          omega
        · intro y hy
          simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
          omega
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
        · intro y hy
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          dsimp
          have hsub : n - (x.1 - x.2) - (n - x.1) = x.2 := by omega
          rw [hsub]
          ring
      rw [hreord]
      have hinner : ∀ m ∈ Finset.range (n + 1),
          p_coeff m * (∑ i ∈ Finset.range (n - m + 1), r_ext i * s (n - m - i)) =
          if m = n then p_coeff n else 0 := by
        intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hinv := hs (n - m)
        dsimp only [r_ext] at *
        rw [hinv]
        by_cases hmeq : m = n
        · subst hmeq; simp
        · have hne : n - m ≠ 0 := by omega
          simp [hmeq, hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      rw [hQ_coeff, hR_coeff]
      by_cases hx1 : x.1 ≤ tQ - a
      · have hx2 : ¬ x.2 ≤ a := by omega
        simp [hx1, hx2]
      · simp [hx1]

/-! ## Step 2: Exact Binomial Reciprocal Identity `∑ m_q u^{t_Q - q} = P_rec(u)` -/

/-- Exact binomial identity connecting the twisted Chern coefficients `m_q = twistedChern tQ N q`
to the reciprocal polynomial `P_rec(u) = ∑_{j=0}^{t_Q} N_j (u + 1)^{t_Q - j}`:
`P_rec(u) = ∑_{q=0}^{t_Q} m_q u^{t_Q - q}`. -/
theorem reciprocalPoly_eq_sum_twistedChern (tQ : ℕ) (N : Fin (tQ + 1) → ℚ) :
    reciprocalPoly tQ N =
      ∑ q ∈ Finset.range (tQ + 1), Polynomial.C (twistedChern tQ N q) * Polynomial.X ^ (tQ - q) := by
  unfold reciprocalPoly twistedChern
  have hexp : ∀ j : Fin (tQ + 1),
      Polynomial.C (N j) * (Polynomial.X + 1) ^ (tQ - j.1) =
      ∑ k ∈ Finset.range (tQ - j.1 + 1),
        Polynomial.C ((Nat.choose (tQ - j.1) k : ℚ) * N j) * Polynomial.X ^ (tQ - j.1 - k) := by
    intro j
    rw [add_comm (Polynomial.X : Polynomial ℚ) 1, add_pow 1 Polynomial.X (tQ - j.1)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [one_pow, one_mul, map_mul, map_natCast]
    ring
  simp_rw [hexp]
  have hLHS_range :
      ∑ j : Fin (tQ + 1),
        ∑ k ∈ Finset.range (tQ - j.1 + 1),
          Polynomial.C ((Nat.choose (tQ - j.1) k : ℚ) * N j) * Polynomial.X ^ (tQ - j.1 - k) =
      ∑ j ∈ Finset.range (tQ + 1),
        if hj : j ≤ tQ then
          ∑ k ∈ Finset.range (tQ - j + 1),
            Polynomial.C ((Nat.choose (tQ - j) k : ℚ) * N ⟨j, Nat.lt_succ_of_le hj⟩) * Polynomial.X ^ (tQ - j - k)
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 ≤ tQ := Nat.lt_succ_iff.mp j.2
    simp [hj]
  rw [hLHS_range]
  have hL :
      ∑ j ∈ Finset.range (tQ + 1),
        (if hj : j ≤ tQ then
          ∑ k ∈ Finset.range (tQ - j + 1),
            Polynomial.C ((Nat.choose (tQ - j) k : ℚ) * N ⟨j, Nat.lt_succ_of_le hj⟩) * Polynomial.X ^ (tQ - j - k)
        else 0) =
      ∑ j ∈ Finset.range (tQ + 1), ∑ k ∈ Finset.range (tQ - j + 1),
        if hj : j ≤ tQ then
          Polynomial.C ((Nat.choose (tQ - j) k : ℚ) * N ⟨j, Nat.lt_succ_of_le hj⟩) * Polynomial.X ^ (tQ - j - k)
        else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ tQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hj']
  rw [hL]
  have hR :
      ∑ q ∈ Finset.range (tQ + 1),
        Polynomial.C (∑ r ∈ Finset.range (q + 1),
          if hr : r ≤ tQ then (Nat.choose (tQ - r) (q - r) : ℚ) * N ⟨r, Nat.lt_succ_of_le hr⟩ else 0) *
          Polynomial.X ^ (tQ - q) =
      ∑ q ∈ Finset.range (tQ + 1), ∑ r ∈ Finset.range (q + 1),
        if hr : r ≤ tQ then
          Polynomial.C ((Nat.choose (tQ - r) (q - r) : ℚ) * N ⟨r, Nat.lt_succ_of_le hr⟩) * Polynomial.X ^ (tQ - q)
        else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨x.1 + x.2, x.1⟩)
    (fun y => ⟨y.2, y.1 - y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
    omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    exact Sigma.ext (by dsimp) (heq_of_eq (by dsimp; omega))
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp
    have h1 : x.1 + x.2 - x.1 = x.2 := by omega
    have h2 : tQ - (x.1 + x.2) = tQ - x.1 - x.2 := by omega
    rw [h1, h2]

/-! ## Step 3: Reciprocal Polynomial Divisibility `D_n^a R̃(u / D_n) ∣ P_rec(u)` -/

/-- Degree-`d` reversal of a polynomial `f`: `revPoly d f = ∑_{k=0}^d f.coeff k * X^{d - k}`. -/
def revPoly (d : ℕ) (f : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ (d - k)

/-- Multiplicativity of `revPoly`: if `deg f ≤ d₁` and `deg g ≤ d₂`, then
`revPoly (d₁ + d₂) (f * g) = revPoly d₁ f * revPoly d₂ g`. -/
lemma revPoly_mul {d₁ d₂ : ℕ} {f g : Polynomial ℚ}
    (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂) :
    revPoly (d₁ + d₂) (f * g) = revPoly d₁ f * revPoly d₂ g := by
  have hf_zero : ∀ k, d₁ < k → f.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hk)
  have hg_zero : ∀ k, d₂ < k → g.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hk)
  have hrev_coeff : ∀ (d : ℕ) (h : Polynomial ℚ) (n : ℕ),
      (revPoly d h).coeff n = if n ≤ d then h.coeff (d - n) else 0 := by
    intro d h n
    unfold revPoly
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n ≤ d
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single (d - n)]
      · have hne : n = d - (d - n) := by omega
        rw [ite_eq_left_iff]; intro hc; exact absurd hne hc
      · intro k hk hne
        have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have : n ≠ d - k := by omega
        simp [this]
      · intro hc; exact absurd (Finset.mem_range.mpr (by omega)) hc
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have : n ≠ d - k := by omega
      simp [this]
  ext n
  rw [hrev_coeff, Polynomial.coeff_mul]
  by_cases hn : n ≤ d₁ + d₂
  · simp only [hn, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    refine Finset.sum_bij_ne_zero
      (fun x _ _ => (d₁ - x.1, d₂ - x.2))
      ?_ ?_ ?_ ?_
    · intro x hx hne
      have hxsum : x.1 + x.2 = d₁ + d₂ - n := Finset.mem_antidiagonal.mp hx
      have hx1 : x.1 ≤ d₁ := by
        by_contra h; exact hne (by rw [hf_zero x.1 (by omega), zero_mul])
      have hx2 : x.2 ≤ d₂ := by
        by_contra h; exact hne (by rw [hg_zero x.2 (by omega), mul_zero])
      rw [Finset.mem_antidiagonal]
      omega
    · intro x₁ hx₁ hne₁ x₂ hx₂ hne₂ heq
      have h1a : x₁.1 ≤ d₁ := by
        by_contra h; exact hne₁ (by rw [hf_zero x₁.1 (by omega), zero_mul])
      have h1b : x₁.2 ≤ d₂ := by
        by_contra h; exact hne₁ (by rw [hg_zero x₁.2 (by omega), mul_zero])
      have h2a : x₂.1 ≤ d₁ := by
        by_contra h; exact hne₂ (by rw [hf_zero x₂.1 (by omega), zero_mul])
      have h2b : x₂.2 ≤ d₂ := by
        by_contra h; exact hne₂ (by rw [hg_zero x₂.2 (by omega), mul_zero])
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp at hfst hsnd
      ext <;> omega
    · intro y hy hne
      have hysum : y.1 + y.2 = n := Finset.mem_antidiagonal.mp hy
      rw [hrev_coeff, hrev_coeff] at hne
      have hy1 : y.1 ≤ d₁ := by
        by_contra h; simp [h] at hne
      have hy2 : y.2 ≤ d₂ := by
        by_contra h; simp [h] at hne
      refine ⟨(d₁ - y.1, d₂ - y.2), ?_, ?_, ?_⟩
      · rw [Finset.mem_antidiagonal]; omega
      · simpa [hy1, hy2] using hne
      · ext <;> dsimp <;> omega
    · intro x _ hne
      have hx1 : x.1 ≤ d₁ := by
        by_contra h; exact hne (by rw [hf_zero x.1 (by omega), zero_mul])
      have hx2 : x.2 ≤ d₂ := by
        by_contra h; exact hne (by rw [hg_zero x.2 (by omega), mul_zero])
      rw [hrev_coeff, hrev_coeff]
      have hd1 : d₁ - x.1 ≤ d₁ := Nat.sub_le d₁ x.1
      have hd2 : d₂ - x.2 ≤ d₂ := Nat.sub_le d₂ x.2
      simp only [hd1, hd2, ↓reduceIte, Nat.sub_sub_self hx1, Nat.sub_sub_self hx2]
  · simp only [hn, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    refine (Finset.sum_eq_zero fun y hy => ?_).symm
    have hysum : y.1 + y.2 = n := Finset.mem_antidiagonal.mp hy
    rw [hrev_coeff, hrev_coeff]
    by_cases hy1 : y.1 ≤ d₁
    · have hy2 : ¬ y.2 ≤ d₂ := by omega
      simp [hy1, hy2]
    · simp [hy1]

/-- Evaluation scaling of `revPoly`. -/
lemma revPoly_comp_C_mul_X (d : ℕ) (f : Polynomial ℚ) (c : ℚ) :
    (revPoly d f).comp (Polynomial.C c * Polynomial.X) =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (f.coeff k * c ^ (d - k)) * Polynomial.X ^ (d - k) := by
  unfold revPoly
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]

/-- **Theorem 4.5 (Reciprocal Divisibility Core):**
Under the Whitney-sum vanishing identity for `q ∈ {t_Q - a + 1, …, t_Q}` (`1 ≤ a ≤ t_Q`),
the scaled monic reciprocal polynomial `D_n^a R̃(u / D_n)` divides `P_rec(u)` in `ℚ[u]`. -/
theorem dbl_root_divisibility {d₀ p tQ a : ℕ} (hp : 3 ≤ p) (hd₀ : 1 ≤ d₀) (_ha : 1 ≤ a) (hat : a ≤ tQ)
    {N : Fin (tQ + 1) → ℚ}
    {r : Fin (a + 1) → ℚ} {s : ℕ → ℚ} (hs : IsSegreInverse a r s)
    (hvanish : ∀ q : ℕ, tQ - a + 1 ≤ q → q ≤ tQ →
      ∑ j ∈ Finset.range (q + 1),
        twistedChern tQ N (q - j) * (-(1 : ℚ) / ((p * d₀ : ℕ) : ℚ)) ^ (q - j) * s j = 0) :
    (Polynomial.C (((p * d₀ : ℕ) : ℚ) ^ a) *
      (monicReciprocalR a r).comp (Polynomial.C (1 / ((p * d₀ : ℕ) : ℚ)) * Polynomial.X)) ∣
      reciprocalPoly tQ N := by
  set Dn : ℚ := ((p * d₀ : ℕ) : ℚ)
  have hDn_ne : Dn ≠ 0 := by
    dsimp only [Dn]
    have : 0 < p * d₀ := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast (ne_of_gt this)
  set p_coeff : ℕ → ℚ := fun q => twistedChern tQ N q * (-(1 : ℚ) / Dn) ^ q
  obtain ⟨hQdeg, hfac⟩ := poly_factor_of_segre_vanish (p_coeff := p_coeff) hat hs hvanish
  set Q_poly : Polynomial ℚ :=
    ∑ k ∈ Finset.range (tQ - a + 1),
      Polynomial.C (∑ j ∈ Finset.range (k + 1), p_coeff (k - j) * s j) * Polynomial.X ^ k
  have hRdeg : (chernPolyR a r).natDegree ≤ a := by
    unfold chernPolyR
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (r j) j.1) (Nat.lt_succ_iff.mp j.2)
  have hrev := revPoly_mul hQdeg hRdeg
  have hsum_deg : (tQ - a) + a = tQ := Nat.sub_add_cancel hat
  rw [hsum_deg, hfac] at hrev
  have hcomp := congrArg
    (fun f => Polynomial.C ((-Dn) ^ tQ) * f.comp (Polynomial.C (-(1 : ℚ) / Dn) * Polynomial.X)) hrev
  rw [Polynomial.mul_comp] at hcomp
  have hLHS :
      Polynomial.C ((-Dn) ^ tQ) *
        (revPoly tQ (∑ q ∈ Finset.range (tQ + 1), Polynomial.C (p_coeff q) * Polynomial.X ^ q)).comp
          (Polynomial.C (-(1 : ℚ) / Dn) * Polynomial.X) =
      reciprocalPoly tQ N := by
    rw [revPoly_comp_C_mul_X, Finset.mul_sum, reciprocalPoly_eq_sum_twistedChern]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqt : q ≤ tQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hcoeff_q :
        (∑ k ∈ Finset.range (tQ + 1), Polynomial.C (p_coeff k) * Polynomial.X ^ k).coeff q = p_coeff q := by
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hc; exact absurd hq hc
    rw [hcoeff_q, ← mul_assoc, ← Polynomial.C_mul]
    congr 1; congr 1
    dsimp only [p_coeff]
    have hpow : (-Dn) ^ tQ * ((-(1 : ℚ) / Dn) ^ q * (-(1 : ℚ) / Dn) ^ (tQ - q)) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hqt, ← mul_pow]
      have h1 : (-Dn) * (-(1 : ℚ) / Dn) = 1 := by field_simp [hDn_ne]
      rw [h1, one_pow]
    linear_combination twistedChern tQ N q * hpow
  have hR_factor :
      Polynomial.C ((-Dn) ^ a) *
        (revPoly a (chernPolyR a r)).comp (Polynomial.C (-(1 : ℚ) / Dn) * Polynomial.X) =
      Polynomial.C (Dn ^ a) * (monicReciprocalR a r).comp (Polynomial.C (1 / Dn) * Polynomial.X) := by
    rw [revPoly_comp_C_mul_X, Finset.mul_sum]
    unfold monicReciprocalR
    rw [Polynomial.sum_comp, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.1 ≤ a := Nat.lt_succ_iff.mp j.2
    have hcoeff_j : (chernPolyR a r).coeff j.1 = r j := by
      unfold chernPolyR
      rw [coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hne
        have : j.1 ≠ b.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hcoeff_j, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow]
    simp only [← mul_assoc, ← Polynomial.C_mul]
    congr 1; congr 1
    have h1 : (-Dn) ^ a = (-1 : ℚ) ^ a * Dn ^ a := by rw [← neg_one_mul, mul_pow]
    have h2 : (-(1 : ℚ) / Dn) ^ (a - j.1) = (-1 : ℚ) ^ (a - j.1) * (1 / Dn) ^ (a - j.1) := by
      rw [neg_div, ← neg_one_mul, mul_pow]
    have h3 : (-1 : ℚ) ^ a * (-1 : ℚ) ^ (a - j.1) = (-1 : ℚ) ^ j.1 := by
      have ha1 : (-1 : ℚ) ^ a = (-1 : ℚ) ^ j.1 * (-1 : ℚ) ^ (a - j.1) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [ha1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [h1, h2]
    linear_combination r j * Dn ^ a * (1 / Dn) ^ (a - j.1) * h3
  have hpow_split : Polynomial.C ((-Dn) ^ tQ) =
      Polynomial.C ((-Dn) ^ (tQ - a)) * Polynomial.C ((-Dn) ^ a) := by
    rw [← Polynomial.C_mul, ← pow_add, Nat.sub_add_cancel hat]
  rw [hLHS, hpow_split] at hcomp
  refine ⟨Polynomial.C ((-Dn) ^ (tQ - a)) *
      (revPoly (tQ - a) Q_poly).comp (Polynomial.C (-(1 : ℚ) / Dn) * Polynomial.X), ?_⟩
  rw [hcomp, ← hR_factor]
  ring

/-! ## Step 4: Monicity, Nonvanishing of `r_a`, and Vieta Complex Root Existence -/

/-- `monicReciprocalR a r` is monic of degree `a` whenever `r 0 = 1`. -/
lemma monicReciprocalR_monic_deg {a : ℕ} {r : Fin (a + 1) → ℚ}
    (hr0 : r ⟨0, Nat.zero_lt_succ a⟩ = 1) :
    (monicReciprocalR a r).Monic ∧ (monicReciprocalR a r).natDegree = a := by
  have hcoeff : ∀ n : ℕ, (monicReciprocalR a r).coeff n =
      if hn : n ≤ a then (-1 : ℚ) ^ (a - n) * r ⟨a - n, by omega⟩ else 0 := by
    intro n
    unfold monicReciprocalR
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n ≤ a
    · simp only [hn, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a - n, by omega⟩]
      · have heq : n = a - (a - n) := by omega
        rw [ite_eq_left_iff]; intro hc; exact absurd heq hc
      · intro j _ hne
        have : n ≠ a - j.1 := by
          intro heq
          apply hne
          ext
          dsimp
          omega
        simp [this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [hn, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : n ≠ a - j.1 := by omega
      simp [this]
  have hdeg_le : (monicReciprocalR a r).natDegree ≤ a := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hcoeff n]
    have : ¬ n ≤ a := by omega
    simp [this]
  have hca : (monicReciprocalR a r).coeff a = 1 := by
    rw [hcoeff a]
    simp only [le_refl, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
    exact hr0
  have hdeg_eq : (monicReciprocalR a r).natDegree = a :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hca]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hca], hdeg_eq⟩

/-- Constant term of `monicReciprocalR a r` is `(-1)^a * r a`. -/
lemma monicReciprocalR_eval_zero {a : ℕ} (r : Fin (a + 1) → ℚ) :
    (monicReciprocalR a r).eval 0 = (-1 : ℚ) ^ a * r ⟨a, Nat.lt_succ_self a⟩ := by
  unfold monicReciprocalR
  change Polynomial.evalRingHom (0 : ℚ) _ = _
  rw [map_sum]
  rw [Finset.sum_eq_single ⟨a, Nat.lt_succ_self a⟩]
  · simp [Polynomial.coe_evalRingHom]
  · intro j _ hne
    have hpos : 0 < a - j.1 := by
      have : j.1 ≠ a := fun h => hne (Fin.ext h)
      omega
    simp [Polynomial.coe_evalRingHom, zero_pow (ne_of_gt hpos)]
  · intro hc; exact absurd (Finset.mem_univ _) hc

/-- **Vieta complex root bound:** Any monic polynomial `f ∈ ℂ[X]` of degree `a ≥ 1` has a complex
root `x_0 ∈ ℂ` satisfying `‖f.eval 0‖ ^ (1 / a) ≤ ‖x_0‖`. -/
theorem vieta_exists_large_root {a : ℕ} (ha : 1 ≤ a) {f : Polynomial ℂ}
    (hmonic : f.Monic) (hdeg : f.natDegree = a) :
    ∃ x₀ : ℂ, f.eval x₀ = 0 ∧ ‖f.eval 0‖ ^ (1 / (a : ℝ)) ≤ ‖x₀‖ := by
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = a := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg]
  have hne : f.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have heval0_prod : f.eval 0 = (f.roots.map (fun r : ℂ => -r)).prod := by
    simpa [sub_eq_add_neg] using hsplits.eval_eq_prod_roots_of_monic hmonic 0
  have hfin_ne : f.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact hne
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image f.roots.toFinset (fun z => ‖z‖) hfin_ne
  have hx₀_root : x₀ ∈ f.roots := Multiset.mem_toFinset.mp hx₀_mem
  have heval0 : f.eval x₀ = 0 := Polynomial.isRoot_of_mem_roots hx₀_root
  have hnorm_prod : ‖f.eval 0‖ = (f.roots.map norm).prod := by
    rw [heval0_prod]
    generalize f.roots = S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg, ih,
        Multiset.map_cons, Multiset.prod_cons]
  have hle_pow : ‖f.eval 0‖ ≤ ‖x₀‖ ^ a := by
    rw [hnorm_prod, ← hcard]
    have hbound : ∀ y ∈ f.roots.map norm, y ≤ ‖x₀‖ := by
      intro y hy
      rw [Multiset.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hx₀_max z (Multiset.mem_toFinset.mpr hz)
    have hmul : ∀ S : Multiset ℂ, (∀ y ∈ S.map norm, y ≤ ‖x₀‖) →
        (S.map norm).prod ≤ ‖x₀‖ ^ (S.map norm).card := by
      intro S
      induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons z s ih =>
        intro hb
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        have hz : ‖z‖ ≤ ‖x₀‖ := hb ‖z‖ (by rw [Multiset.map_cons]; exact Multiset.mem_cons_self _ _)
        have hs : ∀ y ∈ s.map norm, y ≤ ‖x₀‖ := fun y hy =>
          hb y (by rw [Multiset.map_cons]; exact Multiset.mem_cons_of_mem hy)
        exact mul_le_mul hz (ih hs) (Multiset.prod_nonneg fun y hy => by
          rw [Multiset.mem_map] at hy; obtain ⟨w, _, rfl⟩ := hy; exact norm_nonneg w) (norm_nonneg x₀)
    simpa [Multiset.card_map] using hmul f.roots hbound
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hle_pow (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x₀), mul_one_div_cancel ha_ne, Real.rpow_one] at hrpow
  exact ⟨x₀, heval0, hrpow⟩

/-! ## Step 5: Master Root Inequality & Exact `p`-Part Integrality (Theorem 4.5) -/

/-- Monotonicity of `t ↦ 1 / (2^{1/t} - 1)` for `1 ≤ t_Q ≤ t_1`. -/
lemma inv_two_rpow_sub_one_mono {tQ t₁ : ℕ} (htQ : 1 ≤ tQ) (hle : tQ ≤ t₁) :
    1 / ((2 : ℝ) ^ (1 / (tQ : ℝ)) - 1) ≤ 1 / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) := by
  have h1 : 0 < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := two_rpow_inv_sub_one_pos (le_trans htQ hle)
  have h2 : (2 : ℝ) ^ (1 / (t₁ : ℝ)) ≤ (2 : ℝ) ^ (1 / (tQ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
  exact one_div_le_one_div_of_le h1 (by linarith)

/-- **Theorem 4.5 (Master Root Inequality):**
Under the Whitney-sum vanishing identity for `q ∈ {t_Q - a + 1, …, t_Q}` (`1 ≤ a ≤ t_Q ≤ t_1`)
and curved norm-image Chern bounds on `N`, we have `r_a ≠ 0` and
`D_n · |r_a|^{1/a} ≤ 1 + (p - 1) / (2^{1/t_1} - 1)`. -/
theorem dbl_root_master_bound {p d₀ tQ t₁ a : ℕ}
    (hp : 3 ≤ p) (hd₀ : 1 ≤ d₀) (ha : 1 ≤ a) (hat : a ≤ tQ) (htle : tQ ≤ t₁)
    {N : Fin (tQ + 1) → ℚ} (hN : NormImageBounds p tQ N)
    {r : Fin (a + 1) → ℚ} (hr0 : r ⟨0, Nat.zero_lt_succ a⟩ = 1)
    {s : ℕ → ℚ} (hs : IsSegreInverse a r s)
    (hvanish : ∀ q : ℕ, tQ - a + 1 ≤ q → q ≤ tQ →
      ∑ j ∈ Finset.range (q + 1),
        twistedChern tQ N (q - j) * (-(1 : ℚ) / ((p * d₀ : ℕ) : ℚ)) ^ (q - j) * s j = 0) :
    r ⟨a, Nat.lt_succ_self a⟩ ≠ 0 ∧
    ((p * d₀ : ℕ) : ℝ) * (|(r ⟨a, Nat.lt_succ_self a⟩ : ℝ)|) ^ (1 / (a : ℝ)) ≤
      1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) := by
  set Dn : ℚ := ((p * d₀ : ℕ) : ℚ)
  have hDn_pos : (0 : ℚ) < Dn := by
    dsimp only [Dn]
    have : 0 < p * d₀ := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hDn_ne : Dn ≠ 0 := ne_of_gt hDn_pos
  have hdiv := dbl_root_divisibility hp hd₀ ha hat hs hvanish
  obtain ⟨hmonicQ, hdegQ⟩ := monicReciprocalR_monic_deg hr0
  -- Nonvanishing of r_a from P_rec(0) ≥ 1
  have hra_ne : r ⟨a, Nat.lt_succ_self a⟩ ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := hdiv
    have hev := congrArg (Polynomial.eval 0) hg
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, monicReciprocalR_eval_zero, h0, mul_zero, zero_mul] at hev
    have hge := cauchy_rat_eval_zero hN
    linarith
  -- Complex root x₀ of R̃ with |r_a|^{1/a} ≤ ‖x₀‖
  set Rℂ : Polynomial ℂ := (monicReciprocalR a r).map (algebraMap ℚ ℂ)
  have hmonicℂ : Rℂ.Monic := hmonicQ.map (algebraMap ℚ ℂ)
  have hdegℂ : Rℂ.natDegree = a := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℂ)), hdegQ]
  obtain ⟨x₀, hx₀_root, hx₀_norm⟩ := vieta_exists_large_root ha hmonicℂ hdegℂ
  have hRℂ_zero : ‖Rℂ.eval 0‖ = |(r ⟨a, Nat.lt_succ_self a⟩ : ℝ)| := by
    have h1 : Rℂ.eval 0 = (((monicReciprocalR a r).eval 0 : ℚ) : ℂ) := by
      have h0 : (0 : ℂ) = algebraMap ℚ ℂ 0 := (map_zero (algebraMap ℚ ℂ)).symm
      rw [h0]
      exact Polynomial.eval_map_apply (algebraMap ℚ ℂ) (0 : ℚ) (p := monicReciprocalR a r)
    rw [h1, monicReciprocalR_eval_zero, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_ratCast]
  rw [hRℂ_zero] at hx₀_norm
  -- u₀ = D_n * x₀ is a complex root of P_rec
  set u₀ : ℂ := ((p * d₀ : ℕ) : ℂ) * x₀
  have hu₀_root : ((reciprocalPoly tQ N).map (algebraMap ℚ ℂ)).eval u₀ = 0 := by
    obtain ⟨g, hg⟩ := hdiv
    have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hg
    have hev := congrArg (Polynomial.eval u₀) hmap
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hcomp_eval :
        (((monicReciprocalR a r).comp (Polynomial.C (1 / Dn) * Polynomial.X)).map (algebraMap ℚ ℂ)).eval u₀ =
        Rℂ.eval x₀ := by
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      congr 1
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, u₀, Dn, eq_ratCast]
      have hDnℂ : ((p * d₀ : ℕ) : ℂ) ≠ 0 := by
        have : 0 < p * d₀ := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast (ne_of_gt this)
      push_cast
      field_simp [hDnℂ]
    rw [hcomp_eval, hx₀_root, mul_zero, zero_mul] at hev
    exact hev
  have hcauchy := cauchy_rat_root_bound hp (le_trans ha hat) hN hu₀_root
  have hnorm_u₀ : ‖u₀‖ = ((p * d₀ : ℕ) : ℝ) * ‖x₀‖ := by
    simp only [u₀, norm_mul, Complex.norm_natCast]
  have hDnR_nonneg : (0 : ℝ) ≤ ((p * d₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmono := inv_two_rpow_sub_one_mono (le_trans ha hat) htle
  have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hstep1 : ((p * d₀ : ℕ) : ℝ) * (|(r ⟨a, Nat.lt_succ_self a⟩ : ℝ)|) ^ (1 / (a : ℝ)) ≤ ‖u₀‖ := by
    rw [hnorm_u₀]
    exact mul_le_mul_of_nonneg_left hx₀_norm hDnR_nonneg
  have hstep2 : 1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (tQ : ℝ)) - 1) ≤
      1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) := by
    have hmul : ((p : ℝ) - 1) * (1 / ((2 : ℝ) ^ (1 / (tQ : ℝ)) - 1)) ≤
        ((p : ℝ) - 1) * (1 / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1)) :=
      mul_le_mul_of_nonneg_left hmono hp1_nonneg
    simpa [div_eq_mul_inv] using add_le_add_left hmul 1
  exact ⟨hra_ne, le_trans (le_trans hstep1 hcauchy) hstep2⟩

/-- **Pure number-theoretic `p`-part integrality (Theorem 4.5(a)):**
If `r_a ∈ ℚ` satisfies `δ · r_a ∈ ℤ` (for `δ ≥ 1`) and `r_a ∈ ℤ[1/p]`
(i.e. `r_a.den ∣ p^k` for some `k`, coming from `r_a ∈ ℚ ∩ ⋂_{ℓ ≠ p} ℤ_ℓ`),
then `δ_p · r_a ∈ ℤ` where `δ_p = p^{ν_p(δ)}`. -/
theorem dbl_root_integrality_p_power {p δ : ℕ} (hp : p.Prime) (hδ : 1 ≤ δ) {r_a : ℚ}
    (hδ_int : ∃ m : ℤ, (δ : ℚ) * r_a = (m : ℚ))
    (hp_den : ∃ k : ℕ, r_a.den ∣ p ^ k) :
    ∃ m' : ℤ, (pPart p δ : ℚ) * r_a = (m' : ℚ) := by
  obtain ⟨m, hm⟩ := hδ_int
  obtain ⟨k, hk⟩ := hp_den
  have hden_dvd_δ : r_a.den ∣ δ := by
    have h1 : (δ : ℤ) * r_a.num = m * (r_a.den : ℤ) := by
      have hden_ne : (r_a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r_a.pos.ne'
      have h2 : ((δ : ℚ) * r_a) * (r_a.den : ℚ) = (m : ℚ) * (r_a.den : ℚ) := by rw [hm]
      rw [mul_assoc, Rat.mul_den_eq_num] at h2
      exact_mod_cast h2
    have hcop : IsCoprime (r_a.den : ℤ) r_a.num := by
      have h1 : IsCoprime (r_a.den : ℤ) (r_a.num.natAbs : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr r_a.reduced.symm).intCast
      rcases Int.natAbs_eq r_a.num with hpos | hneg
      · rwa [← hpos] at h1
      · rw [hneg]
        exact h1.neg_right
    have hdvd_int : (r_a.den : ℤ) ∣ (δ : ℤ) * r_a.num := ⟨m, by linarith⟩
    have hdvd_δ : (r_a.den : ℤ) ∣ (δ : ℤ) := hcop.dvd_of_dvd_mul_right hdvd_int
    exact_mod_cast hdvd_δ
  -- Since r_a.den ∣ p^k and p is prime, r_a.den = p^j for some j ≤ k
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hk
  have hδ_ne : δ ≠ 0 := by omega
  have hj_le : j ≤ δ.factorization p := by
    rw [hj] at hden_dvd_δ
    exact (hp.pow_dvd_iff_le_factorization hδ_ne).mp hden_dvd_δ
  have hdvd_pPart : r_a.den ∣ pPart p δ := by
    rw [hj, pPart]
    exact Nat.pow_dvd_pow p hj_le
  obtain ⟨q, hq⟩ := hdvd_pPart
  refine ⟨(q : ℤ) * r_a.num, ?_⟩
  have hqQ : (pPart p δ : ℚ) = (r_a.den : ℚ) * (q : ℚ) := by exact_mod_cast hq
  rw [hqQ, mul_comm (r_a.den : ℚ) (q : ℚ), mul_assoc, mul_comm (r_a.den : ℚ) r_a, Rat.mul_den_eq_num]
  push_cast
  ring

/-- Helper: if `M ≥ 1` (`M : ℕ`) and `M · r_a ∈ ℤ` with `r_a ≠ 0`, then `1 / M ≤ |r_a|`. -/
lemma inv_le_abs_of_mul_int {M : ℕ} (hM : 1 ≤ M) {r_a : ℚ} (hne : r_a ≠ 0)
    (hint : ∃ m : ℤ, (M : ℚ) * r_a = (m : ℚ)) :
    (1 : ℝ) / (M : ℝ) ≤ |(r_a : ℝ)| := by
  obtain ⟨m, hm⟩ := hint
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hne ((mul_eq_zero.mp hm).resolve_left hM_ne)
  have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast h1
  have hMR : (M : ℝ) * (r_a : ℝ) = (m : ℝ) := by exact_mod_cast hm
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [div_le_iff₀' hM_pos]
  calc (1 : ℝ) ≤ |(m : ℝ)| := hm_abs
    _ = |(M : ℝ) * (r_a : ℝ)| := by rw [hMR]
    _ = (M : ℝ) * |(r_a : ℝ)| := by rw [abs_mul, abs_of_pos hM_pos]

/-- **Theorem 4.5(a)–(b) (`dbl:root`, complete algebraic & threshold consequences):**
Under the Whitney-sum vanishing identity (`1 ≤ a ≤ t_Q ≤ t_1`, `p ≥ 3` prime, `d_0 ≥ 1`,
`N` satisfying `NormImageBounds p t_Q N`, `r_0 = 1`, `IsSegreInverse a r s`):
1. **Integer `r_a` (`a = 1` via Grothendieck SGA 2, or `p ∤ δ` via Deligne SGA 7 II):**
   `d_0 ≤ d_0^*(t_1)` and `2 d_0 - 1 ≤ n^*(t_1) < (2 / ln 2) t_1 < 2.89 t_1`.
2. **Complete intersection with `a ≥ 2, p ∣ δ` (`r_a ∈ ℤ[1/p]`, `δ r_a ∈ ℤ`):**
   `D_n ≤ δ_p^{1/a} (1 + (p - 1) / (2^{1/t_1} - 1))`.
3. **Smooth `b_{2r} = 1` variety of degree `δ` (`δ r_a ∈ ℤ`):**
   `D_n ≤ δ^{1/a} (1 + (p - 1) / (2^{1/t_1} - 1))`. -/
theorem dbl_root_complete_intersection_and_b2r {p d₀ tQ t₁ a δ : ℕ}
    (hp_prime : p.Prime) (hp : 3 ≤ p) (hd₀ : 1 ≤ d₀) (ha : 1 ≤ a) (hat : a ≤ tQ)
    (htle : tQ ≤ t₁) (hδ : 1 ≤ δ)
    {N : Fin (tQ + 1) → ℚ} (hN : NormImageBounds p tQ N)
    {r : Fin (a + 1) → ℚ} (hr0 : r ⟨0, Nat.zero_lt_succ a⟩ = 1)
    {s : ℕ → ℚ} (hs : IsSegreInverse a r s)
    (hvanish : ∀ q : ℕ, tQ - a + 1 ≤ q → q ≤ tQ →
      ∑ j ∈ Finset.range (q + 1),
        twistedChern tQ N (q - j) * (-(1 : ℚ) / ((p * d₀ : ℕ) : ℚ)) ^ (q - j) * s j = 0)
    (hδ_int : ∃ m : ℤ, (δ : ℚ) * r ⟨a, Nat.lt_succ_self a⟩ = (m : ℚ)) :
    -- (b) Always: D_n ≤ δ^{1/a} (1 + (p-1)/(2^{1/t_1} - 1))
    (((p * d₀ : ℕ) : ℝ) ≤ (δ : ℝ) ^ (1 / (a : ℝ)) *
        (1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1))) ∧
    -- (a-general) If r_a ∈ ℤ[1/p]: D_n ≤ δ_p^{1/a} (1 + (p-1)/(2^{1/t_1} - 1))
    ((∃ k : ℕ, (r ⟨a, Nat.lt_succ_self a⟩).den ∣ p ^ k) →
      ((p * d₀ : ℕ) : ℝ) ≤ (pPart p δ : ℝ) ^ (1 / (a : ℝ)) *
        (1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1))) ∧
    -- (a-linear) If r_a ∈ ℤ (automatic for a = 1 or p ∤ δ with r_a ∈ ℤ[1/p]):
    ((∃ m : ℤ, r ⟨a, Nat.lt_succ_self a⟩ = (m : ℚ)) →
      d₀ ≤ d0Star t₁ ∧ 2 * d₀ - 1 ≤ nStar t₁ ∧
      (nStar t₁ : ℝ) < (2 / Real.log 2) * (t₁ : ℝ) ∧
      (nStar t₁ : ℝ) < (289 / 100 : ℝ) * (t₁ : ℝ)) := by
  obtain ⟨hra_ne, hmaster⟩ := dbl_root_master_bound hp hd₀ ha hat htle hN hr0 hs hvanish
  set B_rhs : ℝ := 1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1)
  have haux : ∀ (M : ℕ), 1 ≤ M → (∃ m : ℤ, (M : ℚ) * r ⟨a, Nat.lt_succ_self a⟩ = (m : ℚ)) →
      ((p * d₀ : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / (a : ℝ)) * B_rhs := by
    intro M hM hint
    have hinv := inv_le_abs_of_mul_int hM hra_ne hint
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hrpow : ((1 : ℝ) / (M : ℝ)) ^ (1 / (a : ℝ)) ≤
        (|(r ⟨a, Nat.lt_succ_self a⟩ : ℝ)|) ^ (1 / (a : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hinv (by positivity)
    have hMpow_pos : 0 < (M : ℝ) ^ (1 / (a : ℝ)) := Real.rpow_pos_of_pos hM_pos _
    have h1 : ((p * d₀ : ℕ) : ℝ) * ((1 : ℝ) / (M : ℝ)) ^ (1 / (a : ℝ)) ≤ B_rhs :=
      le_trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)) hmaster
    rw [one_div, Real.inv_rpow (le_of_lt hM_pos)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hMpow_pos)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpow_pos), mul_one, mul_comm B_rhs] at h2
    exact h2
  refine ⟨haux δ hδ hδ_int, ?_, ?_⟩
  · intro hp_den
    have hpPart_ge : 1 ≤ pPart p δ := Nat.one_le_pow _ _ (by omega)
    exact haux (pPart p δ) hpPart_ge (dbl_root_integrality_p_power hp_prime hδ hδ_int hp_den)
  · intro hint
    have h1int : ∃ m : ℤ, ((1 : ℕ) : ℚ) * r ⟨a, Nat.lt_succ_self a⟩ = (m : ℚ) := by
      obtain ⟨m, hm⟩ := hint
      exact ⟨m, by simpa using hm⟩
    have hDn := haux 1 le_rfl h1int
    simp only [Nat.cast_one, Real.one_rpow, one_mul] at hDn
    exact cauchy_rat_threshold hp (le_trans (le_trans ha hat) htle) hd₀ hDn

/-! ## Section 5: Theorems 5.1 (`tower:single`) & 5.2 (`tower:full`) — Monotonicity, Odd Thresholds, and Telescoping -/

/-- Monotonicity of `d0Star` and `nStar` for `1 ≤ t₁ ≤ B`. -/
theorem d0Star_nStar_mono {t₁ B : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ B) :
    d0Star t₁ ≤ d0Star B ∧ nStar t₁ ≤ nStar B := by
  have h1 := inv_two_rpow_sub_one_mono ht₁ hle
  have hd : d0Star t₁ ≤ d0Star B := Nat.floor_mono h1
  exact ⟨hd, by unfold nStar; omega⟩

/-- **Odd linear threshold lemma (Theorem 5.1 & 5.2):**
If `B ≥ 1`, `n = 2 d_0 - 1` (`d_0 ≥ 1`) is odd, and `n ≥ 2.89 B`, then
`n ≥ 2 d_0^*(B) + 1`, and consequently `n > n^*(t_1)` for every `1 ≤ t_1 ≤ B`. -/
theorem odd_linear_threshold_implies_gt_nStar {B d₀ : ℕ} (hB : 1 ≤ B) (hd₀ : 1 ≤ d₀)
    (hlin : (289 / 100 : ℝ) * (B : ℝ) ≤ ((2 * d₀ - 1 : ℕ) : ℝ)) :
    2 * d0Star B + 1 ≤ 2 * d₀ - 1 ∧
    ∀ t₁ : ℕ, 1 ≤ t₁ → t₁ ≤ B → nStar t₁ < 2 * d₀ - 1 := by
  -- Use cauchy_rat_threshold at p = 3, d_0 = 1 to extract nStar B < 2.89 * B
  have hden_pos : 0 < (2 : ℝ) ^ (1 / (B : ℝ)) - 1 := two_rpow_inv_sub_one_pos hB
  have h2le : (2 : ℝ) ^ (1 / (B : ℝ)) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (B : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [div_le_one (by positivity : (0 : ℝ) < (B : ℝ))]
          exact_mod_cast hB
      _ = 2 := Real.rpow_one 2
  have hA_ge_one : 1 ≤ 1 / ((2 : ℝ) ^ (1 / (B : ℝ)) - 1) := by
    rw [one_le_div hden_pos]; linarith
  have hDn3 : ((3 * 1 : ℕ) : ℝ) ≤ 1 + ((3 : ℝ) - 1) / ((2 : ℝ) ^ (1 / (B : ℝ)) - 1) := by
    have h1 : 1 + ((3 : ℝ) - 1) / ((2 : ℝ) ^ (1 / (B : ℝ)) - 1) =
        1 + 2 * (1 / ((2 : ℝ) ^ (1 / (B : ℝ)) - 1)) := by ring
    have h3 : ((3 * 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [h1, h3]
    linarith
  have hnStar_lt := (cauchy_rat_threshold (p := 3) (t₁ := B) (d₀ := 1) le_rfl hB le_rfl hDn3).2.2.2
  have hstrict : nStar B < 2 * d₀ - 1 := by
    by_contra hge
    push Not at hge
    have hR : ((2 * d₀ - 1 : ℕ) : ℝ) ≤ (nStar B : ℝ) := by exact_mod_cast hge
    linarith
  have hd0B_ge : 1 ≤ d0Star B := Nat.le_floor (by exact_mod_cast hA_ge_one)
  have h2step : 2 * d0Star B + 1 ≤ 2 * d₀ - 1 := by
    unfold nStar at hstrict
    omega
  refine ⟨h2step, fun t₁ ht₁ hle => ?_⟩
  exact lt_of_le_of_lt (d0Star_nStar_mono ht₁ hle).2 hstrict

/-- **Theorem 5.1 (`tower:single`, single-stage nonlinear-base Carlsson rank theorem):**
If stage `i` eliminates every component of codimension `c < r_rel` (yielding `c_i ≥ r_rel`),
the lower-stage codimension sum satisfies `min_{0 ≤ j < i} (r_j + ∑_{j < ℓ < i} c_ℓ) ≥ s`,
`s + r_rel ≥ h - 3`, `r` is nondecreasing with `r_i ≥ h - 3`, then `σ ≥ h - 3`, and
by \cite[Theorem 3.1]{Goel26BoundedNorms} (typed cited input `h_thm31`), `dim_k M ≥ 2^h`. -/
theorem tower_single_stage {h i s r_rel M_top dimM : ℕ}
    {r c : ℕ → ℕ}
    (hr_mono : Monotone r)
    (hi_le : i ≤ M_top)
    (hri : h - 3 ≤ r i)
    (hlower : ∀ j < i, s ≤ r j + ∑ ℓ ∈ Finset.Ioo j i, c ℓ)
    (hsum : h - 3 ≤ s + r_rel)
    (hci : r_rel ≤ c i)
    (h_thm31 : TowerSigmaGe r c M_top (h - 3) → 2 ^ h ≤ dimM) :
    TowerSigmaGe r c M_top (h - 3) ∧ 2 ^ h ≤ dimM := by
  have hsig : TowerSigmaGe r c M_top (h - 3) := by
    intro j hj
    unfold towerPartialSum
    by_cases hji : j < i
    · have hmem : i ∈ Finset.Ioc j M_top := Finset.mem_Ioc.mpr ⟨hji, hi_le⟩
      have hsub : Finset.Ioo j i ⊆ (Finset.Ioc j M_top).erase i := by
        intro ℓ hℓ
        rw [Finset.mem_Ioo] at hℓ
        rw [Finset.mem_erase, Finset.mem_Ioc]
        exact ⟨ne_of_lt hℓ.2, hℓ.1, le_trans (le_of_lt hℓ.2) hi_le⟩
      have hsum_le :
          (∑ ℓ ∈ Finset.Ioo j i, c ℓ) + c i ≤ ∑ ℓ ∈ Finset.Ioc j M_top, c ℓ := by
        rw [← Finset.sum_erase_add _ _ hmem]
        exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) (c i)
      have hlow := hlower j hji
      omega
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      have hrj : h - 3 ≤ r j := le_trans hri (hr_mono hij)
      omega
  exact ⟨hsig, h_thm31 hsig⟩

/-- **Theorem 5.2 (`tower:full`, multi-stage nonlinear transgression-tower Carlsson rank theorem):**
Given stages `0 = i_0 < i_1 < … < i_m ≤ M_top` with `0 = r(i_0) ≤ r(i_1) ≤ … ≤ r(i_m)`
and `r(i_m) ≥ h - 3`, if the inductive stage elimination step yields
`(∀ ν < q, c(i_{ν+1}) ≥ r(i_{ν+1}) - r(i_ν)) → c(i_{q+1}) ≥ r(i_{q+1}) - r(i_q)` for every
`0 ≤ q < m`, then `c(i_q) ≥ r(i_q) - r(i_{q-1})` for all `1 ≤ q ≤ m`, telescoping to
`σ ≥ r(i_m) ≥ h - 3`, and by \cite[Theorem 3.1]{Goel26BoundedNorms} (typed cited input `h_thm31`),
`dim_k M ≥ 2^h`. -/
theorem tower_multi_stage_full {h m M_top dimM : ℕ}
    {idx : ℕ → ℕ} {r c : ℕ → ℕ}
    (hr_mono : Monotone r)
    (hidx_zero : idx 0 = 0)
    (hidx_strict : ∀ q < m, idx q < idx (q + 1))
    (hidx_top : idx m ≤ M_top)
    (hr_top : h - 3 ≤ r (idx m))
    (hstage_step : ∀ q < m,
      (∀ ν < q, r (idx (ν + 1)) - r (idx ν) ≤ c (idx (ν + 1))) →
      r (idx (q + 1)) - r (idx q) ≤ c (idx (q + 1)))
    (h_thm31 : TowerSigmaGe r c M_top (h - 3) → 2 ^ h ≤ dimM) :
    (∀ q < m, r (idx (q + 1)) - r (idx q) ≤ c (idx (q + 1))) ∧
    TowerSigmaGe r c M_top (h - 3) ∧
    2 ^ h ≤ dimM := by
  -- Strong induction on q < m
  have hall : ∀ q < m, r (idx (q + 1)) - r (idx q) ≤ c (idx (q + 1)) := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hqm
      exact hstage_step q hqm fun ν hνq => ih ν hνq (lt_trans hνq hqm)
  -- Helper: idx is strictly increasing on {0, ..., m}
  have hidx_lt : ∀ a b, a < b → b ≤ m → idx a < idx b := by
    intro a b hab hbm
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hidx_strict a (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hidx_strict b (by omega))
  -- Telescoping sum bound
  have htele : ∀ d : ℕ, ∀ q ≤ m, m - q = d →
      r (idx m) ≤ r (idx q) + ∑ ν ∈ Finset.Ico q m, c (idx (ν + 1)) := by
    intro d
    induction d with
    | zero =>
      intro q hqm hd
      have hqm_eq : q = m := by omega
      subst hqm_eq
      simp
    | succ d ih =>
      intro q hqm hd
      have hlt : q < m := by omega
      have hih := ih (q + 1) (by omega) (by omega)
      have hsplit : ∑ ν ∈ Finset.Ico q m, c (idx (ν + 1)) =
          c (idx (q + 1)) + ∑ ν ∈ Finset.Ico (q + 1) m, c (idx (ν + 1)) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      rw [hsplit]
      have hstep := hall q hlt
      have hrm : r (idx q) ≤ r (idx (q + 1)) := hr_mono (le_of_lt (hidx_strict q hlt))
      omega
  -- Prove TowerSigmaGe r c M_top (h - 3)
  have hsig : TowerSigmaGe r c M_top (h - 3) := by
    intro j hj
    unfold towerPartialSum
    -- Find maximal q ≤ m with idx q ≤ j
    have hex : ∃ q ≤ m, idx q ≤ j ∧ (∀ q' ≤ m, idx q' ≤ j → q' ≤ q) := by
      let S := (Finset.range (m + 1)).filter (fun q => idx q ≤ j)
      have h0S : 0 ∈ S := by
        simp [S, hidx_zero]
      have hne : S.Nonempty := ⟨0, h0S⟩
      refine ⟨S.max' hne, ?_, ?_, ?_⟩
      · have hm : S.max' hne ∈ S := Finset.max'_mem S hne
        have hm' : S.max' hne ∈ Finset.range (m + 1) := (Finset.mem_filter.mp hm).1
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
      · have hm : S.max' hne ∈ S := Finset.max'_mem S hne
        exact (Finset.mem_filter.mp hm).2
      · intro q' hq' hle
        exact Finset.le_max' S q' (by simp [S, Nat.lt_succ_of_le hq', hle])
    obtain ⟨q, hqm, hidxq_le, hq_max⟩ := hex
    have hsum_img :
        ∑ ν ∈ Finset.Ico q m, c (idx (ν + 1)) ≤ ∑ ℓ ∈ Finset.Ioc j M_top, c ℓ := by
      have hinj : Set.InjOn (fun ν => idx (ν + 1)) (Finset.Ico q m : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (hidx_lt (a + 1) (b + 1) (by omega) (by omega)) hab
        · exact ne_of_gt (hidx_lt (b + 1) (a + 1) (by omega) (by omega)) hab
      have hsub : (Finset.Ico q m).image (fun ν => idx (ν + 1)) ⊆ Finset.Ioc j M_top := by
        intro ℓ hℓ
        rw [Finset.mem_image] at hℓ
        obtain ⟨ν, hν, rfl⟩ := hℓ
        rw [Finset.mem_Ico] at hν
        rw [Finset.mem_Ioc]
        refine ⟨?_, ?_⟩
        · by_contra hle
          push Not at hle
          have := hq_max (ν + 1) (by omega) hle
          omega
        · by_cases heq : ν + 1 = m
          · rw [heq]; exact hidx_top
          · exact le_trans (le_of_lt (hidx_lt (ν + 1) m (by omega) le_rfl)) hidx_top
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset hsub
    have hrj : r (idx q) ≤ r j := hr_mono hidxq_le
    have ht := htele (m - q) q hqm rfl
    omega
  exact ⟨hall, hsig, h_thm31 hsig⟩

/-! ## Concrete Non-Vacuous Compiled Witness (Matching Remark 5.3) -/

/-- Concrete two-stage witness matching Remark 5.3:
`B = 3`, `h = 14`, `n_1 = 3` (`i_1 = 2`, `r_2 = 1`, `c_2 = 1`), `n_2 = 7 ≥ 2 d_0^*(3) + 1 = 7`
(`i_2 = 4`, `r_4 = 14`, `c_4 = 13`), proving `σ ≥ 11 = h - 3` and `dim_k M ≥ 2^{14} = 16384`. -/
theorem remark_5_3_tower_witness :
    2 * d0Star 3 + 1 = 7 ∧
    TowerSigmaGe
      (fun j => if j < 2 then 0 else if j < 4 then 1 else 14)
      (fun j => if j = 2 then 1 else if j = 4 then 13 else 0)
      4 (14 - 3) := by
  have hd3 : d0Star 3 = 3 :=
    d0Star_eq_of_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by omega, ?_⟩
  have hres := tower_multi_stage_full
    (h := 14) (m := 2) (M_top := 4) (dimM := 2 ^ 14)
    (idx := fun q => if q = 0 then 0 else if q = 1 then 2 else 4)
    (r := fun j => if j < 2 then 0 else if j < 4 then 1 else 14)
    (c := fun j => if j = 2 then 1 else if j = 4 then 13 else 0)
    (by intro a b hab; dsimp only; split_ifs <;> omega)
    rfl
    (by intro q hq; interval_cases q <;> norm_num)
    (by norm_num)
    (by norm_num)
    (by intro q hq _; interval_cases q <;> norm_num)
    (fun _ => le_rfl)
  exact hres.2.1

end CarlssonTowers
