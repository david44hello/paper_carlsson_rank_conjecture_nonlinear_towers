-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTowers.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace CarlssonTowers

/-! # Section 3–4 Algebraic Engines: Curved Chern Bounds, Cramer Generation, Sign Reinforcement, and Rational Cauchy Root Bound

This module proves unconditionally from Lean's standard axioms:
- **Theorem 3.3 (`flat:curved`)**: Degree cancellation `0 ≤ N_j ≤ C(t, j)(p - 1)^j` independent of `deg(Q) ≥ 1`, and the exact twisted Chern-class bounds `C(t, j) ≤ m_j ≤ C(t, j) p^j`.
- **Lemma 4.1 (`cramer:segre`)**: Pointwise and global `2 × 2` Cramer-rule spanning of `ker(m_z(v_0)^∨)`.
- **Theorem 4.3 (`dbl:sign`)**: All-odd-`n ≥ 1` sign-reinforcement elimination from the Whitney-sum vanishing identity.
- **Lemma 4.4 (`cauchy:rat`)**: Rational-coefficient reciprocal Cauchy root bound `‖u_0‖ ≤ 1 + (p - 1)/(2^{1/t_1} - 1)`, the prime-independent linear threshold `n ≤ n^*(t_1) < (2 / ln 2) t_1 < 2.89 t_1`, and explicit values `n^*(1)=1, n^*(2)=3, n^*(3)=5, n^*(4)=9`.
-/

/-! ## Theorem 3.3 (`flat:curved`): Degree Cancellation and Twisted Chern-Class Bounds -/

/-- Degree cancellation in Theorem 3.3 (`flat:curved`): if `N_j · deg(Q) = L_0 ≤ C(t, j)(p - 1)^j deg(Q)`
with `deg(Q) ≥ 1` and `L_0 ∈ ℕ`, then `0 ≤ N_j ≤ C(t, j)(p - 1)^j`, independent of `deg(Q)`. -/
theorem flat_curved_deg_cancel {p t j degQ L₀ : ℕ} (hdeg : 1 ≤ degQ) (hp : 1 ≤ p)
    {N_j : ℚ} (hEq : N_j * (degQ : ℚ) = (L₀ : ℚ))
    (hLe : L₀ ≤ Nat.choose t j * (p - 1) ^ j * degQ) :
    0 ≤ N_j ∧ N_j ≤ (Nat.choose t j : ℚ) * ((p : ℚ) - 1) ^ j := by
  have hdeg_pos : (0 : ℚ) < (degQ : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hdeg
  have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  constructor
  · have hmul : 0 ≤ N_j * (degQ : ℚ) := by rw [hEq]; exact Nat.cast_nonneg L₀
    exact nonneg_of_mul_nonneg_left hmul hdeg_pos
  · have hLeQ : (L₀ : ℚ) ≤ ((Nat.choose t j : ℚ) * ((p : ℚ) - 1) ^ j) * (degQ : ℚ) := by
      have hcast : (L₀ : ℚ) ≤ ((Nat.choose t j * (p - 1) ^ j * degQ : ℕ) : ℚ) := by
        exact_mod_cast hLe
      simpa [Nat.cast_mul, Nat.cast_pow, hp1] using hcast
    rw [← hEq] at hLeQ
    exact le_of_mul_le_mul_right hLeQ hdeg_pos

/-- Exact binomial-subset identity `C(t - r, j - r) * C(t, r) = C(t, j) * C(j, r)` for `r ≤ j ≤ t`. -/
lemma choose_sub_mul_choose {t j r : ℕ} (hrj : r ≤ j) (_hjt : j ≤ t) :
    Nat.choose (t - r) (j - r) * Nat.choose t r = Nat.choose t j * Nat.choose j r := by
  have h1 := Nat.choose_mul (n := t) (k := j) (s := r) hrj
  linarith

/-- Twisted norm-image Chern-class bounds in Theorem 3.3 (`flat:curved`) and Lemma 3.4 (`dbl:push`):
if `N_0 = 1` and `0 ≤ N_r ≤ C(t, r)(p - 1)^r`, then
`C(t, j) ≤ m_j ≤ C(t, j) p^j` for all `0 ≤ j ≤ t`. -/
theorem twistedChern_bounds {p t j : ℕ} (_hp : 1 ≤ p) (hjt : j ≤ t)
    {N : Fin (t + 1) → ℚ} (hN : NormImageBounds p t N) :
    (Nat.choose t j : ℚ) ≤ twistedChern t N j ∧
    twistedChern t N j ≤ (Nat.choose t j : ℚ) * (p : ℚ) ^ j := by
  unfold twistedChern
  constructor
  · have h0 : (0 : ℕ) ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ j)
    have hnonneg : ∀ r ∈ Finset.range (j + 1),
        0 ≤ (if hr : r ≤ t then (Nat.choose (t - r) (j - r) : ℚ) * N ⟨r, Nat.lt_succ_of_le hr⟩ else 0) := by
      intro r _
      split_ifs with hr
      · exact mul_nonneg (Nat.cast_nonneg _) (hN.2 ⟨r, Nat.lt_succ_of_le hr⟩).1
      · exact le_rfl
    have hle := Finset.single_le_sum hnonneg h0
    have hzero_le : (0 : ℕ) ≤ t := Nat.zero_le t
    simp only [hzero_le, ↓reduceDIte, Nat.sub_zero, hN.1, mul_one] at hle
    exact hle
  · calc
      ∑ r ∈ Finset.range (j + 1),
          (if hr : r ≤ t then (Nat.choose (t - r) (j - r) : ℚ) * N ⟨r, Nat.lt_succ_of_le hr⟩ else 0)
        ≤ ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose (t - r) (j - r) : ℚ) * ((Nat.choose t r : ℚ) * ((p : ℚ) - 1) ^ r)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hrt : r ≤ t := le_trans hrj hjt
          simp only [hrt, ↓reduceDIte]
          exact mul_le_mul_of_nonneg_left (hN.2 ⟨r, Nat.lt_succ_of_le hrt⟩).2 (Nat.cast_nonneg _)
      _ = ∑ r ∈ Finset.range (j + 1),
          (Nat.choose t j : ℚ) * ((Nat.choose j r : ℚ) * ((p : ℚ) - 1) ^ r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hmul : (Nat.choose (t - r) (j - r) : ℚ) * (Nat.choose t r : ℚ) =
              (Nat.choose t j : ℚ) * (Nat.choose j r : ℚ) := by
            exact_mod_cast choose_sub_mul_choose hrj hjt
          linear_combination ((p : ℚ) - 1) ^ r * hmul
      _ = (Nat.choose t j : ℚ) * ∑ r ∈ Finset.range (j + 1),
          ((p : ℚ) - 1) ^ r * (1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ = (Nat.choose t j : ℚ) * (((p : ℚ) - 1) + 1) ^ j := by
          rw [← add_pow ((p : ℚ) - 1) 1 j]
      _ = (Nat.choose t j : ℚ) * (p : ℚ) ^ j := by
          ring

/-- Positivity of `twistedChern t N j` for `0 ≤ j ≤ t`: `1 ≤ m_j`. -/
theorem one_le_twistedChern {p t j : ℕ} (hp : 1 ≤ p) (hjt : j ≤ t)
    {N : Fin (t + 1) → ℚ} (hN : NormImageBounds p t N) :
    1 ≤ twistedChern t N j := by
  have h1 := (twistedChern_bounds hp hjt hN).1
  have hpos : (1 : ℚ) ≤ (Nat.choose t j : ℚ) := by
    exact_mod_cast Nat.choose_pos hjt
  exact le_trans hpos h1

/-! ## Lemma 4.1 (`cramer:segre`): Cramer's-Rule Global Generation -/

/-- Every `2 × 2` Cramer functional `σ_{αβ} = ℓ_β e_α^∨ - ℓ_α e_β^∨` annihilates `ℓ`. -/
theorem cramer_annihilates {k : Type*} [CommRing k] {b : ℕ}
    (ℓ : Fin b → k) (α β : Fin b) :
    cramerFunctional ℓ α β ℓ = 0 := by
  change ℓ β * ℓ α - ℓ α * ℓ β = 0
  ring

/-- **Lemma 4.1 (`cramer:segre`, Cramer's-rule global generation):**
Over any field `k`, whenever `ℓ = m_z(v_0) ∈ k^b` is nonzero, the `2 × 2` Cramer sections
`σ_{αβ} = ℓ_β e_α^∨ - ℓ_α e_β^∨` span the entire dual fibre `{φ ∈ (k^b)^∨ : φ(ℓ) = 0}`
of `𝒬_d^∨(1)_z`. -/
theorem cramer_spans_ker {k : Type*} [Field k] {b : ℕ}
    (ℓ : Fin b → k) (hℓ : ℓ ≠ 0) :
    Submodule.span k (Set.range (fun p : Fin b × Fin b => cramerFunctional ℓ p.1 p.2)) =
      LinearMap.ker (LinearMap.applyₗ (R := k) ℓ) := by
  have hne : ∃ β : Fin b, ℓ β ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (funext h)
  obtain ⟨β₀, hβ₀⟩ := hne
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl⟩
    exact cramer_annihilates ℓ α β
  · intro φ hφ
    change φ ℓ = 0 at hφ
    have hdecom : φ = ∑ α : Fin b, (φ (Pi.single α 1) * (ℓ β₀)⁻¹) • cramerFunctional ℓ α β₀ := by
      apply LinearMap.ext
      intro v
      have hv : v = ∑ α : Fin b, v α • Pi.single α (1 : k) := by
        ext i
        simp [Pi.single_apply]
      have hℓ_eq : ℓ = ∑ α : Fin b, ℓ α • Pi.single α (1 : k) := by
        ext i
        simp [Pi.single_apply]
      have hφv : φ v = ∑ α : Fin b, v α * φ (Pi.single α 1) := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul, smul_eq_mul]
      have hφℓ : ∑ α : Fin b, ℓ α * φ (Pi.single α 1) = 0 := by
        have : φ ℓ = ∑ α : Fin b, ℓ α * φ (Pi.single α 1) := by
          conv_lhs => rw [hℓ_eq]
          simp [map_sum, map_smul, smul_eq_mul]
        exact this.symm.trans hφ
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul, cramerFunctional, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [hφv]
      have hsimp :
          ∑ α : Fin b, φ (Pi.single α 1) * (ℓ β₀)⁻¹ * (ℓ β₀ * v α - ℓ α * v β₀) =
          (∑ α : Fin b, v α * φ (Pi.single α 1)) -
            (v β₀ * (ℓ β₀)⁻¹) * (∑ α : Fin b, ℓ α * φ (Pi.single α 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        field_simp [hβ₀]
      rw [hsimp, hφℓ, mul_zero, sub_zero]
    rw [hdecom]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(α, β₀), rfl⟩

/-! ## Theorem 4.3 (`dbl:sign`): All-Odd-`n ≥ 1` Sign-Reinforcement Elimination -/

/-- **Theorem 4.3 (`dbl:sign`, sign-reinforcement elimination core):**
Given `p ≥ 3`, `d_0 ≥ 1`, `D_n = p * d_0`, `1 ≤ a ≤ t_Q`, `κ_Q = t_Q - a + 1`,
curved norm-image Chern bounds `N_0 = 1, 0 ≤ N_r ≤ C(t_Q, r)(p - 1)^r`,
`degY ≥ 1`, dual-Segre degrees `σ : ℕ → ℚ` with `σ 0 = degY` and `(-1)^r σ_r ≥ 0` for `r ≥ 1`
(Lemma 4.1), the Whitney-sum vanishing identity
`∑_{r=0}^{κ_Q} m_{κ_Q - r} (-1 / D_n)^{κ_Q - r} σ_r = 0` is impossible. -/
theorem dbl_sign_contradiction {p d₀ tQ a degY : ℕ}
    (hp : 3 ≤ p) (hd₀ : 1 ≤ d₀) (ha : 1 ≤ a) (hat : a ≤ tQ) (hdegY : 1 ≤ degY)
    {N : Fin (tQ + 1) → ℚ} (hN : NormImageBounds p tQ N)
    {σ : ℕ → ℚ} (hσ0 : σ 0 = (degY : ℚ))
    (hσpos : ∀ r : ℕ, 1 ≤ r → r ≤ tQ - a + 1 → 0 ≤ (-1 : ℚ) ^ r * σ r)
    (hvanish : ∑ r ∈ Finset.range (tQ - a + 2),
      twistedChern tQ N (tQ - a + 1 - r) *
        (-(1 : ℚ) / ((p * d₀ : ℕ) : ℚ)) ^ (tQ - a + 1 - r) * σ r = 0) :
    False := by
  set κQ := tQ - a + 1
  set Dn : ℚ := ((p * d₀ : ℕ) : ℚ)
  have hDn_pos : (0 : ℚ) < Dn := by
    dsimp only [Dn]
    have : 0 < p * d₀ := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hκ_le : κQ ≤ tQ := by omega
  have hmul :
      (-1 : ℚ) ^ κQ *
        (∑ r ∈ Finset.range (κQ + 1),
          twistedChern tQ N (κQ - r) * (-(1 : ℚ) / Dn) ^ (κQ - r) * σ r) = 0 := by
    rw [hvanish, mul_zero]
  have hrew :
      (-1 : ℚ) ^ κQ *
        (∑ r ∈ Finset.range (κQ + 1),
          twistedChern tQ N (κQ - r) * (-(1 : ℚ) / Dn) ^ (κQ - r) * σ r) =
      ∑ r ∈ Finset.range (κQ + 1),
        (twistedChern tQ N (κQ - r) / Dn ^ (κQ - r)) * ((-1 : ℚ) ^ r * σ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrκ : r ≤ κQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow_neg : (-(1 : ℚ) / Dn) ^ (κQ - r) = (-1 : ℚ) ^ (κQ - r) / Dn ^ (κQ - r) := by
      rw [div_pow]
    have hsign : (-1 : ℚ) ^ κQ * (-1 : ℚ) ^ (κQ - r) = (-1 : ℚ) ^ r := by
      have h1 : (-1 : ℚ) ^ κQ = (-1 : ℚ) ^ r * (-1 : ℚ) ^ (κQ - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrκ]
      rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hpow_neg]
    calc
      (-1 : ℚ) ^ κQ * (twistedChern tQ N (κQ - r) * ((-1 : ℚ) ^ (κQ - r) / Dn ^ (κQ - r)) * σ r)
        = (twistedChern tQ N (κQ - r) / Dn ^ (κQ - r)) *
            (((-1 : ℚ) ^ κQ * (-1 : ℚ) ^ (κQ - r)) * σ r) := by ring
      _ = (twistedChern tQ N (κQ - r) / Dn ^ (κQ - r)) * ((-1 : ℚ) ^ r * σ r) := by rw [hsign]
  rw [hrew] at hmul
  have hsum_pos :
      0 < ∑ r ∈ Finset.range (κQ + 1),
        (twistedChern tQ N (κQ - r) / Dn ^ (κQ - r)) * ((-1 : ℚ) ^ r * σ r) := by
    have h0mem : (0 : ℕ) ∈ Finset.range (κQ + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ κQ)
    have hterm_nonneg : ∀ r ∈ Finset.range (κQ + 1),
        0 ≤ (twistedChern tQ N (κQ - r) / Dn ^ (κQ - r)) * ((-1 : ℚ) ^ r * σ r) := by
      intro r hr
      have hrκ : r ≤ κQ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hm_pos : 0 ≤ twistedChern tQ N (κQ - r) :=
        le_trans zero_le_one (one_le_twistedChern (by omega) (by omega) hN)
      have hdiv_nonneg : 0 ≤ twistedChern tQ N (κQ - r) / Dn ^ (κQ - r) :=
        div_nonneg hm_pos (pow_nonneg (le_of_lt hDn_pos) _)
      by_cases hr0 : r = 0
      · subst hr0
        rw [pow_zero, one_mul, hσ0]
        exact mul_nonneg hdiv_nonneg (Nat.cast_nonneg degY)
      · exact mul_nonneg hdiv_nonneg (hσpos r (Nat.pos_of_ne_zero hr0) hrκ)
    have h0pos :
        0 < (twistedChern tQ N (κQ - 0) / Dn ^ (κQ - 0)) * ((-1 : ℚ) ^ 0 * σ 0) := by
      rw [Nat.sub_zero, pow_zero, one_mul, hσ0]
      have hm1 : (1 : ℚ) ≤ twistedChern tQ N κQ := one_le_twistedChern (by omega) hκ_le hN
      have hdeg_pos : (0 : ℚ) < (degY : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hdegY
      exact mul_pos (div_pos (lt_of_lt_of_le zero_lt_one hm1) (pow_pos hDn_pos κQ)) hdeg_pos
    exact lt_of_lt_of_le h0pos (Finset.single_le_sum hterm_nonneg h0mem)
  linarith

/-! ## Lemma 4.4 (`cauchy:rat`): Rational-Coefficient Cauchy Root Bound and `p`-Independent Thresholds -/

/-- **Lemma 4.4(a), Part 1 (`cauchy:rat`):** `P_rec(0) = ∑_{j=0}^{t_1} N_j ≥ 1 > 0`. -/
theorem cauchy_rat_eval_zero {p t₁ : ℕ} {N : Fin (t₁ + 1) → ℚ}
    (hN : NormImageBounds p t₁ N) :
    1 ≤ (reciprocalPoly t₁ N).eval 0 := by
  unfold reciprocalPoly
  change 1 ≤ Polynomial.evalRingHom (0 : ℚ) _
  rw [map_sum]
  have h0 : (⟨0, Nat.zero_lt_succ t₁⟩ : Fin (t₁ + 1)) ∈ Finset.univ := Finset.mem_univ _
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (t₁ + 1))),
      0 ≤ Polynomial.evalRingHom (0 : ℚ) (Polynomial.C (N j) * (Polynomial.X + 1) ^ (t₁ - j.1)) := by
    intro j _
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow, mul_one]
    exact (hN.2 j).1
  have hle := Finset.single_le_sum hnonneg h0
  have h0eq : Polynomial.evalRingHom (0 : ℚ)
      (Polynomial.C (N ⟨0, Nat.zero_lt_succ t₁⟩) * (Polynomial.X + 1) ^ (t₁ - 0)) = 1 := by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      zero_add, one_pow, mul_one]
    exact hN.1
  rw [← h0eq]
  exact hle

/-- Helper: `(2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 > 0` for `t₁ ≥ 1`. -/
lemma two_rpow_inv_sub_one_pos {t₁ : ℕ} (ht₁ : 1 ≤ t₁) :
    0 < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := by
  have ht_pos : (0 : ℝ) < 1 / (t₁ : ℝ) := by positivity
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / (t₁ : ℝ)) :=
    Real.one_lt_rpow (by norm_num) ht_pos
  linarith

/-- **Lemma 4.4(a), Part 2 (`cauchy:rat`):** Every complex root `u_0 ∈ ℂ` of `P_rec(u) = 0`
satisfies `‖u_0‖ ≤ 1 + (p - 1) / (2^{1/t_1} - 1)`. -/
theorem cauchy_rat_root_bound {p t₁ : ℕ} (hp : 3 ≤ p) (ht₁ : 1 ≤ t₁)
    {N : Fin (t₁ + 1) → ℚ} (hN : NormImageBounds p t₁ N)
    {u₀ : ℂ} (hroot : ((reciprocalPoly t₁ N).map (algebraMap ℚ ℂ)).eval u₀ = 0) :
    ‖u₀‖ ≤ 1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) := by
  have hden_pos : 0 < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := two_rpow_inv_sub_one_pos ht₁
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  set z : ℂ := u₀ + 1
  by_cases hz : z = 0
  · have hu : u₀ = -1 := eq_neg_of_add_eq_zero_left hz
    rw [hu, norm_neg, norm_one]
    have hfrac : 0 ≤ ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) :=
      div_nonneg (le_of_lt hp1_pos) (le_of_lt hden_pos)
    linarith
  · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    -- Evaluate P_rec at u₀ in ℂ
    have heval : ∑ j : Fin (t₁ + 1), (N j : ℂ) * z ^ (t₁ - j.1) = 0 := by
      rw [reciprocalPoly, Polynomial.map_sum] at hroot
      change Polynomial.evalRingHom u₀ _ = 0 at hroot
      rw [map_sum] at hroot
      simpa only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        eq_ratCast] using hroot
    let j0 : Fin (t₁ + 1) := ⟨0, Nat.zero_lt_succ t₁⟩
    -- Split off the j = 0 term (N 0 = 1)
    have hsplit : z ^ t₁ = - ∑ j ∈ Finset.univ.erase j0,
        (N j : ℂ) * z ^ (t₁ - j.1) := by
      have hsum := Finset.add_sum_erase Finset.univ
        (fun j : Fin (t₁ + 1) => (N j : ℂ) * z ^ (t₁ - j.1))
        (Finset.mem_univ j0)
      rw [heval] at hsum
      simp only [j0, hN.1, Nat.sub_zero, Rat.cast_one, one_mul] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    -- Divide by z^{t₁} and take norms
    have h1_le : (1 : ℝ) ≤ (1 + ((p : ℝ) - 1) / ‖z‖) ^ t₁ - 1 := by
      have hdiv : (1 : ℂ) = - ∑ j ∈ Finset.univ.erase j0,
          (N j : ℂ) * (z ^ j.1)⁻¹ := by
        have hzt : z ^ t₁ ≠ 0 := pow_ne_zero t₁ hz
        have hstep : (1 : ℂ) = (- ∑ j ∈ Finset.univ.erase j0, (N j : ℂ) * z ^ (t₁ - j.1)) * (z ^ t₁)⁻¹ := by
          rw [← hsplit, mul_inv_cancel₀ hzt]
        rw [hstep, neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.1 ≤ t₁ := Nat.lt_succ_iff.mp j.2
        have hpow : z ^ t₁ = z ^ (t₁ - j.1) * z ^ j.1 := by
          rw [← pow_add, Nat.sub_add_cancel hj]
        rw [hpow, mul_inv, mul_assoc, ← mul_assoc (z ^ (t₁ - j.1)),
          mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul]
      have hnorm_eq : (1 : ℝ) = ‖∑ j ∈ Finset.univ.erase j0,
          (N j : ℂ) * (z ^ j.1)⁻¹‖ := by
        rw [← norm_neg, ← hdiv, norm_one]
      calc
        (1 : ℝ) = ‖∑ j ∈ Finset.univ.erase j0,
            (N j : ℂ) * (z ^ j.1)⁻¹‖ := hnorm_eq
        _ ≤ ∑ j ∈ Finset.univ.erase j0,
            ‖(N j : ℂ) * (z ^ j.1)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase j0,
            (Nat.choose t₁ j.1 : ℝ) * (((p : ℝ) - 1) / ‖z‖) ^ j.1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, norm_inv, norm_pow, Complex.norm_ratCast]
            have hNj0 : (0 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (hN.2 j).1
            have hNj_le : (N j : ℝ) ≤ (Nat.choose t₁ j.1 : ℝ) * ((p : ℝ) - 1) ^ j.1 := by
              have hq := (hN.2 j).2
              have hr : (N j : ℝ) ≤ (((Nat.choose t₁ j.1 : ℚ) * ((p : ℚ) - 1) ^ j.1 : ℚ) : ℝ) := by
                exact_mod_cast hq
              simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using hr
            rw [abs_of_nonneg hNj0, div_pow, ← mul_div_assoc, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_right hNj_le (pow_nonneg (le_of_lt hz_norm) j.1)
        _ = (∑ j : Fin (t₁ + 1),
              (Nat.choose t₁ j.1 : ℝ) * (((p : ℝ) - 1) / ‖z‖) ^ j.1) - 1 := by
            have hsum := Finset.add_sum_erase Finset.univ
              (fun j : Fin (t₁ + 1) => (Nat.choose t₁ j.1 : ℝ) * (((p : ℝ) - 1) / ‖z‖) ^ j.1)
              (Finset.mem_univ j0)
            simp only [j0, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hsum
            linarith
        _ = (1 + ((p : ℝ) - 1) / ‖z‖) ^ t₁ - 1 := by
            congr 1
            rw [add_comm (1 : ℝ), add_pow (((p : ℝ) - 1) / ‖z‖) (1 : ℝ) t₁, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    have h2_le : (2 : ℝ) ≤ (1 + ((p : ℝ) - 1) / ‖z‖) ^ t₁ := by linarith
    have hbase_nonneg : 0 ≤ 1 + ((p : ℝ) - 1) / ‖z‖ := by positivity
    have hpow_le : (2 : ℝ) ^ (1 / (t₁ : ℝ)) ≤ 1 + ((p : ℝ) - 1) / ‖z‖ := by
      have h1 := Real.rpow_le_rpow (by norm_num) h2_le (by positivity : (0 : ℝ) ≤ 1 / (t₁ : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg] at h1
      have ht_ne : (t₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel ht_ne, Real.rpow_one] at h1
      exact h1
    have hz_le : ‖z‖ ≤ ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) := by
      have hdiff : (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 ≤ ((p : ℝ) - 1) / ‖z‖ := by linarith
      rw [le_div_iff₀ hz_norm] at hdiff
      rw [le_div_iff₀ hden_pos]
      linarith
    have htri : ‖u₀‖ ≤ 1 + ‖z‖ := by
      have hu : u₀ = z - 1 := by simp [z]
      calc ‖u₀‖ = ‖z - 1‖ := by rw [hu]
        _ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ = 1 + ‖z‖ := by rw [norm_one, add_comm]
    linarith

/-- Helper: `Real.log 2 / t₁ < 2^{1/t₁} - 1` for `t₁ ≥ 1`. -/
lemma log_two_div_lt_two_rpow_sub_one {t₁ : ℕ} (ht₁ : 1 ≤ t₁) :
    Real.log 2 / (t₁ : ℝ) < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := by
  have ht_pos : (0 : ℝ) < (t₁ : ℝ) := by positivity
  have hx_pos : 0 < Real.log 2 / (t₁ : ℝ) := div_pos (Real.log_pos (by norm_num)) ht_pos
  have hexp : Real.exp (Real.log 2 / (t₁ : ℝ)) = (2 : ℝ) ^ (1 / (t₁ : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_one_div]
  rw [← hexp]
  have h := Real.add_one_lt_exp (ne_of_gt hx_pos)
  linarith

/-- **Lemma 4.4(b) (`cauchy:rat`):** Prime-independent threshold `d_0 ≤ d_0^*(t_1)` and
`n = 2 d_0 - 1 ≤ n^*(t_1) < (2 / ln 2) t_1 < 2.89 t_1`. -/
theorem cauchy_rat_threshold {p t₁ d₀ : ℕ} (hp : 3 ≤ p) (ht₁ : 1 ≤ t₁) (hd₀ : 1 ≤ d₀)
    (hDn : ((p * d₀ : ℕ) : ℝ) ≤ 1 + ((p : ℝ) - 1) / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1)) :
    d₀ ≤ d0Star t₁ ∧
    2 * d₀ - 1 ≤ nStar t₁ ∧
    (nStar t₁ : ℝ) < (2 / Real.log 2) * (t₁ : ℝ) ∧
    (nStar t₁ : ℝ) < (289 / 100 : ℝ) * (t₁ : ℝ) := by
  have hden_pos : 0 < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := two_rpow_inv_sub_one_pos ht₁
  set A : ℝ := 1 / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1)
  have h2le : (2 : ℝ) ^ (1 / (t₁ : ℝ)) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (t₁ : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [div_le_one (by positivity : (0 : ℝ) < (t₁ : ℝ))]
          exact_mod_cast ht₁
      _ = 2 := Real.rpow_one 2
  have hA_ge_one : 1 ≤ A := by
    rw [one_le_div hden_pos]
    linarith
  have hd₀_le_A : (d₀ : ℝ) ≤ A := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hmul : (p : ℝ) * (d₀ : ℝ) ≤ (p : ℝ) * A := by
      have hDn' : (p : ℝ) * (d₀ : ℝ) ≤ 1 + ((p : ℝ) - 1) * A := by
        simpa [Nat.cast_mul, A, div_eq_mul_inv] using hDn
      linarith
    exact le_of_mul_le_mul_left hmul hp_pos
  have hd₀_le_star : d₀ ≤ d0Star t₁ := Nat.le_floor hd₀_le_A
  have hn_le_star : 2 * d₀ - 1 ≤ nStar t₁ := by
    unfold nStar
    omega
  have hA_lt : A < (t₁ : ℝ) / Real.log 2 := by
    have hlt := log_two_div_lt_two_rpow_sub_one ht₁
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht_pos : (0 : ℝ) < (t₁ : ℝ) := by positivity
    rw [show A = 1 / ((2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1) from rfl, div_lt_div_iff₀ hden_pos hlog_pos]
    rw [div_lt_iff₀ ht_pos] at hlt
    linarith
  have hd₀Star_ge_one : 1 ≤ d0Star t₁ := Nat.le_floor (by simpa [A] using hA_ge_one)
  have hnStar_lt_log : (nStar t₁ : ℝ) < (2 / Real.log 2) * (t₁ : ℝ) := by
    have hfloor_le : (d0Star t₁ : ℝ) ≤ A := Nat.floor_le (by linarith)
    have hn_cast : (nStar t₁ : ℝ) = 2 * (d0Star t₁ : ℝ) - 1 := by
      unfold nStar
      have h2 : 1 ≤ 2 * d0Star t₁ := by omega
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hn_cast]
    have h2A : 2 * A < (2 / Real.log 2) * (t₁ : ℝ) := by
      have : (2 / Real.log 2) * (t₁ : ℝ) = 2 * ((t₁ : ℝ) / Real.log 2) := by ring
      rw [this]
      linarith
    linarith
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by
    -- Real.log_two_gt_d9 : 0.6931471803 < Real.log 2
    linarith [Real.log_two_gt_d9]
  have h2_div_log : (2 / Real.log 2 : ℝ) < 289 / 100 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  have hnStar_lt_289 : (nStar t₁ : ℝ) < (289 / 100 : ℝ) * (t₁ : ℝ) := by
    have ht_pos : (0 : ℝ) < (t₁ : ℝ) := by positivity
    calc (nStar t₁ : ℝ) < (2 / Real.log 2) * (t₁ : ℝ) := hnStar_lt_log
      _ < (289 / 100 : ℝ) * (t₁ : ℝ) := mul_lt_mul_of_pos_right h2_div_log ht_pos
  exact ⟨hd₀_le_star, hn_le_star, hnStar_lt_log, hnStar_lt_289⟩

/-- Helper to certify exact values of `d0Star t₁` by integer power inequalities:
if `2 * k^t₁ ≤ (k + 1)^t₁` and `(k + 2)^t₁ < 2 * (k + 1)^t₁`, then `d0Star t₁ = k`. -/
lemma d0Star_eq_of_pow {t₁ k : ℕ} (ht₁ : 1 ≤ t₁) (hk : 1 ≤ k)
    (hlo : 2 * (k : ℝ) ^ t₁ ≤ (k + 1 : ℝ) ^ t₁)
    (hhi : (k + 2 : ℝ) ^ t₁ < 2 * (k + 1 : ℝ) ^ t₁) :
    d0Star t₁ = k := by
  have hden_pos : 0 < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := two_rpow_inv_sub_one_pos ht₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht_ne : (t₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hpow : (2 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ t₁ := by
      have : (1 + 1 / (k : ℝ)) ^ t₁ = ((k + 1 : ℝ) / (k : ℝ)) ^ t₁ := by
        congr 1; field_simp
      rw [this, div_pow, le_div_iff₀ (pow_pos hk_pos t₁)]
      linarith
    have h1 := Real.rpow_le_rpow (by norm_num) hpow (by positivity : (0 : ℝ) ≤ 1 / (t₁ : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel ht_ne, Real.rpow_one] at h1
    have h2 : (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 ≤ 1 / (k : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hk_pos)
    rwa [mul_one_div_cancel (ne_of_gt hk_pos)] at h3
  · rw [div_lt_iff₀ hden_pos]
    have hpow : (1 + 1 / ((k : ℝ) + 1)) ^ t₁ < (2 : ℝ) := by
      have : (1 + 1 / ((k : ℝ) + 1)) ^ t₁ = (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ t₁ := by
        congr 1; field_simp; ring
      rw [this, div_pow, div_lt_iff₀ (pow_pos hk1_pos t₁)]
      linarith
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (by positivity : (0 : ℝ) < 1 / (t₁ : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel ht_ne, Real.rpow_one] at h1
    have h2 : 1 / ((k : ℝ) + 1) < (2 : ℝ) ^ (1 / (t₁ : ℝ)) - 1 := by linarith
    have h3 := mul_lt_mul_of_pos_left h2 hk1_pos
    rw [mul_one_div_cancel (ne_of_gt hk1_pos)] at h3
    linarith

/-- Explicit numerical threshold values stated in Lemma 4.4(b):
`n^*(1) = 1`, `n^*(2) = 3`, `n^*(3) = 5`, `n^*(4) = 9`. -/
theorem nStar_explicit_values :
    nStar 1 = 1 ∧ nStar 2 = 3 ∧ nStar 3 = 5 ∧ nStar 4 = 9 := by
  have h1 : d0Star 1 = 1 := d0Star_eq_of_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : d0Star 2 = 2 := d0Star_eq_of_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : d0Star 3 = 3 := d0Star_eq_of_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : d0Star 4 = 5 := d0Star_eq_of_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [nStar, h1, h2, h3, h4]
  norm_num

/-! ## Non-Vacuous Compiled Witnesses -/

/-- Concrete non-vacuous witness for `CauchyRoot`: `p = 3`, `t₁ = 3`, `deg(Q) = 5`,
`N = (1, 2, 1, 0)` satisfying `NormImageBounds 3 3 N`, `P_rec(0) = 4 ≥ 1`,
and `n^*(3) = 5`. -/
theorem cauchy_root_witness :
    let N : Fin 4 → ℚ := ![1, 2, 1, 0]
    NormImageBounds 3 3 N ∧
    (reciprocalPoly 3 N).eval 0 = 4 ∧
    twistedChern 3 N 2 = 8 ∧
    nStar 3 = 5 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_, nStar_explicit_values.2.2.1⟩
  · intro j
    fin_cases j <;> norm_num [Nat.choose]
  · unfold reciprocalPoly
    rw [Fin.sum_univ_four]
    norm_num [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  · unfold twistedChern
    simp [Finset.sum_range_succ]
    norm_num

end CarlssonTowers
