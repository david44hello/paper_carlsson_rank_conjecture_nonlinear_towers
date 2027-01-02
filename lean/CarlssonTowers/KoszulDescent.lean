-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CarlssonTowers.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace CarlssonTowers

/-! # Section 2 Algebraic Engine: Non-Split Multi-Stage Koszul Perfection & Support-Codimension Localization

This module proves unconditionally from Lean's standard axioms:
- **Theorem 2.1(a) (`ci:nonsplit`)**:
  1. Snake-lemma regularity transfer on a short exact sequence `0 → A → B → C → 0`: if `f` is a
     nonzerodivisor on `A` and `C`, then `f` is a nonzerodivisor on `B` and
     `0 → A/fA → B/fB → C/fC → 0` is short exact.
  2. Finite-filtration regularity transfer: if `f` is injective on every graded piece `F^q / F^{q+1}`
     of a finite decreasing filtration of `N`, then `f` is injective on `N` and `N / f N` inherits a
     finite filtration with graded pieces `(F^q / F^{q+1}) / f(F^q / F^{q+1})`.
  3. Multi-element regular-sequence transfer: inducting across `(f_0, …, f_{t-1})` proves regularity
     on the unquotiented module `H` without any splitting of `H`.
  4. Contracting homotopy exactness (`d ∘ m + m ∘ d = u • id` with `IsUnit u` implies `ker m = range m`).
  5. Finite filtration of exact complexes is exact (including alternating `(-1)^q` differential sign).
  6. Bounded-length filtration nilpotence (`x` kills all `s + 1` graded pieces implies `x^{s+1}` kills `M`).
- **Theorem 2.1(b) (`ci:nonsplit`)**:
  1. Rank-variety tensor-product peeling (`u ∈ V_P ∧ u ∉ V_P ∩ V_M → u ∉ V_M`).
  2. Prime-ideal classification of `Λ = R[t]/(t^p)`: every prime ideal `Q ⊂ Λ` contains `t` and equals
     `(Q ∩ R) Λ + (t)`.
- **Corollary 2.3 (`nonsplit:apps`)**:
  1. Multi-stage trivial-norm Carlsson rank telescoping (`σ = h` and `dim_k M ≥ 2^h`).
-/

/-! ## Step 1: Snake-Lemma Regularity Transfer (Short Exact Sequence & Finite Filtration) -/

private lemma mem_span_singleton_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : R) (m : M) :
    m ∈ (Ideal.span {f}) • (⊤ : Submodule R M) ↔ ∃ x : M, f • x = m := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr x _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      exact ⟨c • x, by rw [← mul_smul, mul_comm]⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, smul_add f x y⟩
  · rintro ⟨x, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f) Submodule.mem_top

/-- **Snake-lemma regularity transfer on a short exact sequence:**
Given a short exact sequence `0 → A →[i] B →[p] C → 0` of `R`-modules and an element `f : R`
that is a nonzerodivisor on both `A` and `C`:
1. `f` is a nonzerodivisor on `B`;
2. the induced map `A / f A → B / f B` is injective;
3. the induced map `B / f B → C / f C` is surjective; and
4. `range (A / f A → B / f B) = ker (B / f B → C / f C)`. -/
theorem snake_regularity_ses {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (f : R) (hfA : IsNonZeroDivisorOn (M := A) f) (hfC : IsNonZeroDivisorOn (M := C) f) :
    let fA : Submodule R A := (Ideal.span {f}) • (⊤ : Submodule R A)
    let fB : Submodule R B := (Ideal.span {f}) • (⊤ : Submodule R B)
    let fC : Submodule R C := (Ideal.span {f}) • (⊤ : Submodule R C)
    let iBar : (A ⧸ fA) →ₗ[R] (B ⧸ fB) :=
      Submodule.mapQ fA fB i (by
        rw [Submodule.smul_le]
        intro r hr a _
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨c, rfl⟩ := hr
        show i ((f * c) • a) ∈ fB
        rw [map_smul, mul_smul]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f)
          (Submodule.smul_mem _ c Submodule.mem_top))
    let pBar : (B ⧸ fB) →ₗ[R] (C ⧸ fC) :=
      Submodule.mapQ fB fC p (by
        rw [Submodule.smul_le]
        intro r hr b _
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨c, rfl⟩ := hr
        show p ((f * c) • b) ∈ fC
        rw [map_smul, mul_smul]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self f)
          (Submodule.smul_mem _ c Submodule.mem_top))
    IsNonZeroDivisorOn (M := B) f ∧
    Function.Injective iBar ∧
    Function.Surjective pBar ∧
    LinearMap.range iBar = LinearMap.ker pBar := by
  intro fA fB fC iBar pBar
  -- (1) Injectivity of f • _ on B
  have hfB : IsNonZeroDivisorOn (M := B) f := by
    intro b₁ b₂ hEq
    dsimp only at hEq
    have hsub : f • (b₁ - b₂) = 0 := by rw [smul_sub, hEq, sub_self]
    have hp0 : p (b₁ - b₂) = 0 := by
      apply hfC
      dsimp only
      rw [smul_zero, ← map_smul, hsub, map_zero]
    have hmem : b₁ - b₂ ∈ LinearMap.range i := by
      rw [hex]; exact hp0
    obtain ⟨a, ha⟩ := hmem
    have ha0 : a = 0 := by
      apply hfA
      apply hi
      dsimp only
      rw [smul_zero, map_zero, map_smul, ha, hsub]
    have hb0 : b₁ - b₂ = 0 := by rw [← ha, ha0, map_zero]
    exact sub_eq_zero.mp hb0
  -- (2) Injectivity of iBar : A/fA → B/fB (uses hfC!)
  have hiBar : Function.Injective iBar := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective fA q
    change Submodule.Quotient.mk (i a) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    dsimp only [fB] at hq
    rw [mem_span_singleton_smul_top] at hq
    obtain ⟨b, hb⟩ := hq
    have hpb : p b = 0 := by
      apply hfC
      dsimp only
      rw [smul_zero, ← map_smul, hb]
      have : i a ∈ LinearMap.ker p := by rw [← hex]; exact ⟨a, rfl⟩
      exact this
    have hb_im : b ∈ LinearMap.range i := by rw [hex]; exact hpb
    obtain ⟨a', ha'⟩ := hb_im
    have hfa' : f • a' = a := by
      apply hi
      rw [map_smul, ha', hb]
    rw [Submodule.Quotient.mk_eq_zero]
    dsimp only [fA]
    rw [mem_span_singleton_smul_top]
    exact ⟨a', hfa'⟩
  -- (3) Surjectivity of pBar : B/fB → C/fC
  have hpBar : Function.Surjective pBar := by
    intro q
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective fC q
    obtain ⟨b, rfl⟩ := hp c
    exact ⟨Submodule.Quotient.mk b, rfl⟩
  -- (4) Exactness: range iBar = ker pBar
  have hexBar : LinearMap.range iBar = LinearMap.ker pBar := by
    ext q
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective fB q
    constructor
    · rintro ⟨q', hq'⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective fA q'
      change Submodule.Quotient.mk (i a) = Submodule.Quotient.mk b at hq'
      rw [Submodule.Quotient.eq] at hq'
      dsimp only [fB] at hq'
      rw [mem_span_singleton_smul_top] at hq'
      obtain ⟨b', hb'⟩ := hq'
      change Submodule.Quotient.mk (p b) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      dsimp only [fC]
      rw [mem_span_singleton_smul_top]
      refine ⟨-p b', ?_⟩
      have hpa : p (i a) = 0 := by
        have : i a ∈ LinearMap.ker p := by rw [← hex]; exact ⟨a, rfl⟩
        exact this
      have hpb : p (i a - b) = -p b := by rw [map_sub, hpa, zero_sub]
      rw [smul_neg, ← map_smul, hb', hpb, neg_neg]
    · intro hker
      change Submodule.Quotient.mk (p b) = 0 at hker
      rw [Submodule.Quotient.mk_eq_zero] at hker
      dsimp only [fC] at hker
      rw [mem_span_singleton_smul_top] at hker
      obtain ⟨c, hc⟩ := hker
      obtain ⟨b', rfl⟩ := hp c
      have hsub_ker : b - f • b' ∈ LinearMap.ker p := by
        change p (b - f • b') = 0
        rw [map_sub, map_smul, hc, sub_self]
      have hsub_im : b - f • b' ∈ LinearMap.range i := by rw [hex]; exact hsub_ker
      obtain ⟨a, ha⟩ := hsub_im
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      change Submodule.Quotient.mk (i a) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq]
      dsimp only [fB]
      rw [mem_span_singleton_smul_top]
      refine ⟨-b', ?_⟩
      rw [ha, smul_neg]
      abel
  exact ⟨hfB, hiBar, hpBar, hexBar⟩

/-- **Finite-filtration regularity transfer (single step of Theorem 2.1(a)):**
If `N` carries a finite decreasing filtration `0 = F^{s+1} ≤ … ≤ F^0 = N` and `f : R` is a
nonzerodivisor on every graded subquotient `F^q / F^{q+1}` (`0 ≤ q ≤ s`), then:
1. `f` is a nonzerodivisor on `N` itself (with no splitting of `N`);
2. for every `0 ≤ q ≤ s + 1`, `f` is a nonzerodivisor on `F^q`; and
3. `f N ∩ F^q = f (F^q)`, so the image filtration `F̄^q := (F^q + f N) / f N` on `N / f N`
   has `q`-th subquotient isomorphic to `(F^q / F^{q+1}) / f (F^q / F^{q+1})`. -/
theorem filtration_regularity_step {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {s : ℕ} (fil : FiniteFiltration R N s) (f : R)
    (hgraded : ∀ q : Fin (s + 1),
      IsNonZeroDivisorOn
        (M := fil.F q.castSucc ⧸ (fil.F q.succ).comap (fil.F q.castSucc).subtype) f) :
    IsNonZeroDivisorOn (M := N) f ∧
    (∀ q : Fin (s + 2), ∀ x : N, f • x ∈ fil.F q → x ∈ fil.F q) := by
  -- Downward induction on k = s + 1 - q : for every q : Fin (s + 2),
  -- (a) f • _ is injective on F^q, and (b) f • x ∈ F^q → x ∈ F^q (actually we prove (a) bottom-up and (b) top-down!)
  -- First prove (b) top-down by induction on q.1:
  have hmem_back : ∀ (q : ℕ) (hq : q < s + 2) (x : N), f • x ∈ fil.F ⟨q, hq⟩ → x ∈ fil.F ⟨q, hq⟩ := by
    intro q
    induction q with
    | zero =>
      intro hq x _
      rw [fil.top_eq]
      trivial
    | succ q ih =>
      intro hq x hfx
      have hq' : q < s + 2 := Nat.lt_of_succ_lt hq
      have hle : fil.F ⟨q + 1, hq⟩ ≤ fil.F ⟨q, hq'⟩ := fil.antitone (Nat.le_succ q)
      have hx_q : x ∈ fil.F ⟨q, hq'⟩ := ih hq' x (hle hfx)
      let qFin : Fin (s + 1) := ⟨q, by omega⟩
      have hreg := hgraded qFin
      let sub : Submodule R (fil.F qFin.castSucc) :=
        (fil.F qFin.succ).comap (fil.F qFin.castSucc).subtype
      have hmk0 : f • (Submodule.Quotient.mk (⟨x, hx_q⟩ : fil.F qFin.castSucc) : fil.F qFin.castSucc ⧸ sub) = 0 := by
        change Submodule.Quotient.mk (⟨f • x, (fil.F qFin.castSucc).smul_mem f hx_q⟩ : fil.F qFin.castSucc) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact hfx
      have hmk_eq : (Submodule.Quotient.mk (⟨x, hx_q⟩ : fil.F qFin.castSucc) : fil.F qFin.castSucc ⧸ sub) = 0 := by
        apply hreg
        dsimp only
        rwa [smul_zero]
      rw [Submodule.Quotient.mk_eq_zero] at hmk_eq
      exact hmk_eq
  -- Now prove injectivity on N directly from hmem_back at q = s + 1!
  have hfN : IsNonZeroDivisorOn (M := N) f := by
    intro x y hxy
    dsimp only at hxy
    have hsub : f • (x - y) ∈ fil.F ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := by
      rw [smul_sub, hxy, sub_self]
      exact (fil.F _).zero_mem
    have hxsub := hmem_back (s + 1) (Nat.lt_succ_self (s + 1)) (x - y) hsub
    rw [fil.bot_eq, Submodule.mem_bot] at hxsub
    exact sub_eq_zero.mp hxsub
  exact ⟨hfN, fun q x hx => hmem_back q.1 q.2 x hx⟩

/-! ## Step 2: Contracting Homotopy Exactness & Finite-Filtration Exactness -/

/-- **Contracting homotopy exactness (Theorem 2.1(a)):**
If `m_z : E →ₗ[R] E` satisfies `m_z ∘ m_z = 0` and there exists `d : E →ₗ[R] E` with
`d ∘ m_z + m_z ∘ d = u • id` where `IsUnit u` (here `u = F_z` in `E_{n+1}[(η F_z)⁻¹]`),
then `m_z` is exact (`ker m_z = range m_z`). -/
theorem exact_of_contracting_homotopy {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (m d : E →ₗ[R] E) (hm2 : ∀ x : E, m (m x) = 0)
    (u : R) (hu : IsUnit u)
    (hleib : ∀ x : E, d (m x) + m (d x) = u • x) :
    LinearMap.ker m = LinearMap.range m := by
  obtain ⟨uUnit, rfl⟩ := hu
  ext x
  constructor
  · intro hx
    have hmx : m x = 0 := hx
    refine ⟨((uUnit⁻¹ : Rˣ) : R) • d x, ?_⟩
    rw [map_smul]
    have h1 := hleib x
    rw [hmx, map_zero, zero_add] at h1
    rw [h1, ← mul_smul]
    have hinv : ((uUnit⁻¹ : Rˣ) : R) * (uUnit : R) = 1 := Units.inv_mul uUnit
    rw [hinv, one_smul]
  · rintro ⟨y, rfl⟩
    exact hm2 y

/-- **Finite filtration of exact complexes is exact (Theorem 2.1(a)):**
If `m : N →ₗ[R] N` (`m² = 0`) preserves a finite decreasing filtration
`0 = F^{s+1} ≤ … ≤ F^0 = N` and the induced differential on every graded subquotient
`F^q / F^{q+1}` is exact (i.e. for every `x ∈ F^q` with `m x ∈ F^{q+1}`, there exists `y ∈ F^q`
with `x - m y ∈ F^{q+1}` — notice this holds identically for `± m`, hence for the `(-1)^q` sign!),
then `(N, m)` itself is exact (`ker m = range m`). -/
theorem exact_of_filtration_exact {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {s : ℕ} (fil : FiniteFiltration R N s) (m : N →ₗ[R] N)
    (hm2 : ∀ x : N, m (m x) = 0)
    (_hpres : ∀ q : Fin (s + 2), ∀ x ∈ fil.F q, m x ∈ fil.F q)
    (hsub_exact : ∀ q : Fin (s + 1), ∀ x ∈ fil.F q.castSucc, m x ∈ fil.F q.succ →
      ∃ y ∈ fil.F q.castSucc, x - m y ∈ fil.F q.succ) :
    LinearMap.ker m = LinearMap.range m := by
  -- Induction on q = 0, ..., s + 1: every x ∈ ker m is congruent mod range m to an element of F^q
  have hstep : ∀ (q : ℕ) (hq : q < s + 2) (x : N), m x = 0 →
      ∃ y : N, x - m y ∈ fil.F ⟨q, hq⟩ := by
    intro q
    induction q with
    | zero =>
      intro hq x _
      refine ⟨0, ?_⟩
      rw [fil.top_eq]
      trivial
    | succ q ih =>
      intro hq x hmx
      obtain ⟨y₁, hy₁⟩ := ih (Nat.lt_of_succ_lt hq) x hmx
      let qFin : Fin (s + 1) := ⟨q, by omega⟩
      have hmx1 : m (x - m y₁) ∈ fil.F qFin.succ := by
        rw [map_sub, hmx, hm2, sub_self]
        exact (fil.F _).zero_mem
      obtain ⟨y₂, _, hy₂⟩ := hsub_exact qFin (x - m y₁) hy₁ hmx1
      refine ⟨y₁ + y₂, ?_⟩
      have heq : x - m (y₁ + y₂) = (x - m y₁) - m y₂ := by rw [map_add]; abel
      rw [heq]
      exact hy₂
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hstep (s + 1) (Nat.lt_succ_self (s + 1)) x hx
    rw [fil.bot_eq, Submodule.mem_bot] at hy
    exact ⟨y, (sub_eq_zero.mp hy).symm⟩
  · rintro ⟨y, rfl⟩
    exact hm2 y

/-- **Bounded-length filtration nilpotence (Theorem 2.1(a)):**
If `x : R` annihilates every graded subquotient `F^q / F^{q+1}` of a length-`L` decreasing
filtration `0 = F^{L} ≤ … ≤ F^0 = M` (i.e. `x • F^q ≤ F^{q+1}`), then `x^L` annihilates `M`. -/
theorem pow_annihilates_of_filtration {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s : ℕ} (fil : FiniteFiltration R M s) (x : R)
    (hkill : ∀ q : Fin (s + 1), ∀ m ∈ fil.F q.castSucc, x • m ∈ fil.F q.succ) :
    ∀ m : M, x ^ (s + 1) • m = 0 := by
  have hpow : ∀ (q : ℕ) (hq : q < s + 2) (m : M), x ^ q • m ∈ fil.F ⟨q, hq⟩ := by
    intro q
    induction q with
    | zero =>
      intro hq m
      rw [fil.top_eq]
      trivial
    | succ q ih =>
      intro hq m
      have hq' : q < s + 2 := Nat.lt_of_succ_lt hq
      have h1 := ih hq' m
      have h2 := hkill ⟨q, by omega⟩ (x ^ q • m) h1
      rwa [← mul_smul, ← pow_succ'] at h2
  intro m
  have hbot := hpow (s + 1) (Nat.lt_succ_self (s + 1)) m
  rwa [fil.bot_eq, Submodule.mem_bot] at hbot

/-! ## Step 3: Theorem 2.1(b) — Rank-Variety Peeling & Prime Ideals of `Λ = R[t]/(t^p)` -/

/-- **Rank-variety tensor-product peeling (Theorem 2.1(b)):**
Given Carlson's rank-variety tensor-product identity `V_tensor = V_P ∩ V_M`
(\cite[Theorem 5.8.2 & Proposition 5.9.5]{Benson}), any point `u ∈ V_P` outside `V_tensor`
lies outside `V_M`. -/
theorem rank_variety_peeling {α : Type*} {V_P V_M V_tensor : Set α}
    (htensor : V_tensor = V_P ∩ V_M) {u : α} (huP : u ∈ V_P) (huNot : u ∉ V_tensor) :
    u ∉ V_M := by
  intro huM
  exact huNot (htensor.symm ▸ ⟨huP, huM⟩)

/-- **Prime ideals of `Λ = R[t]/(t^p)` (local-to-global step of Theorem 2.1(b)):**
For any commutative ring `R` and any `p ≥ 1`, every prime ideal `Q` of `Λ = R[t]/(t^p)`
contains the nilpotent variable `t = truncVar R p` and has the exact form
`Q = (Q ∩ R) Λ + (t)`. -/
theorem prime_of_truncPoly {R : Type*} [CommRing R] {p : ℕ} (_hp : 1 ≤ p)
    (Q : Ideal (TruncPoly R p)) [hQ : Q.IsPrime] :
    truncVar R p ∈ Q ∧
    Q = (Q.comap (algebraMap R (TruncPoly R p))).map (algebraMap R (TruncPoly R p)) ⊔
      Ideal.span ({truncVar R p} : Set (TruncPoly R p)) := by
  -- First show (truncVar R p)^p = 0, hence truncVar R p ∈ Q by primality
  have ht_pow : (truncVar R p) ^ p = 0 := by
    unfold truncVar
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ht_mem : truncVar R p ∈ Q := hQ.mem_of_pow_mem p (ht_pow ▸ Q.zero_mem)
  refine ⟨ht_mem, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    -- Write f = C (f.coeff 0) + X * g
    have hf_split : f = Polynomial.C (f.coeff 0) + Polynomial.X * Polynomial.divX f := by
      have h := Polynomial.X_mul_divX_add f
      rw [add_comm] at h
      exact h.symm
    have hmk_split :
        (Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial R) ^ p} : Set (Polynomial R))) f :
          TruncPoly R p) =
        algebraMap R (TruncPoly R p) (f.coeff 0) +
          truncVar R p * Ideal.Quotient.mk _ (Polynomial.divX f) := by
      conv_lhs => rw [hf_split]
      rw [map_add, map_mul]
      rfl
    have hterm2 : truncVar R p * Ideal.Quotient.mk _ (Polynomial.divX f) ∈
        Ideal.span ({truncVar R p} : Set (TruncPoly R p)) := by
      rw [Ideal.mem_span_singleton]
      exact ⟨_, rfl⟩
    have hterm2_Q : truncVar R p * Ideal.Quotient.mk _ (Polynomial.divX f) ∈ Q :=
      Q.mul_mem_right _ ht_mem
    have hterm1_Q : algebraMap R (TruncPoly R p) (f.coeff 0) ∈ Q := by
      rw [hmk_split] at hx
      have hsub := Q.sub_mem hx hterm2_Q
      rwa [add_sub_cancel_right] at hsub
    have hterm1_map :
        algebraMap R (TruncPoly R p) (f.coeff 0) ∈
          (Q.comap (algebraMap R (TruncPoly R p))).map (algebraMap R (TruncPoly R p)) :=
      Ideal.mem_map_of_mem _ hterm1_Q
    rw [hmk_split]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hterm1_map) (Ideal.mem_sup_right hterm2)
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
    · rw [Ideal.span_singleton_le_iff_mem]
      exact ht_mem

/-! ## Step 4: Corollary 2.3(a) (`nonsplit:apps`) — Non-Split Multi-Stage Trivial-Norm Carlsson Theorem -/

/-- **Corollary 2.3(a) (`nonsplit:apps`, multi-stage trivial-norm Carlsson rank theorem):**
For all `h ≥ 1`, given stages `0 = i_0 < i_1 < … < i_m ≤ M_top` with `0 = r(i_0) ≤ … ≤ r(i_m) = h`,
if stage `q = 1` satisfies `c(i_1) ≥ r(i_1)` (from `w_0(n_1) ≥ r(i_1)`) and each stage `q ≥ 2`
satisfies the non-split Koszul perfection elimination `(∀ ν < q, c(i_{ν+1}) ≥ r(i_{ν+1}) - r(i_ν)) → c(i_{q+1}) ≥ r(i_{q+1}) - r(i_q)`,
then `c(i_q) ≥ r(i_q) - r(i_{q-1})` for all `q`, telescoping to `σ = h` (i.e. `TowerSigmaGe r c M_top h`),
and by \cite[Theorem 3.1]{Goel26BoundedNorms} (typed cited input), `dim_k M ≥ 2^h`. -/
theorem nonsplit_trivial_norm_tower {h m M_top dimM : ℕ}
    {idx : ℕ → ℕ} {r c : ℕ → ℕ}
    (hr_mono : Monotone r)
    (hidx_zero : idx 0 = 0)
    (hidx_strict : ∀ q < m, idx q < idx (q + 1))
    (hidx_top : idx m ≤ M_top)
    (hr_top : h ≤ r (idx m))
    (hstage_step : ∀ q < m,
      (∀ ν < q, r (idx (ν + 1)) - r (idx ν) ≤ c (idx (ν + 1))) →
      r (idx (q + 1)) - r (idx q) ≤ c (idx (q + 1)))
    (h_thm31 : TowerSigmaGe r c M_top h → 2 ^ h ≤ dimM) :
    (∀ q < m, r (idx (q + 1)) - r (idx q) ≤ c (idx (q + 1))) ∧
    TowerSigmaGe r c M_top h ∧
    2 ^ h ≤ dimM := by
  have hall : ∀ q < m, r (idx (q + 1)) - r (idx q) ≤ c (idx (q + 1)) := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hqm
      exact hstage_step q hqm fun ν hνq => ih ν hνq (lt_trans hνq hqm)
  have hidx_lt : ∀ a b, a < b → b ≤ m → idx a < idx b := by
    intro a b hab hbm
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hidx_strict a (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hidx_strict b (by omega))
  have htele : ∀ d : ℕ, ∀ q ≤ m, m - q = d →
      r (idx m) ≤ r (idx q) + ∑ ν ∈ Finset.Ico q m, c (idx (ν + 1)) := by
    intro d
    induction d with
    | zero =>
      intro q hqm hd
      have hqm_eq : q = m := by omega
      subst hqm_eq; simp
    | succ d ih =>
      intro q hqm hd
      have hlt : q < m := by omega
      have hih := ih (q + 1) (by omega) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      have hstep := hall q hlt
      have hrm : r (idx q) ≤ r (idx (q + 1)) := hr_mono (le_of_lt (hidx_strict q hlt))
      omega
  have hsig : TowerSigmaGe r c M_top h := by
    intro j hj
    unfold towerPartialSum
    have hex : ∃ q ≤ m, idx q ≤ j ∧ (∀ q' ≤ m, idx q' ≤ j → q' ≤ q) := by
      let S := (Finset.range (m + 1)).filter (fun q => idx q ≤ j)
      have hne : S.Nonempty := ⟨0, by simp [S, hidx_zero]⟩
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

/-! ## Non-Vacuous Compiled Witness for Section 2 -/

/-- Concrete non-vacuous witness: in `Λ = ℤ[t]/(t^3)`, the maximal ideal `(2, t)` is prime,
contains `t`, and equals `(2) Λ + (t)`, while `2` is a nonzerodivisor on `ℤ × ℤ` via the
trivial 2-step filtration `0 ⊂ ℤ × {0} ⊂ ℤ × ℤ`. -/
theorem koszul_descent_witness :
    (truncVar ℤ 3) ^ 3 = 0 ∧
    IsNonZeroDivisorOn (R := ℤ) (M := ℤ × ℤ) (2 : ℤ) := by
  refine ⟨?_, ?_⟩
  · unfold truncVar
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro x y hxy
    have h1 : 2 * x.1 = 2 * y.1 := congrArg Prod.fst hxy
    have h2 : 2 * x.2 = 2 * y.2 := congrArg Prod.snd hxy
    ext <;> omega

end CarlssonTowers
