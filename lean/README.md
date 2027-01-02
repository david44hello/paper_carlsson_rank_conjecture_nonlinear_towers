<!-- LIVE-LINKS-START -->
**Lean 4 checked all proofs. Comparator matched all 34 compared declarations to their standalone Lean statements. nanoda checked the exported proof terms.**

**Partial formalization.** Of the 44 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (34 mapped comparison rows covering all 13 numbered results and 10 unmapped rows), this package proves Lemma 4.4 in full and proves the complete algebraic, commutative-algebra, linear-algebra, polynomial-root, number-theoretic, and inductive telescoping engines of Theorem 2.1(a)–(b), Corollary 2.3(a), Lemma 3.1, Theorem 3.2(a)–(b), Theorem 3.3, Lemma 3.4, Lemma 4.1, Lemma 4.2(a)–(b), Theorem 4.3, Theorem 4.5(a)–(b), Theorem 5.1, and Theorem 5.2, together with four concrete compiled non-vacuous witnesses. The remaining 10 unmapped rows—covering the topological Borel spectral sequence of finite free $E$-CW complexes, Carlson's Koszul modules and Rickard's singularity-category equivalence, scheme-theoretic Bertini slicing, Milne's $\ell$-adic Weak Lefschetz/Gysin/K\"unneth theorems, Deligne's SGA~7~II and Grothendieck's SGA~2 Lefschetz theorems, and Fulton's localized Porteous and Eagon--Northcott flat-perturbation intersection theory—are outside the comparison scope of this package.

All 34 compared proofs and all 4 compiled witnesses use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and declare zero custom axioms. In the three tower-assembly theorems (`nonsplit_trivial_norm_tower`, `tower_single_stage`, `tower_multi_stage_full`), the published rank lower bound $\sigma \ge h - 3 \Rightarrow \dim_k M \ge 2^h$ (and $\sigma = h \Rightarrow \dim_k M \ge 2^h$) from Theorem 3.1 of the cited paper (doi:10.5281/zenodo.25821280) is passed as an explicit typed hypothesis.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 34 compared proofs, 4 compiled witnesses, and supporting modules. | Passed |
| Comparator | All 34 compared theorems match their standalone Lean statements. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_carlsson_rank_conjecture_nonlinear_towers/
<!-- LIVE-LINKS-END -->

# Algebraic, commutative-algebra, and root-sieve engines for nonlinear transgression-tower cases of Carlsson's rank conjecture

Dave Goel · [Nonlinear Transgression-Tower Cases of Carlsson's (1986) Rank Conjecture Hold](https://doi.org/10.5281/zenodo.25867539)

The [claim map](CLAIM_MAP.tsv) tracks all 44 rows from Sections 2–5 of version 1 of the paper (34 mapped comparison rows covering all 13 numbered results, and 10 unmapped rows recording the unformalized topological, étale-cohomological, and intersection-theoretic foundations).

Theorem numbers as in version 1 of the paper.

## Formalized and compared results (34 declarations across all 13 numbered results)

### Section 2 · Non-split multi-stage Koszul perfection and support-codimension localization (`CarlssonTowers/KoszulDescent.lean`)

- **Theorem 2.1(a) (`ci:nonsplit`)**:
  - `CarlssonTowers.snake_regularity_ses`: snake-lemma regularity transfer on a short exact sequence `0 → A → B → C → 0` when `f` is a nonzerodivisor on `A` and `C`.
  - `CarlssonTowers.filtration_regularity_step`: transfers nonzerodivisor regularity from the graded subquotients `F^q / F^{q+1}` of a finite decreasing filtration to the unquotiented module `N` with no splitting hypothesis, and proves `f • x ∈ F^q → x ∈ F^q`.
  - `CarlssonTowers.exact_of_contracting_homotopy`: proves `ker m = range m` whenever `m² = 0` and `d ∘ m + m ∘ d = u • id` for a unit `u`.
  - `CarlssonTowers.exact_of_filtration_exact`: proves exactness of a finitely filtered differential module from exactness on every graded subquotient (valid for both `+m` and `-m`, covering the `(-1)^q` differential sign).
  - `CarlssonTowers.pow_annihilates_of_filtration`: proves `x^{s+1} • M = 0` whenever `x` annihilates every graded subquotient of a length-`(s + 1)` filtration.
- **Theorem 2.1(b) (`ci:nonsplit`)**:
  - `CarlssonTowers.rank_variety_peeling`: deduces `u ∉ V_M` from Carlson's rank-variety tensor-product identity `V_tensor = V_P ∩ V_M` when `u ∈ V_P` and `u ∉ V_tensor`.
  - `CarlssonTowers.prime_of_truncPoly`: proves that for every `p ≥ 1`, every prime ideal `Q` of `Λ = R[t]/(t^p)` contains `t` and equals `(Q ∩ R) Λ + (t)`.
- **Corollary 2.3(a) (`nonsplit:apps`)**:
  - `CarlssonTowers.nonsplit_trivial_norm_tower`: strong-induction proof of `c_{i_q} ≥ r_{i_q} - r_{i_{q-1}}`, telescoping `σ = h`, and `dim_k M ≥ 2^h` taking Theorem 3.1 of doi:10.5281/zenodo.25821280 as an explicit typed hypothesis.

### Section 3 & Lemma 4.2 · Double-nonlinear `Q × Y` geometry and curved Chern bounds (`CarlssonTowers/DoubleNonlinearGeom.lean`, `CarlssonTowers/CauchyRoot.lean`)

- **Lemma 3.1 (`dbl:jac`)**:
  - `CarlssonTowers.dbl_jac_char_p_derivation_vanishes`: proves that every `k`-derivation `D` on a characteristic-`p` `k`-algebra kills `f^p` and every linear combination `∑_a z_a (F_a)^p`, uniformly for all `deg(Q)` and all `p ∣ d_0`.
  - `CarlssonTowers.dbl_jac_tangent_iff`: proves the `T_z Y` directional-derivative characterization on the affine tangent hyperplane `{w ∈ T̂_z Y : w_{a_0} = 0}` when `P(z_0) = 0`.
  - `CarlssonTowers.dbl_jac_frobenius_complement_span` & `CarlssonTowers.dbl_jac_frobenius_height_bound`: over any perfect field `k` of characteristic `p`, proves the Frobenius-inverse semilinear complement-span identity and Krull height bound `ht(F '' L̂) ≤ ht(F '' T̂) + c` in any catenary Noetherian ring `A` with common prime `m` containing `F(L̂)`.
  - `CarlssonTowers.dbl_jac_codim_arithmetic`: derives `codim_{Q × Y}(Σ) ≥ Δ` and `codim_{ℋ_{Q,Y}}(Σ) ≥ Δ - 1`.
- **Theorem 3.2 (`dbl:wl`)**:
  - `CarlssonTowers.dbl_wl_dim_bounds`: Bertini slice dimension arithmetic `d' ≥ 2 k_0 + 1 ≥ 3`, `d' - 1 ≥ 2 k_0`, `2 q < d'`, and `2 q - 2 < d' - 1`.
  - `CarlssonTowers.dbl_wl_kunneth_gysin_injection`: proves `ker(H_1 ↦ -H_2 / D_n) = (D_n H_1 + H_2)` in `H_Y[H_1]` and deduces injectivity of `ι : H_Y ↪ H_{Ω'}` with `H_1 = -H_2 / D_n` for any `K`-algebra map whose kernel is the Gysin ideal `(D_n H_1 + H_2)`.
- **Theorem 3.3 (`flat:curved`)**:
  - `CarlssonTowers.flat_curved_deg_cancel`: degree-independent cancellation of `deg(Q) ≥ 1`, yielding `0 ≤ N_j ≤ C(t, j)(p - 1)^j`.
  - `CarlssonTowers.twistedChern_bounds`: exact binomial proof of `C(t, j) ≤ m_j ≤ C(t, j) p^j` for `m_j = ∑_{r=0}^j C(t - r, j - r) N_r`.
- **Lemma 3.4 (`dbl:push`)**:
  - `CarlssonTowers.dbl_push_stratification_dim`: proves the transverse stratification dimension drop `dim(E_F ∩ F^{-1}(X')) ≤ d' - 1 < d'`.
- **Lemma 4.2 (`ci:slice`)**:
  - `CarlssonTowers.ci_slice_dim_bounds`: complete-intersection slice dimension bounds (`d_Q = c + 2 k_0 + 1 ≥ 3`, `d_Y = 2 k_0 + 1 ≥ 3`, `Δ_{Y,Q} = 2 k_0 + 2`).
  - `CarlssonTowers.ci_slice_inductive_prime_avoidance`: unconditional inductive prime-avoidance height-raising lemma over any infinite field `k` and Noetherian ring `A`.

### Section 4–5 · Sign-reinforcement, rational reciprocal root sieve, and transgression towers (`CarlssonTowers/CauchyRoot.lean`, `CarlssonTowers/RootSieve.lean`)

- **Lemma 4.1 (`cramer:segre`)**:
  - `CarlssonTowers.cramer_annihilates` & `CarlssonTowers.cramer_spans_ker`: proves unconditionally over any field `k` that the `2 × 2` Cramer functionals `σ_{αβ} = ℓ_β e_α^∨ - ℓ_α e_β^∨` annihilate `ℓ = m_z(v_0)` and span `ker(eval_ℓ)` whenever `ℓ ≠ 0`.
- **Theorem 4.3 (`dbl:sign`)**:
  - `CarlssonTowers.dbl_sign_contradiction`: proves unconditionally that the Whitney-sum vanishing identity, twisted Chern bounds, and dual-Segre positivity yield a contradiction for every odd `n ≥ 1` and every `p ∣ d_0`.
- **Lemma 4.4 (`cauchy:rat`, formalized in full)**:
  - `CarlssonTowers.cauchy_rat_eval_zero`: `P_rec(0) ≥ 1 > 0`.
  - `CarlssonTowers.cauchy_rat_root_bound`: every complex root `u_0 ∈ ℂ` of `P_rec(u) = 0` satisfies `‖u_0‖ ≤ 1 + (p - 1) / (2^{1/t_1} - 1)`.
  - `CarlssonTowers.cauchy_rat_threshold`: `d_0 ≤ d_0^*(t_1)` and `2 d_0 - 1 ≤ n^*(t_1) < (2 / ln 2) t_1 < 2.89 t_1`.
  - `CarlssonTowers.nStar_explicit_values`: `n^*(1) = 1`, `n^*(2) = 3`, `n^*(3) = 5`, `n^*(4) = 9`.
- **Theorem 4.5 (`dbl:root`)**:
  - `CarlssonTowers.dbl_root_divisibility`: polynomial factorization `Q_poly * R = P(-x / D_n)`, exact binomial identity `P_rec(u) = ∑ m_q u^{t_Q - q}`, and reciprocal divisibility `D_n^a R̃(u / D_n) ∣ P_rec(u)` in `ℚ[u]`.
  - `CarlssonTowers.dbl_root_master_bound`: proves `r_a ≠ 0`, Vieta complex root existence, and `D_n |r_a|^{1/a} ≤ 1 + (p - 1)/(2^{1/t_1} - 1)`.
  - `CarlssonTowers.dbl_root_integrality_p_power`: proves `r_a ∈ ℤ[1/p] ∧ δ r_a ∈ ℤ → δ_p r_a ∈ ℤ` (`δ_p = p^{ν_p(δ)}`).
  - `CarlssonTowers.dbl_root_complete_intersection_and_b2r`: derives all three threshold conclusions of Theorem 4.5(a)–(b): `n ≤ n^*(t_1) < 2.89 t_1` (when `r_a ∈ ℤ`), `D_n ≤ δ_p^{1/a}(1 + (p - 1)/(2^{1/t_1} - 1))` (when `r_a ∈ ℤ[1/p]`), and `D_n ≤ δ^{1/a}(1 + (p - 1)/(2^{1/t_1} - 1))`.
- **Theorems 5.1 (`tower:single`) & 5.2 (`tower:full`)**:
  - `CarlssonTowers.odd_linear_threshold_implies_gt_nStar`: monotonicity of `d_0^*(t)` and `n^*(t)` plus the odd-degree jump `n ≥ 2.89 B → n ≥ 2 d_0^*(B) + 1` and `n > n^*(t_1)` for all `1 ≤ t_1 ≤ B`.
  - `CarlssonTowers.tower_single_stage` & `CarlssonTowers.tower_multi_stage_full`: inductive stage-by-stage codimension bounds, telescoping `σ ≥ h - 3`, and `dim_k M ≥ 2^h` taking Theorem 3.1 of doi:10.5281/zenodo.25821280 as an explicit typed hypothesis.

The [standalone statements](RegistryChallenge.lean) give all hypotheses. The [audit](AUDIT.md) lists the kernel axioms used by each proof.

## What to read

- [Defs.lean](CarlssonTowers/Defs.lean): shared definitions for all 34 compared statements.
- [KoszulDescent.lean](CarlssonTowers/KoszulDescent.lean): proofs for Theorem 2.1(a)–(b), Corollary 2.3(a), and `koszul_descent_witness`.
- [DoubleNonlinearGeom.lean](CarlssonTowers/DoubleNonlinearGeom.lean): proofs for Lemma 3.1, Theorem 3.2(a)–(b), Lemma 3.4, Lemma 4.2(a)–(b), and `double_nonlinear_geom_witness`.
- [CauchyRoot.lean](CarlssonTowers/CauchyRoot.lean): proofs for Theorem 3.3, Lemma 4.1, Theorem 4.3, Lemma 4.4(a)–(b), and `cauchy_root_witness`.
- [RootSieve.lean](CarlssonTowers/RootSieve.lean): proofs for Theorem 4.5(a)–(b), Theorems 5.1–5.2, and `remark_5_3_tower_witness`.
- [Guide](WHAT_TO_READ.md): module-by-module reading guide and explicit scope boundaries.

## Reproduce the checks

Use Lean 4.37.1 with the pinned Mathlib revision. Run these commands from this directory, keeping the repository layout intact.

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

The first command verifies the frozen statement checksums, scans the sources, builds the library and challenge modules, and audits the kernel axioms. The last command compares the solution against the standalone statements. The template in `RegistryChallenge.lean` deliberately leaves the 34 compared proofs open; `RegistrySolution.lean` imports `CarlssonTowers` and never imports the template.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
