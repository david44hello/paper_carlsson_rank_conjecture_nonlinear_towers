# What to Read — `CarlssonTowers` (Lean 4.37.1)

This guide explains the module layout, proof architecture, non-vacuous compiled witnesses, and exact scope boundaries of the Lean 4.37.1 formalization for *Nonlinear Transgression-Tower Cases of Carlsson's (1986) Rank Conjecture Hold* (version 1, `doi:10.5281/zenodo.25867539`).

Theorem numbers match version 1 of the paper.

## 1. Entry Points and Verification Files

- `CarlssonTowers/Defs.lean`: Every shared definition referenced by the 34 compared theorem statements (`FiniteFiltration`, `IsNonZeroDivisorOn`, `prefixIdeal`, `IsWeaklyRegularOn`, `TruncPoly`, `truncVar`, `IsHomogeneousIdeal`, `irrelevantIdeal`, `NormImageBounds`, `twistedChern`, `cramerFunctional`, `d0Star`, `nStar`, `reciprocalPoly`, `chernPolyR`, `shiftedPolyP`, `monicReciprocalR`, `IsSegreInverse`, `pPart`, `towerPartialSum`, `TowerSigmaGe`).
- `RegistryChallenge.lean`: Standalone statements of all 34 compared theorems together with verbatim copies of the definitions from `Defs.lean`. Never imports `CarlssonTowers`.
- `RegistrySolution.lean`: Imports `CarlssonTowers` and supplies all 34 verified proofs. Never imports `RegistryChallenge`.
- `CLAIM_MAP.tsv`: Row-by-row correspondence between all 13 numbered results of version 1 of the paper (44 total rows: 34 mapped comparison rows + 10 explicitly documented unmapped foundation rows).
- `PrintAxioms.lean` and `AUDIT.md`: Verified `#print axioms` output confirming every compared theorem and compiled witness depends solely on `propext`, `Classical.choice`, and `Quot.sound` (zero custom axioms, zero `sorry`).
- `scripts/check.sh` and `scripts/audit.py`: End-to-end checksum, source-scan, cold-build, and axiom-audit harness.

## 2. Module-by-Module Guide and Non-Vacuous Witnesses

1. **`CarlssonTowers/KoszulDescent.lean`** (Section 2: Theorem 2.1, Corollary 2.3):
   - Proves the snake-lemma regularity transfer (`snake_regularity_ses`), non-split finite-filtration regularity transfer (`filtration_regularity_step`), contracting-homotopy exactness (`exact_of_contracting_homotopy`), exactness of finitely filtered complexes (`exact_of_filtration_exact`), bounded-length filtration nilpotence (`pow_annihilates_of_filtration`), rank-variety peeling (`rank_variety_peeling`), prime-ideal classification `Q = (Q ∩ R)Λ + (t)` of `Λ = R[t]/(t^p)` (`prime_of_truncPoly`), and the multi-stage trivial-norm telescoping rank theorem (`nonsplit_trivial_norm_tower`).
   - Compiled witness: `koszul_descent_witness` (explicit nilpotence in `ℤ[t]/(t^3)` and nonzerodivisor check on `ℤ × ℤ`).

2. **`CarlssonTowers/DoubleNonlinearGeom.lean`** (Section 3 & Lemma 4.2: Lemma 3.1, Theorem 3.2, Lemma 3.4, Lemma 4.2):
   - Proves characteristic-`p` derivation vanishing on `p`-th powers and `P_z(u)` (`dbl_jac_char_p_derivation_vanishes`), `T_z Y` directional-derivative characterization (`dbl_jac_tangent_iff`), Frobenius-inverse semilinear complement span (`dbl_jac_frobenius_complement_span`) and Krull height bound in catenary Noetherian rings (`dbl_jac_frobenius_height_bound`), fibre-dimension codimension arithmetic (`dbl_jac_codim_arithmetic`), Bertini slice dimension arithmetic (`dbl_wl_dim_bounds`), exact Künneth–Gysin quotient isomorphism and injection `ι_q` with `H_1 = -H_2 / D_n` (`dbl_wl_kunneth_gysin_injection`), stratification dimension drop (`dbl_push_stratification_dim`), slicing dimension arithmetic (`ci_slice_dim_bounds`), and inductive prime-avoidance height raising over infinite fields (`ci_slice_inductive_prime_avoidance`).
   - Compiled witness: `double_nonlinear_geom_witness`.

3. **`CarlssonTowers/CauchyRoot.lean`** (Sections 3–4: Theorem 3.3, Lemma 4.1, Theorem 4.3, Lemma 4.4):
   - Proves degree-independent flat-perturbation cancellation (`flat_curved_deg_cancel`) and exact binomial twisted Chern bounds `C(t, j) ≤ m_j ≤ C(t, j) p^j` (`twistedChern_bounds`), `2 × 2` Cramer-rule annihilation and full dual-fibre spanning (`cramer_annihilates`, `cramer_spans_ker`), the all-odd-`n ≥ 1` sign-reinforcement elimination contradiction (`dbl_sign_contradiction`), and **Lemma 4.4 in full** (`cauchy_rat_eval_zero`, `cauchy_rat_root_bound`, `cauchy_rat_threshold`, `nStar_explicit_values`).
   - Compiled witness: `cauchy_root_witness` (`p = 3`, `t₁ = 3`, `N = ![1, 2, 1, 0]`, `P_rec(0) = 4`, `m_2 = 8`, `n^*(3) = 5`).

4. **`CarlssonTowers/RootSieve.lean`** (Sections 4–5: Theorem 4.5, Theorems 5.1–5.2):
   - Proves power-series polynomial factorization (`poly_factor_of_segre_vanish`), exact binomial reciprocal identity `P_rec(u) = ∑ m_q u^{t_Q - q}` (`reciprocalPoly_eq_sum_twistedChern`), reciprocal divisibility `D_n^a R̃(u / D_n) ∣ P_rec(u)` (`dbl_root_divisibility`), Vieta complex root existence (`vieta_exists_large_root`), the master root bound (`dbl_root_master_bound`), `p`-part integrality (`dbl_root_integrality_p_power`), all three threshold bounds of Theorem 4.5(a)–(b) (`dbl_root_complete_intersection_and_b2r`), monotonicity and odd linear threshold jump (`d0Star_nStar_mono`, `odd_linear_threshold_implies_gt_nStar`), and the single-stage and multi-stage transgression-tower Carlsson rank theorems (`tower_single_stage`, `tower_multi_stage_full`).
   - Compiled witness: `remark_5_3_tower_witness` (concrete Remark 5.3 parameters `B = 3`, `h = 14`, `n_1 = 3`, `n_2 = 7 = 2 d_0^*(3) + 1`, `r_2 = 1`, `r_4 = 14`, `σ ≥ 11 = h - 3`).

## 3. Honest Scope Boundaries

This is an honest **partial formalization** (`34` mapped comparison rows + `10` unmapped rows in `CLAIM_MAP.tsv`):
- **Formalized in full**: Lemma 4.4 (`cauchy:rat`, all parts and explicit numerical values), plus every pure algebraic, commutative-algebra, linear-algebra, polynomial-root, number-theoretic, and inductive telescoping step across Sections 2–5.
- **Typed cited hypotheses**: In `nonsplit_trivial_norm_tower`, `tower_single_stage`, and `tower_multi_stage_full`, the rank lower bound `σ ≥ h - 3 → 2^h ≤ dim_k M` (Theorem 3.1 of doi:10.5281/zenodo.25821280) is passed as an explicit typed hypothesis `h_thm31`.
- **Outside scope (10 unmapped rows in `CLAIM_MAP.tsv`)**: Topological Borel spectral sequences of finite free `E`-CW complexes, Carlson's Koszul objects `K(F_1,…,F_s)`, Rickard's singularity-category equivalence, scheme-theoretic Kähler differentials and Bertini theorems, Milne's `ℓ`-adic Weak Lefschetz/Gysin/Künneth theorems, Deligne's SGA 7 II and Grothendieck's SGA 2 Lefschetz theorems, and Fulton's localized Porteous and Eagon–Northcott flat-perturbation intersection theory. None of these are declared as Lean axioms; the formalized theorems isolate and prove the exact algebraic/analytic cores that rest on them.
