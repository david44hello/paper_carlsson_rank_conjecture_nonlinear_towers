# Kernel axiom audit

Lean reported dependencies for 34 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CarlssonTowers.cauchy_rat_eval_zero` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.cauchy_rat_root_bound` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.cauchy_rat_threshold` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.ci_slice_dim_bounds` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.ci_slice_inductive_prime_avoidance` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.cramer_annihilates` | 26 | `Quot.sound`, `propext` |
| `CarlssonTowers.cramer_spans_ker` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_jac_char_p_derivation_vanishes` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_jac_codim_arithmetic` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_jac_frobenius_complement_span` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_jac_frobenius_height_bound` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_jac_tangent_iff` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_push_stratification_dim` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_root_complete_intersection_and_b2r` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_root_divisibility` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_root_integrality_p_power` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_root_master_bound` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_sign_contradiction` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_wl_dim_bounds` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.dbl_wl_kunneth_gysin_injection` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.exact_of_contracting_homotopy` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.exact_of_filtration_exact` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.filtration_regularity_step` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.flat_curved_deg_cancel` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.nStar_explicit_values` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.nonsplit_trivial_norm_tower` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.odd_linear_threshold_implies_gt_nStar` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.pow_annihilates_of_filtration` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.prime_of_truncPoly` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.rank_variety_peeling` | 7 | None |
| `CarlssonTowers.snake_regularity_ses` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.tower_multi_stage_full` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.tower_single_stage` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `CarlssonTowers.twistedChern_bounds` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
