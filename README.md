# Nonlinear Transgression-Tower Cases of Carlsson's (1986) Rank Conjecture Hold

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/GJHZK.LNBKD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25867539  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25867538

## Abstract

Let p ≥ 3 be an odd prime, h ≥ 4, and E = (ℤ/p)^h act freely on a connected nonempty finite E-CW complex X with ordinary mod-p cohomology M = H*(X; k) over k = 𝔽_p^alg. Carlsson's (1986) rank conjecture predicts dim_k M ≥ 2^h without dimension, Poincaré duality, or trivial-action hypotheses. Across the higher-codimension Chow-obstruction program at odd transgression degrees n = 2d₀ − 1 ≥ 1 (D_n = pd₀), three structural barriers have obstructed any genuinely multi-stage nonlinear Carlsson rank theorem for nontrivial E-actions (b_max ≥ 1): (i) multi-stage derived cyclic perfection on the zero locus V(P₁, …, P_s) of lower transgressions required a global kE-equivariant splitting M = Λ_k(y₁, …, y_s) ⊗_k M_bar and a single global torsion annihilator η; (ii) eliminating components of Z_i (y ∈ U_i with H*(M, m_y) ≠ 0) over V(P₁, …, P_s) required V(P₁, …, P_s) to contain a large k-linear subspace V_iso and failed at divisible degrees p | d₀; and (iii) flat-perturbation norm-image Chern bounds 0 ≤ N_j ≤ C(t₁, j)(p − 1)^j were known only on projective spaces ℙ(V), blocking degree-independent, p-independent linear thresholds (n < 2.89 B) on curved complete intersections Q ⊆ ℙ(V(P₁, …, P_s)). We resolve all three barriers simultaneously via four self-contained mechanisms requiring no kE-splitting of M, no linear subspaces in V(P₁, …, P_s) or Z_i, no single-stage Borel vanishing, and no p ∤ d₀ hypothesis: (1) exterior-filtration Koszul descent, using the kE-equivariant m_(Λ₁)-adic filtration on H*(E; M)[η⁻¹], Carlson's Koszul complex K(F₁, …, F_s), Rickard's singularity-category equivalence, and Carlson's rank-variety tensor-product theorem to prove localized derived nilpotence and global cyclic perfection directly on the unquotiented complex D_S = (M ⊗_k S, m_z) outside the multi-stage bad locus W_bad^(s) (already yielding σ = h and dim_k M ≥ 2^h for all h ≥ 1 in the multi-stage trivial-norm case b_max = 0 without kE-splitting); (2) double-nonlinear tangent smoothing, proving codim_(Q × Y)(Sing(H_(Q,Y))) ≥ Δ_(Y,Q) = r_(L,Q) − c for every odd prime p ≥ 3 and every d₀ ≥ 1 (including all p | d₀) on products Q × Y of arbitrary-degree smooth projective varieties and yielding exact ℓ-adic Weak Lefschetz/Künneth injections on 2q-th étale cohomology (H₁ = -H₂/D_n); (3) a curved flat-perturbation bound, using an Eagon–Northcott flat determinantal perturbation on general hyperplane cuts of Q to prove cl_Q(f_*(c_j(E_tilde_1^∨) ∩ [Q_tilde])) = N_j H₁^j with N₀ = 1 and 0 ≤ N_j ≤ C(t₁, j)(p − 1)^j completely independent of deg(Q) without assuming CH^j(Q) = ℤ H₁^j; and (4) sign-reinforcement elimination at all odd n ≥ 1 (when D'^(d-n) = 0 or k) together with a rational reciprocal root sieve, collapsing the exponential elimination threshold n > 2p^(B-1) to the prime-independent linear threshold n > n*(t₁) (automatic whenever n ≥ 2.89 B, where b_j ≤ B) for smooth-in-codimension arbitrary-degree nonlinear complete intersections Z = V(G₁, …, G_c) over arbitrary-degree nonlinear lower transgressions across all d₀ ≥ 1 (with exact δ_p^(1/a) and δ^(1/a) bounds for a ≥ 2, p | δ and smooth b_(2r) = 1 varieties). Inducting across a nonlinear transgression tower n₁ < ⋯ < n_m with r_(i_m) ≥ h − 3 gives c_(i_q) ≥ r_(i_q) − r_(i_(q-1)) at every stage, σ ≥ h − 3, and dim_k M ≥ 2^h. The unrestricted odd-prime topological Carlsson conjecture remains open.

## Contents

- `paper/carlsson_nonlinear_towers_v1.pdf`: the paper (v1, 19 pages).
- `paper/carlsson_nonlinear_towers_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 13:45:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982624** (`2027-01-01 14:16:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
