# High-Density Torquato–Stillinger (2008) 4D Gaussian Crystallization Holds on Rectangular Supporting Grids Through Density 21/4 and Under Sharp Projected Gram Bounds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/KWQSF.XMTHP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25775952  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25775951

## Abstract

Torquato and Stillinger (2008) conjectured that the four-dimensional checkerboard root lattice D4 minimizes the Gaussian core energy at every density, a prediction recently settled among full-rank lattices at all densities by Luo and Wei (2026) and among unrestricted locally finite configurations at low density in our prior work (2026). Building on our companion Fourier-gap reductions for high density (2026), we establish exact-gap checkerboard rigidity and high-density Gaussian crystallization for two broad families of supporting grids in R^4, together with explicit period-cell lower bounds for hypothetical noncheckerboards. First, using no new computer search beyond the cited inputs, every translation-bounded counting measure with the unit Fourier gap on the open unit ball supported on a rectangular grid of density at most 21/4 (or on a perturbed grid of density at most 21/4 + delta_* whose distinct unit basis directions have absolute inner products at most delta_*) is an isometric copy of D4, the supporting basis is forced to be orthogonal, and its increasing squared reciprocal basis lengths must be one of exactly eleven realized lists; along the way we establish the sharp planar threshold r^2 above 2/25 for mean-1/10 binary arrays on Z^2. Second, again using no new computer search and with no grid-density or periodicity assumption, for an arbitrary ordered supporting grid with reciprocal basis v_1, ..., v_4, a = |v_1|^2, and lambda the largest eigenvalue of the Gram matrix of v_2, v_3, v_4 projected orthogonal to v_1, we prove rigidity across both projected Gram functionals J = a/4 + 2*lambda/7 at most 201/200 and Q = a/4 + 7*lambda/24 at most 1/4 + (7/24)(2.6181), classify the exactly five supporting grid isometry types attainable in this region, and determine the exact closest attainable values on either side of 1 for both J and Q across all ordered grids supporting a unit-gap measure. Both families yield one-ball local rigidity, an all-rate Gaussian energy volume penalty against the uniform background for excluded local grid fits, and high-density Gaussian optimality E_t(X) at least E_t(D4) whenever passing balls recur at exponential scale or X is periodic with bounded cell complexity, with periodic equality forcing D4. Third, via four-point Fourier-support cliques in finite abelian groups, we prove that any hypothetical periodic noncheckerboard unit-gap configuration requires at least 80 occurrences per period cell strictly below grid density 2 (using no new computer search) and at least 48 occurrences per period cell at grid density 2 (relying in the 32-point order-128 case on a computer-assisted finite enumeration specified in full by pseudocode and intermediate counts in Appendix B). The unrestricted all-density Gaussian conjecture remains open.

## Contents

- `paper/d4_checkerboard_grids_projected_gram_v1.pdf`: the paper (v1, 240 pages).
- `paper/d4_checkerboard_grids_projected_gram_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 04:35:07 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
