<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization:** This folder covers **Section 17** of version 1 of the paper (*A Sharp Planar Gap and Full Classification at Supporting Density Five*: Section 17 Theorems 1–3 and the density corollary after Theorem 2), proved across four conditional Lean declarations with zero custom Lean axioms. All other sections and main results of version 1 — including the full Theorem 1.1 through density 21/4 (Sections 3–16 and 18–20, notably density 24/5 and (66/13, 21/4]), Theorem 1.2 on projected Gram functionals J and Q (Sections 21–27), and Theorem 1.3 on finite-group cliques and period-cell bounds (Sections 28–29 / Appendices A–B) — are **not formalized** in this repository. In addition to cited companion papers and standard analytic facts, the four Section 17 proofs take intermediate results from **Sections 3, 9, 13, 15, and 16 of this paper** as explicit typed hypotheses (own steps of this paper assumed as hypotheses, not proved in Lean here).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the four conditional proofs for Section 17 using Lean's three standard axioms and the stated hypotheses | Passed |
| nanoda | A separate proof checker accepts the exported solution for Section 17 | Passed |
| Comparator | The four proved declarations agree with the four stated Lean targets for Section 17 | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_checkerboard_grids_projected_gram/
<!-- LIVE-LINKS-END -->

# Partial Lean Formalization (Section 17): Sharp Planar Gap and Supporting Density Five

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_d4_checkerboard_grids_projected_gram).

Theorem numbers as in version 1 of the paper.

See [version 1 of the paper](https://doi.org/10.5281/zenodo.25775952) (Section 17 local numbering).

Lean 4 source: https://github.com/david44hello/paper_d4_checkerboard_grids_projected_gram/tree/main/lean

The statements appear in [Statements.lean](PlaneGap/Statements.lean). Each conclusion is conditional on the stated inputs. The [reading guide](WHAT_TO_READ.md) identifies every source — separating cited companion papers from Sections 3, 9, 13, 15, and 16 of this paper — and explains how the Section 17 argument uses them. The [claim map](CLAIM_MAP.tsv) matches the four Section 17 results with their Lean declarations.

## Scope: what is and is not formalized

- **Formalized (Section 17 only, 4 conditional declarations):** Section 17 Theorem 1 (`PlaneGap.theorem_1`), Section 17 Theorem 2 (`PlaneGap.theorem_2`), Section 17 Corollary after Theorem 2 (`PlaneGap.density_corollary`), and Section 17 Theorem 3 (`PlaneGap.theorem_3`).
- **Not formalized in this repository:**
  - **Theorem 1.1** in full generality through density 21/4 (Sections 3–16 and 18–20, including density 24/5 and (66/13, 21/4]). In particular, results proved in **Sections 3, 9, 13, 15, and 16 of this paper** are supplied as explicit typed hypotheses to the Section 17 Lean proofs (`LargeInput`, `OccupationInput`, `RestrictionInput`, `DensityInput`, and parts of `Regular.CompactnessInput` and `RecurrenceInput`).
  - **Theorem 1.2** on arbitrary oblique supporting grids under projected Gram functionals $J$ and $Q$ (Sections 21–27).
  - **Theorem 1.3** on finite-group four-point Fourier cliques and 48/80-site period-cell bounds (Sections 28–29 / Appendices A–B).
  - Cited companion results and standard analytic inputs (listed below and in [WHAT_TO_READ.md](WHAT_TO_READ.md)), and unrestricted all-density Gaussian optimality (open).

## What the Section 17 proofs establish

Frequencies are in cycles with negative Fourier exponent −2πi. The unit gap means a locally finite counting measure with uniformly bounded counts in unit balls whose Fourier transform equals one half of the point mass at zero on the open unit ball. A checkerboard is an isometric copy of the even-sum integer lattice in four dimensions. Grid density is the reciprocal of the absolute determinant of the edge matrix. Lists are inverse squared edge lengths in nondecreasing order.

The two closed tests are x²+y² ≤ 2/25 and the intersection of x²+y² ≤ 17/200 with 9x²+15y² ≤ 1. The resulting class is 3k ± l = r modulo ten. The endpoint example uses k − 4l = 0 modulo ten.

| Section 17 Result | Lean declaration | What Lean proves | Inputs used |
| --- | --- | --- | --- |
| Theorem 1 | `PlaneGap.theorem_1` | A binary array with Fourier distribution one tenth of the point mass at zero on a neighborhood of either closed test set has one of the two congruence orientations. An open disk about zero of squared radius greater than 2/25 suffices. The open disk at equality fails. | Finite-alphabet spectra and primitive symmetry, adapted torus coordinates, smooth multipliers, periodization and Fourier decay. |
| Theorem 2 | `PlaneGap.theorem_2` | Every unit-gap measure on a rectangular supporting grid of density five is a checkerboard. Both and only the lists (1,1,1,25) and (1,1,5,5) occur. | The preceding inputs, complex finite-alphabet traces, Section 15 large-axis theorem, Section 16 occupation, cost and Fourier-restriction inputs, and checkerboard Poisson summation (used only for existence). |
| Corollary after Theorem 2 | `PlaneGap.density_corollary` | A unit-gap measure supported on a rectangular grid of density at most 66/13 and different from 24/5 is a checkerboard. Its supporting grid has one of eleven lists. | The classification inputs of Section 17 Theorem 2 and the Section 13 two-exception density bound. The example's Poisson formula is unnecessary. |
| Theorem 3 | `PlaneGap.theorem_3` | For 0 < η ≤ 1/5 one passing center forces a unit-gap measure to be a checkerboard and no unit-gap measure has a marked center. Locally finite counting measures with limiting density 1/2 on centered balls have the marked-volume penalty for every t > 0. For these same measures at 0 < t ≤ t₀ the comparison holds under recurrence or for a periodic configuration with at most S occurrences per cell and one passing center. Periodic equality forces a checkerboard. | The corollary inputs, uniform covering and compactness (Sections 9 and 15), one-ball rigidity, Section 13 determining/interior/inversion estimates, and Section 3/9 + companion path estimates including periodization. |

In Section 17 Theorem 3 the grid at each passing center may vary. The fit is in a closed ball of radius r with position error at most ε. The distinct unit directions have absolute inner products at most δ. Grid density is at most 66/13 + δ and differs from 24/5 by at least η. A mark additionally requires a fit whose list has Euclidean distance at least η from the eleven lists. Recurrence means every closed ball of radius S = exp(κπ²/t) contains a radius-r ball with a passing center.

For locally finite measures of limiting density 1/2 on centered balls, E_t is the lower limit of the sum of exp(−t dist(x,y)²) over ordered distinct occurrences in the closed ball, divided by its population. Coincident distinct occurrences count. P is the lower limiting fraction of ball volume occupied by marked centers. For every t > 0 the bound is 1 + E_t(X) ≥ (π/t)² (1/2 + C P exp(−βπ²/t)), with C > 0 and 0 < β < 1. For the same measures and 0 < t ≤ t₀ the comparison under either stated condition is E_t(X) ≥ E_t(D₄). Equality in either case requires a checkerboard when X is periodic.

The first compared statement puts the spectral and Fourier hypotheses before all its conclusions. Inside the proof, the endpoint follows independently from the proved planar Poisson formula and the arithmetic in `Quotient.lean`.

## How to verify

Install Lean via elan. From this directory run

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator
```

The first command checks the frozen statement hashes, scans the proof sources, builds the library and prints each theorem and its axiom dependencies. The last compares the four declarations with the independent [statement file](RegistryChallenge.lean) and checks the solution with the bundled nanoda. The four intentionally open goals belong only to the statement file. They are excluded from the proof library.

Lean and Mathlib are pinned to 4.37.1. The toolchain and dependency revisions are in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). See the [repository front page](../README.md) for the project.

Copyright © Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
