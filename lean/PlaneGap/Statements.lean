-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.LocalTheorem
public import PlaneGap.Classification
public import PlaneGap.Constant
public import PlaneGap.Bump
public import PlaneGap.Recurrence
public import PlaneGap.Poisson
public import PlaneGap.CheckerGap
public import PlaneGap.Regular
public import PlaneGap.Shell
public import PlaneGap.Examples

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

/-- Theorem 1. For the combined statement assume the finite-alphabet support
and adapted-coordinate results and smooth Fourier analysis with the
multiplier lemma. A binary array with Fourier distribution equal to
one tenth of the point mass at zero on a neighborhood of either closed
test set has the stated congruence form. An open disk about zero of
squared radius greater than 2/25 suffices, using only its central chart.
The open endpoint disk admits a counterexample. Frequencies are in cycles.
The two closed tests are x²+y² ≤ 2/25 and the intersection of x²+y² ≤ 17/200 with 9x²+15y² ≤ 1.
The resulting class is 3k ± l = r modulo ten.
The endpoint example uses k − 4l = 0 modulo ten. -/
theorem theorem_1 (spec : ArraySpectrumInput) (coord : CoordinatesInput)
    (fourier : Bump.Input) :
    (∀ g, Binary g → NearTest g → Classified g) ∧
    (∀ g, Binary g → ∀ q : ℝ, 2/25 < q → PlaneGapOn g (Disk q) → Classified g) ∧
    Binary endpoint ∧ PlaneGapOn endpoint (Disk (2/25)) ∧ ¬ Classified endpoint := by
  have hp := rigidity spec coord (Trace.multiplier (Bump.derive fourier)) Modulation.modulation
  exact ⟨hp,fun g hg _ hq h => hp g hg (disk_suffices g hq h),sharpness Poisson.planar⟩

/-- Theorem 2. The entire statement assumes Theorem 1's background inputs,
the finite-alphabet trace rule, the large-axis classification, occupation
and slice restriction, and checkerboard Poisson summation. The proof
uses this last input only to realize the two shapes.
Every locally finite, translation-bounded counting measure with the unit
gap on a rectangular supporting grid of density five is a checkerboard.
Both and only the two displayed lists of increasing inverse squared edge
lengths occur, allowing ties. The unit gap means half the point mass at
zero on the open unit ball in cycle frequencies. -/
theorem theorem_2 (spec : ArraySpectrumInput) (coord : CoordinatesInput)
    (fourier : Bump.Input)
    (finite : AlphabetInput) (large : LargeInput) (occ : OccupationInput)
    (restriction : RestrictionInput) (checkerPoisson : CheckerGap.Input) :
    (∀ X G, UnitGap X → Rect G → G.density = 5 → Supports X G →
      IsChecker X ∧ (G.w = ![1,1,1,25] ∨ G.w = ![1,1,5,5])) ∧
    Realized ![1,1,1,25] ∧ Realized ![1,1,5,5] := by
  have h := classification (rigidity spec coord (Trace.multiplier (Bump.derive fourier)) Modulation.modulation)
    large (derive_setup occ restriction) (derive_slices coord finite occ restriction
      (Constant.origin Poisson.planar))
  exact ⟨fun X G hx hr hd hs => h X G ⟨hx,hr,hd,hs⟩,
    Occurrence.realized_11125 (CheckerGap.gap checkerPoisson),
    Occurrence.realized_1155 (CheckerGap.gap checkerPoisson)⟩

/-- Consequence following Theorem 2. Use its classification inputs, omitting
the gap of the example, and the earlier classification away from both exceptional
densities. A unit-gap measure on a rectangular grid with ordered inverse
squared edge lengths, supporting density at most 66/13 and different from
24/5, is a checkerboard with one of the eleven lists. -/
theorem density_corollary (spec : ArraySpectrumInput) (coord : CoordinatesInput)
    (fourier : Bump.Input)
    (finite : AlphabetInput) (large : LargeInput) (occ : OccupationInput)
    (restriction : RestrictionInput) (prior : DensityInput) :
    ∀ X G, UnitGap X → Rect G → Supports X G → G.density ≤ 66/13 →
      G.density ≠ 24/5 → IsChecker X ∧ G.w ∈ shapes := by
  have h := classification (rigidity spec coord (Trace.multiplier (Bump.derive fourier)) Modulation.modulation)
    large (derive_setup occ restriction) (derive_slices coord finite occ restriction
      (Constant.origin Poisson.planar))
  exact fun _ _ => through_ceiling h prior

/-- Theorem 3. Assume the inputs of the preceding corollary together with
uniform covering, compactness, one-ball rigidity, determining tests,
the interior estimate, Gaussian inversion and the weighted-test and
path estimates. For each clearance 0 < η ≤ 1/5 there are common parameters.
A unit-gap measure with a passing center is a checkerboard and no
unit-gap measure has a marked center. Locally finite counting measures
of limiting density one half on centered balls have the marked-volume
penalty for all t > 0. For these same measures at 0 < t ≤ t₀ the comparison holds under
recurrence at S = exp(κπ²/t), or for a periodic configuration with at
most S occurrences per cell and one passing center. Periodic equality
in either comparison forces a checkerboard.

A passing center admits one grid fitting all sites in its closed radius-r ball to within ε.
The grid has density d ≤ 66/13 + δ with |d − 24/5| ≥ η, ordered inverse squared lengths and pairwise absolute inner products of distinct unit directions at most δ.
A mark requires such a fit with the list at Euclidean distance at least η from all eleven shapes.
Recurrence means every closed ball of radius S = exp(κπ²/t) contains a closed radius-r ball with a passing center.

For locally finite measures of limiting density 1/2 on centered balls, E_t is the lower limit of the sum of exp(−t dist(x,y)²) over ordered distinct occurrences in the closed ball, divided by its population.
Coincident distinct occurrences count.
P is the lower limiting fraction of ball volume occupied by marked centers.
For every t > 0 the bound is 1 + E_t(X) ≥ (π/t)² (1/2 + C P exp(−βπ²/t)), with C > 0 and 0 < β < 1.
For the same measures and 0 < t ≤ t₀ the comparison under either stated condition is E_t(X) ≥ E_t(D₄).
Equality in either case requires a checkerboard when X is periodic. -/
theorem theorem_3 (spec : ArraySpectrumInput) (coord : CoordinatesInput)
    (fourier : Bump.Input)
    (finite : AlphabetInput) (large : LargeInput) (occ : OccupationInput)
    (restriction : RestrictionInput) (prior : DensityInput)
    (compact : Regular.CompactnessInput) (oneBall : Regular.OneBall)
    (tests : DeterminingInput) (interior : InteriorInput)
    (inversion : InversionInput) (recurrence : RecurrenceInput) :
    ∀ η : ℝ, 0 < η → η ≤ 1/5 → LocalConclusion η := by
  have h := classification (rigidity spec coord (Trace.multiplier (Bump.derive fourier)) Modulation.modulation)
    large (derive_setup occ restriction) (derive_slices coord finite occ restriction
      (Constant.origin Poisson.planar))
  exact local_bounds h prior (Regular.compact oneBall compact Shell.shell) (volume_transfer tests interior inversion)
    (recurrence_transfer recurrence)

end PlaneGap
