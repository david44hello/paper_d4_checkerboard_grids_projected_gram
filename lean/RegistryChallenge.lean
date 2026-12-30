-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

/- The four target statements at the end identify the actual hypotheses.
This shared glossary also names intermediate propositions proved in the library.
Among these are MultiplierInput, ModulationInput, PlanarPoissonInput,
GridSetupInput, LiftInput, SliceInput, GapCompactInput, VolumeInput,
BroadInput and Trace.SmoothInput. They are not extra assumptions. -/
abbrev Plane := ℤ → ℤ → ℂ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev E := Space 4
abbrev Counts := E → ℕ
abbrev Weight := Fin 4 → ℝ
abbrev Index := Fin 4 → ℤ

def Test {d : ℕ} (U : Set (Space d)) (φ : Space d → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

def Binary (g : Plane) : Prop := ∀ i j, g i j = 0 ∨ g i j = 1

/-- Compactly supported tests on the universal cover, with cycle frequencies. -/
def PlaneGapOn (g : Plane) (U : Set (Space 2)) : Prop :=
  ∀ φ, Test U φ →
    (∑' n : ℤ × ℤ, g n.1 n.2 * (𝓕 φ) !₂[(n.1 : ℝ), (n.2 : ℝ)]) = φ 0 / 10

def W (weighted : Bool) : Set (Space 2) :=
  {p | if weighted then p 0 ^ 2 + p 1 ^ 2 ≤ 17/200 ∧ 9*p 0 ^ 2 + 15*p 1 ^ 2 ≤ 1
       else p 0 ^ 2 + p 1 ^ 2 ≤ 2/25}

def Disk (q : ℝ) : Set (Space 2) := {p | p 0 ^ 2 + p 1 ^ 2 < q ∧ |p 0| ≤ 1/2 ∧ |p 1| ≤ 1/2}

def NearTest (g : Plane) : Prop :=
  ∃ b U, IsOpen U ∧ W b ⊆ U ∧ PlaneGapOn g U

def Classified (g : Plane) : Prop :=
  ∃ ε r : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ k l : ℤ, g k l = if (3*k+ε*l-r)%10 = 0 then 1 else 0

def endpoint : Plane := fun k l => if (k - 4*l)%10 = 0 then 1 else 0

def LocallyFiniteCounts (X : Counts) : Prop :=
  ∀ R : ℝ, {x | X x ≠ 0 ∧ ‖x‖ ≤ R}.Finite

def count (X : Counts) (x : E) (r : ℝ) : ℕ :=
  ∑' y : E, if dist y x ≤ r then X y else 0

def UnitGap (X : Counts) : Prop :=
  LocallyFiniteCounts X ∧ (∃ N, ∀ x, count X x 1 ≤ N) ∧
  ∀ φ, Test (Metric.ball (0 : E) 1) φ →
    (∑' x : E, (X x : ℂ) * (𝓕 φ) x) = φ 0 / 2

def integralPoint (n : Index) : E := WithLp.toLp 2 (fun i => (n i : ℝ))

open scoped Classical in
def checker : Counts := fun x =>
  if ∃ n : Index, integralPoint n = x ∧ Even (∑ i, n i) then 1 else 0

def IsChecker (X : Counts) : Prop :=
  ∃ f : E ≃ᵢ E, ∀ x, X (f x) = checker x

structure Grid where
  base : E
  edge : Fin 4 → E
  independent : LinearIndependent ℝ edge

def Grid.node (G : Grid) (n : Index) : E := G.base + ∑ i, (n i : ℝ) • G.edge i
def Grid.density (G : Grid) : ℝ := |(Matrix.of (fun i j => G.edge i j)).det|⁻¹
def Grid.w (G : Grid) : Weight := fun i => (‖G.edge i‖ ^ 2)⁻¹

def Rect (G : Grid) : Prop :=
  Monotone G.w ∧ ∀ i j, i ≠ j → inner ℝ (G.edge i) (G.edge j) = 0

def Supports (X : Counts) (G : Grid) : Prop :=
  ∀ x, X x ≠ 0 → ∃ n, G.node n = x

def oldShapes : Set Weight :=
  {![1,1,1,1], ![1,1,1,4], ![1,1,2,2], ![1,1,1,9], ![1,1,1,16],
    ![1,1,2,8], ![1,1,4,4], ![1,2,2,4], ![2,2,2,2]}

def shapes : Set Weight := insert ![1,1,1,25] (insert ![1,1,5,5] oldShapes)

def Realized (w : Weight) : Prop :=
  ∃ X G, UnitGap X ∧ Rect G ∧ G.density = 5 ∧ Supports X G ∧ G.w = w

def Fits (X : Counts) (p : E) (r ε : ℝ) (G : Grid) : Prop :=
  ∀ x, X x ≠ 0 → dist x p ≤ r → ∃ n, dist x (G.node n) ≤ ε

def Admissible (η δ : ℝ) (G : Grid) : Prop :=
  Monotone G.w ∧ G.density ≤ 66/13 + δ ∧ η ≤ |G.density - 24/5| ∧
  ∀ i j, i ≠ j → |inner ℝ (G.edge i) (G.edge j)| ≤ δ * ‖G.edge i‖ * ‖G.edge j‖

def Clear (η : ℝ) (w : Weight) : Prop :=
  ∀ v ∈ shapes, η ^ 2 ≤ ∑ i, (w i - v i) ^ 2

def Passing (η r ε δ : ℝ) (X : Counts) : Set E :=
  {p | ∃ G, Admissible η δ G ∧ Fits X p r ε G}

def Marked (η r ε δ : ℝ) (X : Counts) : Set E :=
  {p | ∃ G, Admissible η δ G ∧ Fits X p r ε G ∧ Clear η G.w}

def window (R : ℝ) := Metric.closedBall (0 : E) R

def HalfDensity (X : Counts) : Prop :=
  LocallyFiniteCounts X ∧
  Tendsto (fun R => (count X 0 R : ℝ) / (volume (window R)).toReal) atTop (nhds (1/2))

def fraction (A : Set E) : ℝ :=
  liminf (fun R => (volume (window R ∩ A)).toReal / (volume (window R)).toReal) atTop

/-- Ordered distinct occurrences. The diagonal multiplicity is m(m-1). -/
def pairs (X : Counts) (x y : E) : ℕ :=
  if x = y then X x * (X x - 1) else X x * X y

def energy (X : Counts) (t : ℝ) : ℝ≥0∞ :=
  liminf (fun R : ℝ =>
    (∑' z : E × E, if ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R then
      (pairs X z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t * dist z.1 z.2 ^ 2)) else 0)
      / (count X 0 R : ℝ≥0∞)) atTop

open scoped Classical in
def PeriodCell (X : Counts) (n : ℕ) : Prop :=
  ∃ (G : Grid) (v : Fin n → E), ∀ x,
    X x = ∑ i, if ∃ a, G.node a + v i = x then 1 else 0

def Recurrent (A : Set E) (r S : ℝ) : Prop :=
  ∀ x, ∃ p ∈ A, Metric.closedBall p r ⊆ Metric.closedBall x S

def Exact (η r ε δ : ℝ) : Prop :=
  ∀ X, UnitGap X → ((Passing η r ε δ X).Nonempty → IsChecker X) ∧ Marked η r ε δ X = ∅

def Penalty (η r ε δ C β : ℝ) : Prop :=
  ∀ X, HalfDensity X → ∀ t : ℝ, 0 < t →
    ENNReal.ofReal ((Real.pi / t)^2 *
      (1/2 + C * fraction (Marked η r ε δ X) * Real.exp (-β * Real.pi^2 / t))) ≤ 1 + energy X t

def Comparison (η r ε δ κ t₀ : ℝ) : Prop :=
  ∀ X, HalfDensity X → ∀ t : ℝ, 0 < t → t ≤ t₀ →
    let S := Real.exp (κ * Real.pi^2 / t)
    let A := Passing η r ε δ X
    Recurrent A r S ∨ (A.Nonempty ∧ ∃ n, PeriodCell X n ∧ (n : ℝ) ≤ S) →
      energy checker t ≤ energy X t ∧
      ((∃ n, PeriodCell X n) → energy X t = energy checker t → IsChecker X)

open scoped Topology

abbrev Torus := UnitAddCircle × UnitAddCircle

def PrimaryAt (p : ℕ) (t : Torus) : Prop := ∃ k : ℕ, p ^ k • t = 0
def Fifth (t : Torus) : Prop := (5 : ℕ) • t = 0
def Line (ε : ℤ) (t : Torus) : Prop :=
  (5 : ℕ) • t.1 = 0 ∧ t.2 = (2 * ε) • t.1

def Lines (t : Torus) : Prop := Line 1 t ∨ Line (-1) t
def star : Torus := (↑(1/2 : ℝ), ↑(1/2 : ℝ))

def Orbit (S : Set Torus) : Prop :=
  ∀ t ∈ S, ∀ n : ℕ, 0 < n → n • t = 0 → ∀ a : ℕ, a.Coprime n → a • t ∈ S

def Hole (b : Bool) (S : Set Torus) : Prop :=
  ∀ x y : ℝ, ((x : UnitAddCircle), (y : UnitAddCircle)) ∈ S →
    !₂[x, y] ∈ W b → x = 0 ∧ y = 0

def phase (z : UnitAddCircle) : ℂ := (AddCircle.toCircle z : ℂ)
def χ (k l : ℤ) (t : Torus) : ℂ := phase (k • t.1 + l • t.2)
def proj (s : Finset Torus) (c : Torus → ℂ) (k l : ℤ) : ℂ :=
  ∑ t ∈ s, c t * χ k l t

def OnClass (ε r k l : ℤ) : Prop := (k + 2 * ε * l - r) % 5 = 0

def Torsion (t : Torus) : Prop := ∃ n : ℕ, 0 < n ∧ n • t = 0

/-- The spectral support, tested on lifts to the universal cover. -/
def spectrum (g : Plane) : Set Torus :=
  {t | ∀ U : Set (Space 2), IsOpen U → (∃ x ∈ U,
    ((x 0 : UnitAddCircle), (x 1 : UnitAddCircle)) = t) →
    ∃ φ, Test U φ ∧ (∑' n : ℤ × ℤ,
      g n.1 n.2 * (𝓕 φ) !₂[(n.1 : ℝ), (n.2 : ℝ)]) ≠ 0}

def TorsionCoset (A : Set Torus) : Prop :=
  ∃ (H : AddSubgroup Torus) (t : Torus), IsClosed (H : Set Torus) ∧
    IsConnected (H : Set Torus) ∧ Torsion t ∧ A = {x | x - t ∈ H}

def Cover (S : Set Torus) (I : Finset (Set Torus)) : Prop :=
  (∀ A ∈ I, TorsionCoset A) ∧ ∀ t, t ∈ S ↔ ∃ A ∈ I, t ∈ A

/-- Fourier spectra of finite-valued arrays, Theorem 1, integer case. -/
def ArraySpectrumInput : Prop := ∀ g, Binary g →
  Orbit (spectrum g) ∧ ∃ I, Cover (spectrum g) I

/-- Adapted coordinates for a torsion coset. Relative to a torsion origin t,
the order d in the quotient is detected by a character. If d is a power of
p the coset is a singleton of that primary type or contains infinitely many
such points. This includes d = 1. -/
def CoordinatesInput : Prop :=
  ∀ A, TorsionCoset A → IsClosed A ∧
    A ⊆ closure {x | x ∈ A ∧ Torsion x} ∧
    ∀ t, Torsion t → ∃ (k l : ℤ) (d : ℕ), 0 < d ∧
      (∀ x ∈ A, orderOf (χ k l (x - t)) = d) ∧
      ∀ p : ℕ, p.Prime → (∃ b : ℕ, d = p ^ b) →
        (∀ x ∈ A, PrimaryAt p (x - t)) ∨ {x | x ∈ A ∧ PrimaryAt p (x - t)}.Infinite

/-- The linear functional is an algebraic extension of pairing with smooth
symbols on the spectrum. Its values off that subspace are immaterial.
Restriction to the spectrum uses the smooth multiplier lemma. -/
structure Pairing (g : Plane) where
  L : (Torus → ℂ) →ₗ[ℂ] ℂ
  restrict : ∀ f f', EqOn f f' (spectrum g) → L f = L f'
  mode : ∀ k l, L (χ k l) = g k l

open scoped Classical in
def atom (t : Torus) : Torus → ℂ := fun x => if t = x then 1 else 0

def Pairing.mass {g : Plane} (P : Pairing g) (t : Torus) : ℂ := P.L (atom t)

/-- Localized smooth autocorrelation of a bump, with its nonnegative
Fourier coefficients. We use only its action on a character times the
pullback of the bump under multiplication by an integer. -/
def BumpFormula {g : Plane} (P : Pairing g) : Prop :=
  ∀ (U : Set Torus), IsOpen U → 0 ∈ U → ∃ (f : Torus → ℂ) (J : ℤ × ℤ → ℝ),
    f 0 = 1 ∧ (∀ x, x ∉ U → f x = 0) ∧ 0 < J (0, 0) ∧ (∀ n, 0 ≤ J n) ∧
    ∀ (m : ℕ) (k l : ℤ), HasSum (fun n : ℤ × ℤ =>
      (J n : ℂ) * g (k + m * n.1) (l + m * n.2))
      (P.L (fun x => χ k l x * f (m • x)))

/-- Bounded Fourier coefficients on a finite union of torsion cosets.
Only distributions with an isolated mass at the origin are needed. -/
def MultiplierInput : Prop :=
  ∀ g, Binary g → (∃ I, Cover (spectrum g) I) →
    ∀ U : Set (Space 2), IsOpen U → 0 ∈ U → PlaneGapOn g U →
      ∃ P : Pairing g, P.mass 0 = 1/10 ∧ BumpFormula P

/-- Translation of spectral support under modulation. -/
def ModulationInput : Prop :=
  ∀ g, Binary g → ∀ (u : Torus) (z : ℂ), z ≠ 0 →
    (∀ k l, χ k l u * g k l = z * g k l) → ∀ t ∈ spectrum g, t + u ∈ spectrum g

/-- Poisson summation on a planar sublattice with triangular basis,
tested where no nonzero dual point occurs. -/
def PlanarPoissonInput : Prop :=
  ∀ (m : ℤ) (n : ℕ), 0 < n → ∀ U : Set (Space 2),
    (∀ (j a b : ℤ), !₂[(j : ℝ)/n + a, -(m : ℝ)*j/n + b] ∈ U →
      (j : ℝ)/n + a = 0 ∧ -(m : ℝ)*j/n + b = 0) →
    ∀ φ, Test U φ →
      (∑' z : ℤ × ℤ, (if (z.1 - m*z.2) % (n : ℤ) = 0 then (1 : ℂ) else 0)
        * (𝓕 φ) !₂[(z.1 : ℝ), (z.2 : ℝ)]) = φ 0 / (n : ℂ)

def SupportedFive (X : Counts) (G : Grid) : Prop :=
  UnitGap X ∧ Rect G ∧ G.density = 5 ∧ Supports X G

def tile (X : Counts) (G : Grid) (i j : ℤ) : Plane :=
  fun k l => (X (G.node ![i,j,k,l]) : ℂ)

def gapEllipse (w : Weight) : Set (Space 2) :=
  {x | w 2 * x 0 ^ 2 + w 3 * x 1 ^ 2 < 1 - (w 0 + w 1) / 4}

/-- The large-axis classification at the inclusive cutoff. -/
def LargeInput : Prop :=
  ∀ X G, SupportedFive X G → 6 ≤ G.w 3 → IsChecker X ∧ G.w = ![1,1,1,25]

/-- Earlier rectangular-grid bounds and the plane restriction, valid
before the split at product 23. The bounds come from the independent
second assertion of the earlier classification. -/
def GridSetupInput : Prop :=
  ∀ X G, SupportedFive X G → G.w 3 ≤ 6 →
    1 ≤ G.w 0 ∧ G.w 0 * G.w 1 * G.w 2 * G.w 3 = 25 ∧
    3 < G.w 2 ∧ 163/10 < G.w 2 * G.w 3 ∧
    ∀ i j, Binary (tile X G i j) ∧ PlaneGapOn (tile X G i j) (gapEllipse G.w)

def PeriodTen (g : Plane) : Prop :=
  ∀ k l, g (k+10) l = g k l ∧ g k (l+10) = g k l

def FirstCost (w : Weight) (x y : ℝ) : ℝ :=
  w 0 * x ^ 2 + w 1 * y ^ 2 + w 2 * (3/10) ^ 2 + w 3 * (1/10) ^ 2

def LiftInput : Prop := ∀ (z : UnitAddCircle) (n : ℕ), 0 < n → 10 ∣ n →
  n • z = 0 → z ≠ ↑(1/2 : ℝ) → ∃ a : ℕ, a.Coprime n ∧ a % 10 = 1 ∧ ‖a • z‖ ≤ 2/5

/-- Primitive multiples of a torsion point on the first slice, for
multipliers fixing the large frequencies modulo one. -/
def SliceCost (w : Weight) (t : Torus) : Prop :=
  ∀ n : ℕ, 0 < n → 10 ∣ n → n • t = 0 →
    ∀ a : ℕ, a.Coprime n → a % 10 = 1 →
      1 ≤ FirstCost w ‖a • t.1‖ ‖a • t.2‖

namespace HighMode
/-- Ten times the Fourier coefficient at the mode m(3, ε) on the ten by ten cell. -/
def coeff (ζ : ℂ) (ε m : ℤ) (g : Plane) : ℂ :=
  (∑ k ∈ Finset.range 10, ∑ l ∈ Finset.range 10,
    g k l * ζ ^ (m * (3 * (k : ℤ) + ε * (l : ℤ)))) / 10
end HighMode

def rootTen := Complex.exp (-(2 * Real.pi * Complex.I) / 10)

def mode (X : Counts) (G : Grid) (ε m : ℤ) : Plane :=
  fun i j => HighMode.coeff rootTen ε m (tile X G i j)

/-- Fourier restriction on a grid with the two indicated periods.
The three clauses use the cost and primitive-multiple rules on a fixed
slice, density of torsion there with the isolated-mass rule, and the cost
at the origin of the doubled slice. No upper or lower bound on the
product of the two large weights is assumed here. -/
def SliceInput : Prop :=
  ∀ X G, SupportedFive X G → G.w 3 ≤ 6 → (∀ i j, PeriodTen (tile X G i j)) →
    ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    (∀ t ∈ spectrum (mode X G ε 1), Torsion t → SliceCost G.w t) ∧
    ((∀ t ∈ spectrum (mode X G ε 1), Torsion t → t = star) →
      ∀ i j, mode X G ε 1 i j = mode X G ε 1 0 0 * (-1 : ℂ) ^ (i + j)) ∧
    ((∃ z : ℂ, z ≠ 0 ∧ ∀ i j, mode X G ε 2 i j = z) →
      1 ≤ G.w 2 * (2/5) ^ 2 + G.w 3 * (1/5) ^ 2)

def DensityInput : Prop :=
  ∀ X G, UnitGap X → Rect G → Supports X G → G.density ≤ 66/13 →
    G.density = 24/5 ∨ G.density = 5 ∨ (IsChecker X ∧ G.w ∈ oldShapes)

def FiveConclusion : Prop :=
  ∀ X G, SupportedFive X G → IsChecker X ∧ (G.w = ![1,1,1,25] ∨ G.w = ![1,1,5,5])

namespace Uniform
/-- Each support point of `X` is approached by eventual support points of `Y`. -/
def Approaches (Y : ℕ → Counts) (X : Counts) : Prop :=
  ∀ x, X x ≠ 0 → ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ n in atTop, Y n (y n) ≠ 0
end Uniform

open _root_.PlaneGap.Uniform
abbrev Event := Counts → Set E

/-- A translation-covariant, measurable test on a bounded window. -/
def LocalEvent (A : Event) : Prop :=
  (∀ X, LocallyFiniteCounts X → MeasurableSet (A X)) ∧
  (∀ X p v, p ∈ A X ↔ p + v ∈ A (fun x => X (x-v))) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ X Y p, (∀ x, dist x p ≤ r → X x = Y x) → p ∈ A X → p ∈ A Y

def VolumeBound (A : Event) : Prop :=
  ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β < 1 ∧ ∀ X, HalfDensity X → ∀ t : ℝ, 0 < t →
    ENNReal.ofReal ((Real.pi / t)^2 *
      (1/2 + C * fraction (A X) * Real.exp (-β * Real.pi^2 / t))) ≤ 1 + energy X t

def BroadBound (A : Event) (r : ℝ) : Prop :=
  ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧
    ∀ X, HalfDensity X → ∀ t : ℝ, 0 < t → t ≤ t₀ →
    let S := Real.exp (κ * Real.pi^2 / t)
    Recurrent (A X) r S ∨ ((A X).Nonempty ∧ ∃ n, PeriodCell X n ∧ (n : ℝ) ≤ S) →
      energy checker t ≤ energy X t ∧
      ((∃ n, PeriodCell X n) → energy X t = energy checker t → IsChecker X)

/-- No extra sites on bounded windows in the limit. -/
def UpperSupport (Y : ℕ → Counts) (X : Counts) : Prop :=
  ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ y, Y n y ≠ 0 → ‖y‖ ≤ L → ∃ x, X x ≠ 0 ∧ dist y x ≤ ε

def Covers (R : ℝ) (X : Counts) : Prop :=
  ∀ y : E, ∃ x, X x ≠ 0 ∧ dist x y ≤ R

/-- Uniform covering, subsequential compactness after translation, and
the regular-ball theorem applied at a checkerboard limit. -/
def GapCompactInput : Prop :=
  ∃ R : ℝ, 0 < R ∧ (∀ X, UnitGap X → Covers R X) ∧
    ∀ (Y : ℕ → Counts) (p : ℕ → E), (∀ n, UnitGap (Y n)) →
    ∃ (σ : ℕ → ℕ) (X : Counts), StrictMono σ ∧ UnitGap X ∧
      Approaches (fun n x => Y (σ n) (x + p (σ n))) X ∧
      (IsChecker X → ∀ᶠ n in atTop, IsChecker (Y (σ n)))

/-- Finite discrepancy detection and Gaussian inversion. In contrapositive
form, failure at every scale provides an approaching marked sequence. -/
def VolumeInput : Prop :=
  ∀ A : ℕ → Event, (∀ n, LocalEvent (A n)) → (∀ n, ¬ VolumeBound (A n)) →
    ∃ (σ : ℕ → ℕ) (Y : ℕ → Counts) (X : Counts), StrictMono σ ∧ UnitGap X ∧
      Approaches Y X ∧ ∀ n, 0 ∈ A (σ n) (Y n)

/-- A fit survives restriction and small positional changes in the
periodization argument. -/
def Margin (A B : Event) (r : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ X Y p, p ∈ A X →
    (∀ y, Y y ≠ 0 → dist y p ≤ r - 1 → ∃ x, X x ≠ 0 ∧ dist x p ≤ r ∧ dist y x ≤ η) →
    p ∈ B Y

/-- The two detections for the internal test in the broad Gaussian
comparison. They concern limits at the origin, after translation. -/
def Detects (B : Event) : Prop :=
  (∀ Y X, UnitGap X → Approaches Y X → (∀ n, (0 : E) ∈ B (Y n)) → IsChecker X) ∧
  (∀ Y X, IsChecker X → UpperSupport Y X →
    ∀ᶠ n in atTop, ∀ p, ‖p‖ ≤ 2 → p ∈ B (Y n))

/-- General form of the recurrence and bounded-cell comparison with
the internal test, its stability margin, and its two detections explicit. -/
def BroadInput : Prop :=
  ∀ A B r, 3 < r → LocalEvent A → LocalEvent B → Margin A B r → Detects B →
    BroadBound A r

def LocalConclusion (η : ℝ) : Prop :=
  ∃ r ε δ κ t₀ C β : ℝ, 0 < r ∧ 0 < ε ∧ 0 < δ ∧ 0 < κ ∧ 0 < t₀ ∧ 0 < C ∧
    0 < β ∧ β < 1 ∧ Exact η r ε δ ∧ Penalty η r ε δ C β ∧ Comparison η r ε δ κ t₀

namespace Trace
/-- Smoothness of a symbol on the torus, tested on its periodic lift. -/
def Smooth (f : Torus → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun x : Space 2 => f ((x 0 : UnitAddCircle), (x 1 : UnitAddCircle)))

/-- The complex vector space of smooth symbols. -/
def smooth : Submodule ℂ (Torus → ℂ) where
  carrier := {f | Smooth f}
  zero_mem' := contDiff_const (𝕜 := ℝ) (n := ∞) (E := Space 2) (c := (0 : ℂ))
  add_mem' := fun hf hg => ContDiff.add (𝕜 := ℝ) (n := ∞) (E := Space 2) (F := ℂ) hf hg
  smul_mem' := fun c _ hf => ContDiff.const_smul (𝕜 := ℝ) (n := ∞) (E := Space 2) (F := ℂ) c hf

/-- The smooth pairing, with vanishing on symbols zero on the spectrum,
its character values, a cutoff isolating the origin and the bump formula. -/
def SmoothInput : Prop :=
  ∀ g, Binary g → (∃ I, Cover (spectrum g) I) →
    ∀ U : Set (Space 2), IsOpen U → 0 ∈ U → PlaneGapOn g U →
      ∃ D : smooth →ₗ[ℂ] ℂ,
        (∀ f : smooth, EqOn f.val 0 (spectrum g) → D f = 0) ∧
        (∀ k l : ℤ, ∃ h : Smooth (χ k l), D ⟨χ k l, h⟩ = g k l) ∧
        (∃ c : smooth, EqOn c.val (atom 0) (spectrum g) ∧ D c = 1/10) ∧
        ∀ V : Set Torus, IsOpen V → 0 ∈ V → ∃ (f : smooth) (J : ℤ × ℤ → ℝ),
          f.val 0 = 1 ∧ (∀ x, x ∉ V → f.val x = 0) ∧
          0 < J (0, 0) ∧ (∀ n, 0 ≤ J n) ∧ Summable J ∧
          ∀ (m : ℕ) (k l : ℤ), ∃ h : Smooth (fun x => χ k l x * f.val (m • x)),
            HasSum (fun n : ℤ × ℤ => (J n : ℂ) * g (k + m * n.1) (l + m * n.2))
              (D ⟨fun x => χ k l x * f.val (m • x), h⟩)
end Trace

namespace SliceGeometry
def high (ε m : ℤ) : Torus :=
  (↑((3 : ℝ) * m / 10), ↑((ε : ℝ) * m / 10))
def Cost (w : Weight) (p : Torus × Torus) : ℝ :=
  w 0 * ‖p.1.1‖ ^ 2 + w 1 * ‖p.1.2‖ ^ 2 + w 2 * ‖p.2.1‖ ^ 2 + w 3 * ‖p.2.2‖ ^ 2
def Conditions (w : Weight) (S : Set (Torus × Torus)) : Prop :=
  (∀ p ∈ S, p ≠ 0 → 1 ≤ Cost w p) ∧
  (∀ p ∈ S, ∀ n : ℕ, 0 < n → n • p = 0 → ∀ a : ℕ, a.Coprime n → a • p ∈ S)
end SliceGeometry

open SliceGeometry

def gridSpectrum (X : Counts) (G : Grid) : Set (Torus × Torus) :=
  {t | ∀ U : Set E, IsOpen U → (∃ x ∈ U,
      (((x 0 : UnitAddCircle), (x 1 : UnitAddCircle)),
        ((x 2 : UnitAddCircle), (x 3 : UnitAddCircle))) = t) →
    ∃ φ, Test U φ ∧ (∑' n : Index, (X (G.node n) : ℂ) * (𝓕 φ) (integralPoint n)) ≠ 0}

/-- Occupation and cost bounds, including primitive conjugacy on the full
integer spectrum. The strict shape estimates use the independent part of
the earlier small-axis theorem. -/
def OccupationInput : Prop :=
  ∀ X G, SupportedFive X G → G.w 3 ≤ 6 →
    1 ≤ G.w 0 ∧ G.w 0 * G.w 1 * G.w 2 * G.w 3 = 25 ∧
    3 < G.w 2 ∧ 163/10 < G.w 2 * G.w 3 ∧
    (∀ i j, Binary (tile X G i j)) ∧ Conditions G.w (gridSpectrum X G)

/-- Fourier restriction in the two suppressed variables. The first
clause takes a coefficient of a region of cost below one. The second
uses finite Fourier inversion when both periods are present. -/
def RestrictionInput : Prop :=
  ∀ X G, SupportedFive X G → G.w 3 ≤ 6 →
    (∀ U : Set (Space 2), IsOpen U →
      (∀ p ∈ U, ∀ x y : ℝ, |x| ≤ 1/2 → |y| ≤ 1/2 →
        G.w 0 * x^2 + G.w 1 * y^2 + G.w 2 * p 0 ^ 2 + G.w 3 * p 1 ^ 2 < 1) →
      ∀ i j, PlaneGapOn (tile X G i j) U) ∧
    ((∀ i j, PeriodTen (tile X G i j)) → ∀ (ε m : ℤ) (t : Torus),
      t ∈ spectrum (mode X G ε m) ↔ (t, high ε m) ∈ gridSpectrum X G)

/-- The finite-alphabet spectrum theorem and the smooth trace rule,
without the integer conjugacy clause for complex arrays. -/
def AlphabetInput : Prop :=
  ∀ g : Plane, (Set.range (fun n : ℤ × ℤ => g n.1 n.2)).Finite →
    (∃ I, Cover (spectrum g) I) ∧ Nonempty (Pairing g)

/-- Squared test discrepancy. The finite-window estimate uses finite counts. The weighted tests below use periodic configurations. -/
def discrepancy (f : E → ℝ) (Y : Counts) : ℝ :=
  ((∑' x, (Y x : ℝ) * f (-x)) - (∫ x, f x) / 2) ^ 2

def TestSum (φ : ℕ → E → ℝ) (n : ℕ) (Y : Counts) : ℝ :=
  ∑ i ∈ Finset.range (n+1), discrepancy (φ i) Y

def LowFrequency (f : E → ℝ) : Prop :=
  Continuous f ∧ Integrable f ∧ MemLp f 2 volume ∧
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      tsupport (𝓕 (fun x => (f x : ℂ))) ⊆ Metric.closedBall 0 (Real.sqrt β)

def FiniteCounts (Y : Counts) : Prop := {x | Y x ≠ 0}.Finite

/-- The compactness statement for a determining family including the
positive test. There is no condition on supporting grids. -/
def DeterminingInput : Prop :=
  ∃ φ : ℕ → E → ℝ, (∀ i, LowFrequency (φ i)) ∧
    ∀ Y : ℕ → Counts, (∀ n, FiniteCounts (Y n)) →
      Tendsto (fun n => TestSum φ n (Y n)) atTop (nhds 0) →
      ∃ (σ : ℕ → ℕ) (X : Counts), StrictMono σ ∧ UnitGap X ∧ Uniform.Approaches (Y ∘ σ) X

/-- Fourier transform of the counts minus the uniform background,
both restricted to the same closed ball. -/
def centeredTransform (X : Counts) (R : ℝ) (ξ : E) : ℂ :=
  (∑' x, if ‖x‖ ≤ R then (X x : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ)) else 0) -
  (𝓕 ((window R).indicator (fun _ => (1 : ℂ)))) ξ / 2

def BandMass (X : Counts) (β : ℝ) : ℝ≥0∞ :=
  liminf (fun R : ℝ =>
    (∫⁻ ξ in Metric.closedBall (0 : E) (Real.sqrt β),
       ENNReal.ofReal (‖centeredTransform X R ξ‖ ^ 2)) / volume (window R)) atTop

/-- The integrated interior-window estimate for a fixed finite test family. -/
def InteriorInput : Prop :=
  ∀ (A : Event), LocalEvent A → ∀ (φ : ℕ → E → ℝ), (∀ i, LowFrequency (φ i)) →
    ∀ (n : ℕ) (α : ℝ), 0 < α →
    (∀ Y, FiniteCounts Y → (0 : E) ∈ A Y → α ≤ TestSum φ n Y) →
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β < 1 ∧ ∀ X, HalfDensity X →
      ENNReal.ofReal (c * fraction (A X)) ≤ BandMass X β

/-- Gaussian inversion, retaining just the indicated low-frequency band.
The factor two is the reciprocal of the limiting point density. -/
def InversionInput : Prop :=
  ∀ X, HalfDensity X → ∀ β : ℝ, 0 < β → β < 1 → ∀ t : ℝ, 0 < t →
    ENNReal.ofReal ((Real.pi / t)^2) *
      (ENNReal.ofReal (1/2) + ENNReal.ofReal 2 * BandMass X β *
        ENNReal.ofReal (Real.exp (-β * Real.pi^2/t))) ≤ 1 + energy X t

/-- Occurrences keep their labels even at a site of multiplicity greater than one. -/
abbrev Copies (X : Counts) := Σ x : E, Fin (X x)

def NearCube (x : E) : Prop :=
  ∃ y : E, (∀ i, |y i| ≤ 1/2) ∧ dist x y ≤ 20

def GoodCube (θ : ℝ) (X : Counts) : Prop :=
  ∃ (Y : Counts) (_ : IsChecker Y) (M : Copies X → Copies Y → Prop),
    (∀ x y, M x y → dist x.1 y.1 < θ) ∧
    (∀ x y z, M x y → M x z → y = z) ∧
    (∀ x y z, M x z → M y z → x = y) ∧
    (∀ x, NearCube x.1 → ∃ y, M x y) ∧ (∀ y, NearCube y.1 → ∃ x, M x y)

def ShiftCounts (Y : Counts) (x : E) : Counts := fun y => Y (y+x)

def WeightedTests (φ : ℕ → E → ℝ) (n : ℕ) (Y : Counts) : ℝ≥0∞ :=
  ∫⁻ x : E, ENNReal.ofReal (TestSum φ n (ShiftCounts Y x) / (1+‖x‖)^8)

def Periodic (Y : Counts) : Prop := ∃ n, PeriodCell Y n

def TestFailure (θ : ℝ) (B : Event) (Y : Counts) : Prop :=
  (0 : E) ∈ B Y ∧ (¬ GoodCube θ Y ∨ ∃ p, ‖p‖ ≤ 2 ∧ p ∉ B Y)

/-- The compactness of the weighted low-frequency tests. Along the
same subsequence, convergence to a simple checkerboard also gives
a good cube by matching occurrences on a larger window. -/
def WeightedCompact (φ : ℕ → E → ℝ) (θ : ℝ) : Prop :=
  ∀ Y : ℕ → Counts, (∀ n, Periodic (Y n)) →
    (∀ n, WeightedTests φ n (Y n) < ENNReal.ofReal ((n+1:ℝ)⁻¹)) →
    ∃ (σ : ℕ → ℕ) (X : Counts), StrictMono σ ∧ UnitGap X ∧
      Uniform.Approaches (Y ∘ σ) X ∧ UpperSupport (Y ∘ σ) X ∧
      (IsChecker X → ∀ᶠ i in atTop, GoodCube θ (Y (σ i)))

/-- The two estimates before the choice of the recurrence exponent.
The first includes a possible seam loss, the second uses a short cell. -/
def PathBounds (A : Event) (r : ℝ) : Prop :=
  ∃ c c₂ c₃ C₁ C₂ T₀ : ℝ, 0 < c ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < C₁ ∧
    ∀ X, HalfDensity X → ∀ t S : ℝ, 0 < t → T₀ ≤ Real.pi^2 / t → 1 ≤ S →
      (Recurrent (A X) r S ∨ ((A X).Nonempty ∧ ∃ n, PeriodCell X n ∧ (n:ℝ) ≤ S)) →
      (energy X t < energy checker t ∨
        (Periodic X ∧ energy X t = energy checker t)) → ¬ IsChecker X →
      let T := Real.pi^2 / t
      (∃ b L : ℝ, 0 < b ∧ L ≤ C₁ * b ∧
        c₂ * b ≤ L / T + C₂ * (1+S)^4 * Real.exp (-c*T) * b) ∨
      (∃ b Z : ℝ, b ≤ 1 / c₂ ∧ c₃ / S ≤ Z ∧ Z ≤ C₁ * Real.exp (-c*T) * b)

/-- Joint form of the earlier weighted-test compactness and the two
periodic estimates, including periodization of a strict improvement. -/
def RecurrenceInput : Prop :=
  ∃ (φ : ℕ → E → ℝ) (θ : ℝ), 0 < θ ∧ (∀ i, LowFrequency (φ i)) ∧
    WeightedCompact φ θ ∧
    ∀ A B r, 3 < r → LocalEvent A → LocalEvent B → Margin A B r →
      ∀ n : ℕ, (∀ Y, Periodic Y → TestFailure θ B Y →
        ENNReal.ofReal ((n+1:ℝ)⁻¹) ≤ WeightedTests φ n Y) →
      PathBounds A r

namespace CheckerGap
def primal : Set E := {x | ∃ n : Index, integralPoint n = x ∧ Even (∑ i, n i)}

def halfShift (n : Index) : E := WithLp.toLp 2 (fun i => (n i : ℝ) + 1 / 2)

def dual : Set E := Set.range integralPoint ∪ Set.range halfShift

/-- Ordinary Poisson summation for the even-sum lattice of covolume two. -/
def Input : Prop :=
  ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∑' x : primal, (𝓕 φ) x) = (∑' y : dual, φ y) / 2
end CheckerGap

namespace Regular
def RegularBall (Y : Counts) (p : E) (r e : ℝ) : Prop :=
  ∀ x : E, Y x ≠ 0 → dist x p ≤ r →
    Y x = 1 ∧
    (∀ x', Y x' ≠ 0 → x' ≠ x → 2 - e ≤ dist x' x ^ 2) ∧
    (∃ f : Fin 24 → E, Function.Injective f ∧
      ∀ i, Y (f i) ≠ 0 ∧ f i ≠ x ∧ dist (f i) x ^ 2 ≤ 2 + e)

/-- The one-ball theorem specialized to separated neighbors. -/
def OneBall : Prop :=
  ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ ∀ X p, UnitGap X → RegularBall X p r e → IsChecker X

def Shell : Prop :=
  ∀ X : Counts, IsChecker X → ∀ x : E, X x ≠ 0 →
    X x = 1 ∧
    (∀ y, X y ≠ 0 → y ≠ x → 2 ≤ dist y x ^ 2) ∧
    ∃ f : Fin 24 → E, Function.Injective f ∧
      ∀ i, X (f i) ≠ 0 ∧ dist (f i) x ^ 2 = 2

/-- An occurrence at x has a label i less than the count at x. On each bounded
window, occurrences on both sides eventually have inverse matches within δ.
The partner may lie just outside the window. -/
def LocalConvergence (Y : ℕ → Counts) (X : Counts) : Prop :=
  ∀ L δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ f g : E × ℕ → E × ℕ,
    (∀ a, a.2 < X a.1 → ‖a.1‖ ≤ L →
      (f a).2 < Y n (f a).1 ∧ dist (f a).1 a.1 ≤ δ ∧ g (f a) = a) ∧
    (∀ b, b.2 < Y n b.1 → ‖b.1‖ ≤ L →
      (g b).2 < X (g b).1 ∧ dist (g b).1 b.1 ≤ δ ∧ f (g b) = b)

def CompactnessInput : Prop :=
  ∃ R : ℝ, 0 < R ∧ (∀ X, UnitGap X → Covers R X) ∧
    ∀ (Y : ℕ → Counts) (p : ℕ → E), (∀ n, UnitGap (Y n)) →
    ∃ (σ : ℕ → ℕ) (X : Counts), StrictMono σ ∧ UnitGap X ∧
      Approaches (fun n x => Y (σ n) (x + p (σ n))) X ∧
      LocalConvergence (fun n x => Y (σ n) (x + p (σ n))) X
end Regular

namespace Bump
open PlaneGap.Trace
open scoped ComplexConjugate
/-- Projection from the universal cover. -/
def project (x : Space 2) : Torus := (x 0, x 1)

/-- Product probability Haar measure. -/
abbrev haar : Measure Torus := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

def coeff (b : Torus → ℂ) (n : ℤ × ℤ) : ℂ :=
  ∫ x, χ (-n.1) (-n.2) x * b x ∂haar

def correlation (b : Torus → ℂ) (x : Torus) : ℂ :=
  ∫ y, b (x + y) * conj (b y) ∂haar

/-- Fourier pairing with the array, before any restriction to its spectrum. -/
def IsTrace (g : Plane) (D : smooth →ₗ[ℂ] ℂ) : Prop :=
  ∀ b : smooth, D b = ∑' n : ℤ × ℤ, g n.1 n.2 * coeff b.val n

/-- Smooth multiplier lemma on a finite union of torsion cosets. -/
def Annihilation : Prop :=
  ∀ g, Binary g → (∃ I, Cover (spectrum g) I) →
    ∀ D, IsTrace g D → ∀ b : smooth, EqOn b.val 0 (spectrum g) → D b = 0

/-- Periodization of a test in a single chart, with the usual sampling identity. -/
def Periodization : Prop :=
  ∀ W : Set (Space 2), IsOpen W → InjOn project W → ∀ φ, Test W φ →
    ∃ b : smooth, (∀ x ∈ W, b.val (project x) = φ x) ∧
      (∀ t ∉ project '' W, b.val t = 0) ∧
      ∀ n : ℤ × ℤ, coeff b.val n = 𝓕 φ !₂[(n.1 : ℝ), (n.2 : ℝ)]

/-- Only absolute summability from rapid Fourier decay is needed. -/
def Absolute : Prop := ∀ b : smooth, Summable (fun n => ‖coeff b.val n‖)

/-- The unnormalized torus autocorrelation identity for arbitrary smooth symbols. -/
def Autocorrelation : Prop :=
  ∀ b : smooth, Smooth (correlation b.val) ∧
    ∀ x, HasSum (fun n : ℤ × ℤ => coeff b.val n * conj (coeff b.val n) * χ n.1 n.2 x)
      (correlation b.val x)

/-- Values of a trace on individual characters. -/
def Modes (g : Plane) (D : smooth →ₗ[ℂ] ℂ) : Prop :=
  ∀ k l : ℤ, ∃ h : Smooth (χ k l), D ⟨χ k l, h⟩ = g k l

/-- The local trace on periodized tests in a gap. -/
def OnGap (U : Set (Space 2)) (D : smooth →ₗ[ℂ] ℂ) : Prop :=
  ∀ φ, Test U φ → ∀ b : smooth,
    (∀ n : ℤ × ℤ, coeff b.val n = 𝓕 φ !₂[(n.1 : ℝ), (n.2 : ℝ)]) → D b = φ 0 / 10

/-- Evaluation of absolutely convergent character expansions, allowing repetitions. -/
def Evaluates (g : Plane) (D : smooth →ₗ[ℂ] ℂ) : Prop :=
  ∀ (p : ℤ × ℤ → ℤ × ℤ) (a : ℤ × ℤ → ℂ), Summable (fun n => ‖a n‖) →
    ∀ b : smooth, (∀ x, HasSum (fun n => a n * χ (p n).1 (p n).2 x) (b.val x)) →
      HasSum (fun n => a n * g (p n).1 (p n).2) (D b)

/-- The spectral multiplier lemma and two ordinary Fourier facts. -/
structure Input : Prop where
  annihilation : Annihilation
  periodization : Periodization
  absolute : Absolute
end Bump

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end PlaneGap
