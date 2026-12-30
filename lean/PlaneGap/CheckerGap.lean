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
public import PlaneGap.Definitions
public import Mathlib.Data.Pi.Interval

@[expose] public section
noncomputable section
namespace PlaneGap.CheckerGap
open Set
open scoped FourierTransform ContDiff

private def box (x : E) (k : ℤ) : Finset Index :=
  Finset.Icc (fun i => ⌊x i⌋ - k) (fun i => ⌊x i⌋ + k)

open scoped Classical in
private theorem checker_eq (x : E) :
    checker x = if x ∈ primal then 1 else 0 := rfl

private theorem mem_box {n : Index} {x : E} {k : ℤ}
    (hd : dist (integralPoint n) x ≤ (k : ℝ)) : n ∈ box x k := by
  have bounds (i : Fin 4) : ⌊x i⌋ - k ≤ n i ∧ n i ≤ ⌊x i⌋ + k := by
    have hi := (PiLp.dist_apply_le (integralPoint n) x i).trans hd
    rw [Real.dist_eq, abs_le] at hi
    change -(k : ℝ) ≤ (n i : ℝ) - x i ∧ (n i : ℝ) - x i ≤ (k : ℝ) at hi
    constructor
    · simpa only [Int.floor_sub_intCast, Int.floor_intCast] using
        Int.floor_mono (show x i - (k : ℝ) ≤ (n i : ℝ) by linarith)
    · simpa only [Int.floor_add_intCast, Int.floor_intCast] using
        Int.floor_mono (show (n i : ℝ) ≤ x i + (k : ℝ) by linarith)
  exact Finset.mem_Icc.mpr ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩

private theorem mem_image_box {y x : E} {k : ℤ} (hy : checker y ≠ 0)
    (hd : dist y x ≤ (k : ℝ)) : y ∈ (box x k).image integralPoint := by
  classical
  have hp : y ∈ primal := by
    by_contra h
    exact hy ((checker_eq y).trans (ite_eq_right h))
  obtain ⟨n, rfl, _⟩ := hp
  exact Finset.mem_image.mpr ⟨n, mem_box hd, rfl⟩

theorem locallyFinite : LocallyFiniteCounts checker := by
  intro R
  refine ((box 0 ⌈R⌉).image integralPoint).finite_toSet.subset ?_
  rintro y ⟨hy, hR⟩
  apply mem_image_box hy
  rw [dist_zero_right]
  exact hR.trans (Int.le_ceil R)

theorem count_le (x : E) : count checker x 1 ≤ 81 := by
  classical
  have hcard : (box x 1).card = 81 := by
    have h (z : ℤ) : (Finset.Icc (z - 1) (z + 1)).card = 3 := by
      rw [Int.card_Icc]
      omega
    simp [box, Pi.card_Icc, h]
  let s := (box x 1).image integralPoint
  unfold count
  rw [tsum_eq_sum (s := s)]
  · calc
      _ ≤ ∑ _y ∈ s, (1 : ℕ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [checker_eq]
        split_ifs <;> simp
      _ = s.card := by simp
      _ ≤ (box x 1).card := Finset.card_image_le
      _ = 81 := hcard
  · intro y hy
    split
    · rename_i hd
      by_contra h
      exact hy (mem_image_box h (by simpa using hd))
    · rfl

theorem zero_mem_dual : (0 : E) ∈ dual := by
  left
  refine ⟨0, ?_⟩
  ext i
  simp [integralPoint]

private theorem half_sq (z : ℤ) : (1 : ℝ) / 4 ≤ ((z : ℝ) + 1 / 2) ^ 2 := by
  have h : (0 : ℝ) ≤ z ∨ (z : ℝ) ≤ -1 := by
    exact_mod_cast (show 0 ≤ z ∨ z ≤ -1 by omega)
  rcases h with h | h
  · nlinarith [sq_nonneg (z : ℝ)]
  · nlinarith [sq_nonneg ((z : ℝ) + 1)]

theorem dual_min {y : E} (hy : y ∈ dual) (hne : y ≠ 0) : 1 ≤ ‖y‖ := by
  rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · by_contra! h
    apply hne
    ext i
    have hi := (PiLp.norm_apply_le (integralPoint n) i).trans_lt h
    rw [Real.norm_eq_abs] at hi
    change |(n i : ℝ)| < 1 at hi
    have hi' : |n i| < 1 := by exact_mod_cast hi
    rw [abs_lt] at hi'
    have hz : n i = 0 := by omega
    simp [integralPoint, hz]
  · rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    calc
      (1 : ℝ) ^ 2 = ∑ _i : Fin 4, (1 : ℝ) / 4 := by norm_num
      _ ≤ ∑ i, (halfShift n i) ^ 2 := Finset.sum_le_sum fun i _ => half_sq (n i)

theorem dual_attains : ∃ y ∈ dual, ‖y‖ = 1 := by
  refine ⟨halfShift 0, Or.inr ⟨0, rfl⟩, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  norm_num [halfShift]

theorem dual_sum {φ : E → ℂ} (hs : tsupport φ ⊆ Metric.ball (0 : E) 1) :
    (∑' y : dual, φ y) = φ 0 := by
  refine tsum_eq_single (⟨0, zero_mem_dual⟩ : dual) ?_
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have hlt := Metric.mem_ball.mp (hs hm)
  rw [dist_zero_right] at hlt
  exact (dual_min y.property (fun he => hy (Subtype.ext he))).not_gt hlt

theorem gap (h : Input) : UnitGap checker := by
  classical
  refine ⟨locallyFinite, ⟨81, count_le⟩, ?_⟩
  intro φ hφ
  rw [← dual_sum hφ.2.2, ← h φ hφ.1 hφ.2.1, tsum_subtype primal (𝓕 φ)]
  refine tsum_congr fun x => ?_
  rw [checker_eq, Set.indicator]
  split <;> simp

end PlaneGap.CheckerGap
