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
public import PlaneGap.GridTheorem
public import PlaneGap.Mesh

@[expose] public section
noncomputable section
namespace PlaneGap.SliceGeometry

theorem high_one {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    high ε 1 ≠ 0 ∧ ‖(high ε 1).1‖ = 3/10 ∧ ‖(high ε 1).2‖ = 1/10 := by
  have hx : ‖(high ε 1).1‖ = 3/10 := by
    norm_num [high, UnitAddCircle.norm_eq, round_eq]
  refine ⟨?_, hx, ?_⟩
  · intro hz
    norm_num [hz] at hx
  · rcases he with rfl | rfl <;> norm_num [high, UnitAddCircle.norm_eq, round_eq]

theorem high_two {ε : ℤ} (he : ε = 1 ∨ ε = -1) :
    high ε 2 ≠ 0 ∧ ‖(high ε 2).1‖ = 2/5 ∧ ‖(high ε 2).2‖ = 1/5 := by
  have hx : ‖(high ε 2).1‖ = 2/5 := by
    norm_num [high, UnitAddCircle.norm_eq, round_eq]
  refine ⟨?_, hx, ?_⟩
  · intro hz
    norm_num [hz] at hx
  · rcases he with rfl | rfl <;> norm_num [high, UnitAddCircle.norm_eq, round_eq]

theorem ten_smul_high (ε m : ℤ) : (10 : ℕ) • high ε m = 0 := by
  have tenth (k : ℤ) : (10 : ℕ) • (↑((k : ℝ) * m / 10) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨k * m, ?_⟩
    norm_num [zsmul_eq_mul, nsmul_eq_mul]
    ring
  exact Prod.ext (by simpa [high] using tenth 3) (tenth ε)

theorem smul_high (ε : ℤ) {a : ℕ} (ha : a % 10 = 1) : a • high ε 1 = high ε 1 := by
  rw [nsmul_eq_mod_nsmul a (ten_smul_high ε 1), ha, one_nsmul]

theorem first {w : Weight} {S : Set (Torus × Torus)} {ε : ℤ}
    (h : Conditions w S) (he : ε = 1 ∨ ε = -1) {t : Torus}
    (hm : (t, high ε 1) ∈ S) : SliceCost w t := by
  intro n hn h10 ht a ha ha10
  have hp : n • (t, high ε 1) = 0 := by
    refine Prod.ext ht ?_
    change n • high ε 1 = 0
    rw [nsmul_eq_mod_nsmul n (ten_smul_high ε 1), Nat.mod_eq_zero_of_dvd h10, zero_nsmul]
  have hm' : (a • t, a • high ε 1) ∈ S := h.2 _ hm n hn hp a ha
  rw [smul_high ε ha10] at hm'
  obtain ⟨hne, hx, hy⟩ := high_one he
  have hc := h.1 _ hm' (fun hz => hne (congrArg Prod.snd hz))
  simpa only [Cost, hx, hy, FirstCost, Prod.smul_def] using hc

theorem second {w : Weight} {S : Set (Torus × Torus)} {ε : ℤ}
    (h : Conditions w S) (he : ε = 1 ∨ ε = -1) (hm : (0, high ε 2) ∈ S) :
    1 ≤ w 2 * (2/5)^2 + w 3 * (1/5)^2 := by
  obtain ⟨hne, hx, hy⟩ := high_two he
  have hc := h.1 _ hm (fun hz => hne (congrArg Prod.snd hz))
  simpa [Cost, hx, hy] using hc

end PlaneGap.SliceGeometry
