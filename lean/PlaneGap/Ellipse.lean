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

namespace PlaneGap.Ellipse

/-! Scalar estimates for the plane restriction and the two slices in Part IV. -/

variable {a b c s x y z : ℝ}

theorem threshold_le (ha : 1 ≤ a) (hab : a ≤ b) (hprod : a * b * c * s = 25) :
    (3 - 25 / (c * s)) / 4 ≤ 1 - (a + b) / 4 := by
  have hz : c * s ≠ 0 := by
    intro h
    rw [mul_assoc (a * b), h, mul_zero] at hprod
    norm_num at hprod
  have heq : 25 / (c * s) = a * b := by
    rw [div_eq_iff hz, ← mul_assoc]
    exact hprod.symm
  rw [heq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hab))]

/-- A tangent bound for the square root and a chord bound for the reciprocal
    on the whole product interval, used for both the ellipse and the slice. -/
theorem product_bounds (hzlo : 163 / 10 ≤ z) (hzhi : z ≤ 25) :
    8 * Real.sqrt z ≤ z + 16 ∧ 25 / z ≤ (413 - 10 * z) / 163 := by
  have hz : 0 < z := by linarith only [hzlo]
  constructor
  · nlinarith only [sq_nonneg (Real.sqrt z - 4), Real.sq_sqrt hz.le]
  · apply (div_le_iff₀ hz).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzlo) (sub_nonneg.mpr hzhi)]

theorem threshold_lower (hzlo : 163 / 10 ≤ z) : 183 / 500 < (3 - 25 / z) / 4 := by
  have h : 25 / z < 192 / 125 := by
    apply (div_lt_iff₀ (show 0 < z by linarith only [hzlo])).2
    linarith only [hzlo]
  linarith only [h]

theorem threshold_lower_of_eighteen_le (hz : 18 ≤ z) : 29 / 72 ≤ (3 - 25 / z) / 4 := by
  have h : 25 / z ≤ 25 / 18 := by
    apply (div_le_iff₀ (show 0 < z by linarith only [hz])).2
    linarith only [hz]
  linarith only [h]

theorem lower_endpoint_ratio_lt (hzlo : 163 / 10 ≤ z) (hzhi : z ≤ 25) :
    Real.sqrt z / ((3 - 25 / z) / 4) < 23 / 2 := by
  obtain ⟨hr, hi⟩ := product_bounds hzlo hzhi
  apply (div_lt_iff₀ (lt_trans (by norm_num) (threshold_lower hzlo))).2
  linarith only [hzlo, hr, hi]

/-- The right endpoint bound for s/D₀ also holds throughout the interval. -/
theorem s_ratio_le (hzlo : 163 / 10 ≤ z) (hs3 : 3 * s ≤ z) (hs : s ≤ 6) :
    s / ((3 - 25 / z) / 4) ≤ 432 / 29 := by
  apply (div_le_iff₀ (lt_trans (by norm_num) (threshold_lower hzlo))).2
  rcases le_total z 18 with h | h
  · have hz : 0 < z := by linarith only [hzlo]
    have hi : 25 / z ≤ 3 - 29 * s / 108 := by
      apply (div_le_iff₀ hz).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 29 * z - 450 by linarith only [hzlo]), mul_le_mul_of_nonneg_right hs3 hz.le]
    linarith only [hi]
  · linarith only [hs, threshold_lower_of_eighteen_le h]

theorem upper_c_ratio_le (hzlo : 163 / 10 ≤ z) (hzhi : z ≤ 25) :
    (z / min 6 (z / 3)) / ((3 - 25 / z) / 4) ≤ 25 / 3 := by
  apply (div_le_iff₀ (lt_trans (by norm_num) (threshold_lower hzlo))).2
  rcases le_total z 18 with h | h
  · have heq : z / (z / 3) = 3 := by
      apply (div_eq_iff (show z / 3 ≠ 0 by linarith only [hzlo])).2
      ring
    rw [min_eq_right (show z / 3 ≤ 6 by linarith only [h]), heq]
    linarith only [threshold_lower hzlo]
  · rw [min_eq_left (show 6 ≤ z / 3 by linarith only [h])]
    have hi : 25 / z ≤ 3 - 2 * z / 25 := by
      apply (div_le_iff₀ (show 0 < z by linarith only [hzlo])).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzhi)
        (show 0 ≤ 2 * z - 25 by linarith only [h])]
    linarith only [hi]

theorem upper_endpoint_ratios_lt (hzlo : 163 / 10 ≤ z) (hzhi : z ≤ 25) :
    (z / min 6 (z / 3)) / ((3 - 25 / z) / 4) < 9 ∧
    min 6 (z / 3) / ((3 - 25 / z) / 4) < 15 := by
  have hs3 : 3 * min 6 (z / 3) ≤ z := by linarith only [min_le_right (6 : ℝ) (z / 3)]
  exact ⟨lt_of_le_of_lt (upper_c_ratio_le hzlo hzhi) (by norm_num),
    lt_of_le_of_lt (s_ratio_le hzlo hs3 (min_le_left _ _)) (by norm_num)⟩

/-- The two potential maximizing vertices of W₂ in squared coordinates are
    (0, 1/15) and (55/1200, 47/1200). -/
theorem w2_cost_le (hcs : c ≤ s) (hs : 0 ≤ s)
    (hr : x ^ 2 + y ^ 2 ≤ 17 / 200) (he : 9 * x ^ 2 + 15 * y ^ 2 ≤ 1) :
    c * x ^ 2 + s * y ^ 2 ≤ max (s / 15) ((55 * c + 47 * s) / 1200) := by
  rcases le_total (5 * c) (3 * s) with h | h
  · apply le_max_of_le_left
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),
      mul_le_mul_of_nonneg_left he hs]
  · apply le_max_of_le_right
    nlinarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hcs)]

/-- Bound both vertices by D₀. For the second vertex use
    55c + 47s = 47(c + s) + 8c and linear bounds in cs for each summand. -/
theorem w2_bound_lt (hcs : c ≤ s) (hs : s ≤ 6) (hc : 3 < c)
    (hzlo : 163 / 10 < c * s) (hzhi : c * s ≤ 25) :
    max (s / 15) ((55 * c + 47 * s) / 1200) < (3 - 25 / (c * s)) / 4 := by
  have hz : 16 < c * s := by linarith only [hzlo]
  have hzpos : 0 < c * s := by linarith only [hz]
  apply max_lt
  · have hs3 : 3 * s ≤ c * s :=
      mul_le_mul_of_nonneg_right hc.le (by linarith only [hc, hcs])
    have hD := threshold_lower hzlo.le
    have h := (div_le_iff₀ (lt_trans (by norm_num) hD)).mp (s_ratio_le hzlo.le hs3 hs)
    linarith only [h, hD]
  · have hsum : 3 * (c + s) ≤ c * s + 9 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr (hc.le.trans hcs))]
    have hlin : 8 * c ≤ c * s + 16 := by
      nlinarith only [sq_nonneg (c - 4),
        mul_le_mul_of_nonneg_left hcs (show 0 ≤ c by linarith only [hc])]
    have h : 25 / (c * s) < 3 - (50 * (c * s) + 471) / 900 := by
      apply (div_lt_iff₀ hzpos).2
      nlinarith only [hz, mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hzhi)]
    linarith only [h, hsum, hlin]

/-- Part IV §1. The closed W₂ lies in the open plane ellipse. -/
theorem w2_inclusion (ha : 1 ≤ a) (hab : a ≤ b) (_hbc : b ≤ c) (hcs : c ≤ s)
    (hs : s ≤ 6) (hprod : a * b * c * s = 25) (hc : 3 < c)
    (hzlo : 163 / 10 < c * s) (hzhi : c * s ≤ 25)
    (hr : x ^ 2 + y ^ 2 ≤ 17 / 200) (he : 9 * x ^ 2 + 15 * y ^ 2 ≤ 1) :
    c * x ^ 2 + s * y ^ 2 < 1 - (a + b) / 4 := by
  calc
    _ ≤ max (s / 15) ((55 * c + 47 * s) / 1200) :=
      w2_cost_le hcs (by linarith only [hc, hcs]) hr he
    _ < (3 - 25 / (c * s)) / 4 := w2_bound_lt hcs hs hc hzlo hzhi
    _ ≤ _ := threshold_le ha hab hprod

/-- The cost in the two suppressed phases at distances at most one half. -/
theorem suppressed_cost_le (ha : 1 ≤ a) (hab : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1 / 2) (hy' : y ≤ 1 / 2) :
    a * x ^ 2 + b * y ^ 2 ≤ (a + b) / 4 := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx, hx']
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy, hy']
  linarith only [mul_le_mul_of_nonneg_left hx2 ha0, mul_le_mul_of_nonneg_left hy2 (ha0.trans hab)]

/-- The two small phases of the first slice, allowing either assignment. -/
theorem small_cost_le (ha : 1 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (x ≤ 2 / 5 ∧ y ≤ 1 / 2) ∨ (x ≤ 1 / 2 ∧ y ≤ 2 / 5)) :
    a * x ^ 2 + b * y ^ 2 ≤ 4 / 25 + a * b / 4 := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hb0 := ha0.trans hab
  have h : 4 / 25 * a + b / 4 ≤ 4 / 25 + a * b / 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ 25 * b - 16 by linarith only [ha, hab])]
  apply le_trans _ h
  rcases hxy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
  · have hx2 : x ^ 2 ≤ 4 / 25 := by nlinarith only [hx, hx']
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy, hy']
    linarith only [mul_le_mul_of_nonneg_left hx2 ha0, mul_le_mul_of_nonneg_left hy2 hb0]
  · have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith only [hx, hx']
    have hy2 : y ^ 2 ≤ 4 / 25 := by nlinarith only [hy, hy']
    linarith only [hab, mul_le_mul_of_nonneg_left hx2 ha0, mul_le_mul_of_nonneg_left hy2 hb0]

theorem large_cost_le (hcs : c ≤ s) (hs : s ≤ 6) (hc : 3 < c) :
    c * (3 / 10) ^ 2 + s * (1 / 10) ^ 2 ≤ Real.sqrt (c * s) / 10 := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hz := mul_nonneg hc0 (hc0.trans hcs)
  have h : (9 * c + s) / 10 ≤ Real.sqrt (c * s) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    nlinarith only [Real.sq_sqrt hz, mul_nonneg (sub_nonneg.mpr hcs)
      (show 0 ≤ 81 * c - s by linarith only [hc, hs])]
  linarith only [h]

theorem first_slice_bound (hzlo : 163 / 10 ≤ z) (hzhi : z ≤ 25) :
    Real.sqrt z / 10 + 4 / 25 + (25 / 4) / z < 948 / 1000 := by
  obtain ⟨hr, hi⟩ := product_bounds hzlo hzhi
  rw [div_right_comm (25 : ℝ) 4 z]
  linarith only [hzlo, hr, hi]

theorem first_slice_at_25 :
    Real.sqrt 25 / 10 + 4 / 25 + (25 / 4) / 25 = 91 / 100 := by
  rw [show Real.sqrt 25 = 5 by norm_num]
  norm_num

theorem first_slice_cost_lt (hcs : c ≤ s) (hs : s ≤ 6) (hc : 3 < c)
    (hzlo : 163 / 10 < c * s) (hzhi : c * s ≤ 25) :
    9 / 100 * c + 1 / 100 * s + 4 / 25 + (25 / 4) / (c * s) < 1 := by
  linarith only [large_cost_le hcs hs hc, first_slice_bound hzlo.le hzhi]

/-- Part IV §2. The first slice cannot have a small distance at most 2/5. -/
theorem first_slice_lt (ha : 1 ≤ a) (hab : a ≤ b) (_hbc : b ≤ c) (hcs : c ≤ s)
    (hs : s ≤ 6) (hprod : a * b * c * s = 25) (hc : 3 < c)
    (hzlo : 163 / 10 < c * s) (hzhi : c * s ≤ 25)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (x ≤ 2 / 5 ∧ y ≤ 1 / 2) ∨ (x ≤ 1 / 2 ∧ y ≤ 2 / 5)) :
    a * x ^ 2 + b * y ^ 2 + c * (3 / 10) ^ 2 + s * (1 / 10) ^ 2 < 1 := by
  have hz : 0 < c * s := by linarith only [hzlo]
  have heq : (25 / 4) / (c * s) = a * b / 4 := by
    apply (div_eq_iff hz.ne').2
    nlinarith only [hprod]
  have h := first_slice_cost_lt hcs hs hc hzlo hzhi
  rw [heq] at h
  linarith only [h, small_cost_le ha hab hx hy hxy]

theorem doubled_cost_lt_of_five_lt (hs : s ≤ 6) (hzhi : c * s ≤ 25) (h5 : 5 < s) :
    c * (2 / 5) ^ 2 + s * (1 / 5) ^ 2 < 1 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ s by linarith only [h5])
  nlinarith only [hzhi, mul_pos (sub_pos.mpr h5) (show 0 < 20 - s by linarith only [hs])]

theorem doubled_cost_le (hcs : c ≤ s) (hs : s ≤ 6) (hzhi : c * s ≤ 25) :
    c * (2 / 5) ^ 2 + s * (1 / 5) ^ 2 ≤ 1 := by
  rcases le_or_gt s 5 with h5 | h5
  · linarith only [hcs, h5]
  · exact (doubled_cost_lt_of_five_lt hs hzhi h5).le

/-- Part IV §2. The lower bound at the doubled frequency forces equality. -/
theorem doubled_cost_forces (ha : 1 ≤ a) (hab : a ≤ b) (_hbc : b ≤ c) (hcs : c ≤ s)
    (hs : s ≤ 6) (hprod : a * b * c * s = 25) (_hc : 3 < c)
    (_hzlo : 163 / 10 < c * s) (hzhi : c * s ≤ 25)
    (hcost : 1 ≤ c * (2 / 5) ^ 2 + s * (1 / 5) ^ 2) :
    a = 1 ∧ b = 1 ∧ c = 5 ∧ s = 5 := by
  have hs5 : s ≤ 5 := le_of_not_gt fun h5 =>
    (doubled_cost_lt_of_five_lt hs hzhi h5).not_ge hcost
  have hc' : c = 5 := by linarith only [hcs, hs5, hcost]
  have hs' : s = 5 := by linarith only [hcs, hs5, hc']
  rw [hc', hs'] at hprod
  have hb : b ≤ 1 := by
    nlinarith only [hprod, mul_le_mul_of_nonneg_right ha
      (show 0 ≤ b by linarith only [ha, hab])]
  exact ⟨le_antisymm (hab.trans hb) ha, le_antisymm hb (ha.trans hab), hc', hs'⟩

end PlaneGap.Ellipse

end
