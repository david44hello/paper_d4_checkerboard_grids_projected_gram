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

namespace PlaneGap.Matrix

/-! The integer matrix in the coordinates u = k + 2l, v = k - 2l, and the
last parity step of the plane classification. -/

private theorem eq_of_le_of_total {M N : ZMod 5 → ZMod 5 → ℤ}
    (hle : ∀ u v, N u v ≤ M u v)
    (htotal : (∑ u, ∑ v, N u v) = ∑ u, ∑ v, M u v) :
    ∀ u v, M u v = N u v := by
  have hrow (u : ZMod 5) : (∑ v, N u v) ≤ ∑ v, M u v :=
    Finset.sum_le_sum fun v _ => hle u v
  intro u v
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => hrow i)).mp htotal u (Finset.mem_univ u)
  exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun j _ => hle u j)).mp heq v (Finset.mem_univ v)).symm

/-- A nonzero entry forces a full row or a full column of positive integers.
The total of five leaves no room for any further mass. -/
theorem row_or_column (M : ZMod 5 → ZMod 5 → ℤ)
    (hnonneg : ∀ u v, 0 ≤ M u v)
    (htotal : (∑ u, ∑ v, M u v) = 5)
    (hpara : ∀ u v u' v', M u v + M u' v' = M u v' + M u' v) :
    (∃ a, ∀ u v, M u v = if u = a then 1 else 0) ∨
    (∃ a, ∀ u v, M u v = if v = a then 1 else 0) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ u, ∑ v, M u v) ≠ 0 by rw [htotal]; decide)
  obtain ⟨b, _, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hpos : 1 ≤ M a b := by have := hnonneg a b; omega
  by_cases hrow : ∀ v, 1 ≤ M a v
  · left
    refine ⟨a, eq_of_le_of_total (N := fun u _ => if u = a then 1 else 0) ?_ ?_⟩
    · intro u v
      split
      · subst u
        exact hrow v
      · exact hnonneg u v
    · rw [htotal, Finset.sum_comm]
      simp [ZMod.card]
  · push Not at hrow
    obtain ⟨c, hc⟩ := hrow
    right
    refine ⟨b, eq_of_le_of_total (N := fun _ v => if v = b then 1 else 0) ?_ ?_⟩
    · intro u v
      split
      · subst v
        have := hpara u b a c
        have := hnonneg u c
        omega
      · exact hnonneg u v
    · rw [htotal]
      simp [ZMod.card]

private theorem cast_eq_iff (x : ℤ) (a : ZMod 5) :
    (x : ZMod 5) = a ↔ (x - (a.val : ℤ)) % 5 = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (x - (a.val : ℤ)) 5
  simpa [sub_eq_zero] using h

/-- Pull the row or column back to a single congruence on the integer plane. -/
theorem line_indicator (M : ZMod 5 → ZMod 5 → ℤ)
    (hnonneg : ∀ u v, 0 ≤ M u v)
    (htotal : (∑ u, ∑ v, M u v) = 5)
    (hpara : ∀ u v u' v', M u v + M u' v' = M u v' + M u' v) :
    ∃ ε r₅ : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ k l : ℤ,
      M ↑(k + 2 * l) ↑(k - 2 * l) = if (k + 2 * ε * l - r₅) % 5 = 0 then 1 else 0 := by
  rcases row_or_column M hnonneg htotal hpara with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨1, a.val, Or.inl rfl, ?_⟩
    intro k l
    simp only [ha, cast_eq_iff, mul_one]
  · refine ⟨-1, a.val, Or.inr rfl, ?_⟩
    intro k l
    simp only [ha, cast_eq_iff, mul_neg_one, neg_mul, ← sub_eq_add_neg]

/-- Vanishing on the empty residue classes confines the array to one line modulo five. -/
theorem plane_containment (M : ZMod 5 → ZMod 5 → ℤ) (g : ℤ → ℤ → ℂ)
    (hnonneg : ∀ u v, 0 ≤ M u v)
    (htotal : (∑ u, ∑ v, M u v) = 5)
    (hpara : ∀ u v u' v', M u v + M u' v' = M u v' + M u' v)
    (hzero : ∀ k l : ℤ, M ↑(k + 2 * l) ↑(k - 2 * l) = 0 → g k l = 0) :
    ∃ ε r₅ : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ k l : ℤ, (k + 2 * ε * l - r₅) % 5 ≠ 0 → g k l = 0 := by
  obtain ⟨ε, r₅, hε, hline⟩ := line_indicator M hnonneg htotal hpara
  refine ⟨ε, r₅, hε, fun k l h => hzero k l ?_⟩
  rw [hline, ite_eq_right h]

private theorem parity_indicator (b : ℂ)
    (h : 1 / 2 + b = 0 ∨ 1 / 2 + b = 1) :
    ∃ p : ℤ, ∀ s : ℤ, 1 / 2 + b * (-1 : ℂ) ^ s =
      if (s - p) % 2 = 0 then 1 else 0 := by
  rcases h with h | h
  · have hb : b = -(1 / 2) := by linear_combination h
    refine ⟨1, fun s => ?_⟩
    simp only [hb, neg_one_zpow_eq_ite, Int.even_iff]
    split_ifs <;> norm_num <;> omega
  · have hb : b = 1 / 2 := by linear_combination h
    refine ⟨0, fun s => ?_⟩
    simp only [hb, neg_one_zpow_eq_ite, Int.even_iff, sub_zero]
    split <;> norm_num

private theorem line_and_parity (ε r₅ p k l : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (3 * k + ε * l - (5 * p - 2 * r₅)) % 10 = 0 ↔
      (k + 2 * ε * l - r₅) % 5 = 0 ∧ (k + l - p) % 2 = 0 := by
  rcases hε with rfl | rfl <;> omega

/-- At the even site (6r₅, 0) on the line, binarity fixes the sign of b.
The chosen parity p gives the residue 5p - 2r₅ modulo ten. -/
theorem parity_to_mod10 (g : ℤ → ℤ → ℂ) (ε r₅ : ℤ) (b : ℂ)
    (hε : ε = 1 ∨ ε = -1)
    (hbinary : ∀ k l : ℤ, g k l = 0 ∨ g k l = 1)
    (hoff : ∀ k l : ℤ, (k + 2 * ε * l - r₅) % 5 ≠ 0 → g k l = 0)
    (hon : ∀ k l : ℤ, (k + 2 * ε * l - r₅) % 5 = 0 →
      g k l = 1 / 2 + b * (-1 : ℂ) ^ (k + l)) :
    ∃ ε r : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ k l : ℤ,
      g k l = if (3 * k + ε * l - r) % 10 = 0 then 1 else 0 := by
  have heven : Even (6 * r₅ + 0) := Int.even_iff.mpr (by omega)
  have h := hon (6 * r₅) 0 (by rw [mul_zero]; omega)
  rw [heven.neg_one_zpow, mul_one] at h
  have hbin := hbinary (6 * r₅) 0
  rw [h] at hbin
  obtain ⟨p, hp⟩ := parity_indicator b hbin
  refine ⟨ε, 5 * p - 2 * r₅, hε, ?_⟩
  intro k l
  simp only [line_and_parity ε r₅ p k l hε]
  by_cases hline : (k + 2 * ε * l - r₅) % 5 = 0
  · simp only [hline, true_and, hon k l hline, hp]
  · simp [hline, hoff k l hline]

end PlaneGap.Matrix
