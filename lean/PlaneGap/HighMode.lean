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

@[expose] public section
noncomputable section
namespace PlaneGap.HighMode

lemma primitive : IsPrimitiveRoot (Complex.exp (-(2 * Real.pi * Complex.I) / 10)) 10 := by
  rw [neg_div, Complex.exp_neg]
  simpa using (Complex.isPrimitiveRoot_exp 10 (by decide)).inv

variable {ζ : ℂ} {g : Plane} {ε r : ℤ}

-- In each row, the occupied column represents ε(r - 3k) modulo ten.
private lemma column (hε : ε = 1 ∨ ε = -1) (r k : ℤ) :
    ∃ i ∈ Finset.range 10, ∀ l ∈ Finset.range 10,
      (3 * k + ε * (l : ℤ) - r) % 10 = 0 ↔ l = i := by
  refine ⟨((ε * (r - 3 * k)) % 10).toNat, Finset.mem_range.mpr (by omega), ?_⟩
  intro l hl
  rw [Finset.mem_range] at hl
  have h : (l : ℤ) % 10 = (ε * (r - 3 * k)) % 10 ↔
      l = ((ε * (r - 3 * k)) % 10).toNat := by omega
  rw [← h, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rcases hε with rfl | rfl
  · ring_nf
  · rw [show 3 * k + -1 * (l : ℤ) - r = -((l : ℤ) - -1 * (r - 3 * k)) by ring,
        ← Int.dvd_iff_emod_eq_zero, Int.dvd_neg, Int.dvd_iff_emod_eq_zero]

-- Evaluate a row using only the value of the character on the occupied column.
private lemma row_sum (hζ : IsPrimitiveRoot ζ 10) (hε : ε = 1 ∨ ε = -1)
    (hg : ∀ k l : ℤ, g k l = if (3 * k + ε * l - r) % 10 = 0 then 1 else 0)
    (k : ℕ) {f : ℕ → ℂ} {z : ℂ}
    (hf : ∀ l : ℕ, ζ ^ (3 * (k : ℤ) + ε * (l : ℤ)) = ζ ^ r → f l = z) :
    (∑ l ∈ Finset.range 10, g k l * f l) = z := by
  obtain ⟨i, hi, hcol⟩ := column hε r k
  rw [Finset.sum_eq_single_of_mem i hi]
  · have he := (hcol i hi).mpr rfl
    rw [hg, ite_eq_left he, one_mul]
    apply hf
    have hn := hζ.ne_zero (by decide)
    rw [← div_eq_one_iff_eq (zpow_ne_zero r hn), ← zpow_sub₀ hn,
        hζ.zpow_eq_one_iff_dvd]
    exact Int.dvd_of_emod_eq_zero he
  · intro l hl hli
    rw [hg, ite_eq_right (mt (hcol l hl).mp hli), zero_mul]

lemma coeff_matching (hζ : IsPrimitiveRoot ζ 10) (hε : ε = 1 ∨ ε = -1)
    (hg : ∀ k l : ℤ, g k l = if (3 * k + ε * l - r) % 10 = 0 then 1 else 0)
    (m : ℤ) : coeff ζ ε m g = (ζ ^ r) ^ m := by
  calc
    coeff ζ ε m g = (∑ _k ∈ Finset.range 10, (ζ ^ r) ^ m) / 10 := by
      unfold coeff
      congr 1
      refine Finset.sum_congr rfl fun k _ => row_sum hζ hε hg k ?_
      intro l hl
      rw [zpow_mul', hl]
    _ = (ζ ^ r) ^ m := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

-- The opposite sign changes the exponent to 6k - r on the support.
lemma coeff_opposite (hζ : IsPrimitiveRoot ζ 10) (hε : ε = 1 ∨ ε = -1)
    (hg : ∀ k l : ℤ, g k l = if (3 * k + ε * l - r) % 10 = 0 then 1 else 0) :
    coeff ζ (-ε) 1 g = 0 := by
  calc
    coeff ζ (-ε) 1 g = (∑ k ∈ Finset.range 10, (ζ ^ 6) ^ k / ζ ^ r) / 10 := by
      unfold coeff
      congr 1
      refine Finset.sum_congr rfl fun k _ => row_sum hζ hε hg k ?_
      intro l hl
      rw [one_mul, show 3 * (k : ℤ) + -ε * (l : ℤ) =
          6 * (k : ℤ) - (3 * (k : ℤ) + ε * (l : ℤ)) by ring,
        zpow_sub₀ (hζ.ne_zero (by decide)), hl, zpow_mul, zpow_natCast]
      norm_num
    _ = 0 := by
      have h6 : ζ ^ 6 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
      have h10 : (ζ ^ 6) ^ 10 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [← Finset.sum_div, geom_sum_eq h6, h10, sub_self, zero_div, zero_div, zero_div]

theorem exists_coeff_ne_zero (hζ : IsPrimitiveRoot ζ 10) (hg : Classified g) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ coeff ζ ε 1 g ≠ 0 := by
  obtain ⟨s, t, hs, h⟩ := hg
  refine ⟨s, hs, ?_⟩
  rw [coeff_matching hζ hs h, zpow_one]
  exact zpow_ne_zero t (hζ.ne_zero (by decide))

theorem coeff_two_eq_sq (hζ : IsPrimitiveRoot ζ 10) (hg : Classified g)
    (hε : ε = 1 ∨ ε = -1) (hne : coeff ζ ε 1 g ≠ 0) :
    coeff ζ ε 2 g = (coeff ζ ε 1 g) ^ 2 := by
  obtain ⟨s, t, hs, h⟩ := hg
  have he : ε = s ∨ ε = -s := by omega
  rcases he with rfl | rfl
  · rw [coeff_matching hζ hs h, coeff_matching hζ hs h, zpow_one]
    norm_num
  · exact (hne (coeff_opposite hζ hs h)).elim

end PlaneGap.HighMode
