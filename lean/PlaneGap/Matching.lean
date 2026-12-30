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
public import PlaneGap.HighMode
public import PlaneGap.GridData

@[expose] public section
noncomputable section
namespace PlaneGap.Matching

private lemma matching_phase {g : Plane} {ε : ℤ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ 10) (he : ε = 1 ∨ ε = -1)
    (hg : Classified g) (hne : HighMode.coeff ζ ε 1 g ≠ 0) :
    ∃ r : ℤ, HighMode.coeff ζ ε 1 g = ζ ^ r ∧
      ∀ k l : ℤ, g k l = if (3*k + ε*l - r) % 10 = 0 then 1 else 0 := by
  obtain ⟨s, r, hs, h⟩ := hg
  have : ε = s ∨ ε = -s := by omega
  rcases this with rfl | rfl
  · exact ⟨r, by rw [HighMode.coeff_matching hz hs h, zpow_one], h⟩
  · exact (hne (HighMode.coeff_opposite hz hs h)).elim

/-- Alternating the nonzero coefficient shifts the occupied residue by five. -/
theorem align (X : Counts) (G : Grid) (ε : ℤ) (he : ε = 1 ∨ ε = -1)
    (hclass : ∀ i j, Classified (tile X G i j)) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 10)
    (h0 : HighMode.coeff ζ ε 1 (tile X G 0 0) ≠ 0)
    (hv : ∀ i j, HighMode.coeff ζ ε 1 (tile X G i j) =
      HighMode.coeff ζ ε 1 (tile X G 0 0) * (-1 : ℂ) ^ (i+j)) :
    ∃ r : ℤ, ∀ i j k l : ℤ, X (G.node ![i,j,k,l]) =
      if (3*k + ε*l - (r + 5*(i+j))) % 10 = 0 then 1 else 0 := by
  obtain ⟨r, hr, _⟩ := matching_phase hz he (hclass 0 0) h0
  have h5 : ζ ^ (5 : ℤ) = -1 := by
    exact_mod_cast (hz.pow (by decide) (show 10 = 5 * 2 by decide)).eq_neg_one_of_two_right
  refine ⟨r, ?_⟩
  intro i j k l
  have hne : HighMode.coeff ζ ε 1 (tile X G i j) ≠ 0 := by
    rw [hv]
    exact mul_ne_zero h0 (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨t, ht, htile⟩ := matching_phase hz he (hclass i j) hne
  have hn := hz.ne_zero (by decide)
  have hphase : ζ ^ t = ζ ^ (r + 5*(i+j)) := by
    rw [← ht, hv, hr, zpow_add₀ hn, zpow_mul, h5]
  have hres : t % 10 = (r + 5*(i+j)) % 10 := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    apply (hz.zpow_eq_one_iff_dvd _).mp
    rw [zpow_sub₀ hn, hphase, div_self (zpow_ne_zero _ hn)]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  change tile X G i j k l = _
  rw [htile, Int.sub_emod, hres, ← Int.sub_emod]

end PlaneGap.Matching
