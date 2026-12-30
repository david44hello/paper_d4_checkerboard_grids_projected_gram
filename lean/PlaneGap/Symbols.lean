-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

/-!
# Trigonometric filter symbols

The coefficient subring can be the integers or their integral closure in ℂ.
To test a linear functional on a product of symbols, absorb each factor
in turn into the functional. Only values on individual characters are needed.
-/

@[expose] public section
noncomputable section

namespace PlaneGap.Symbols

/-- Trigonometric polynomials with coefficients in `R`. -/
inductive Trig (R : Subring ℂ) : (Torus → ℂ) → Prop where
  | const {c : ℂ} (hc : c ∈ R) : Trig R (fun _ => c)
  | chi (k l : ℤ) : Trig R (χ k l)
  | add {f g : Torus → ℂ} (hf : Trig R f) (hg : Trig R g) : Trig R (f + g)
  | mul {f g : Torus → ℂ} (hf : Trig R f) (hg : Trig R g) : Trig R (f * g)

theorem chi_zero_zero : χ 0 0 = 1 := by
  funext t
  simp [χ, phase]

theorem chi_mul_chi (k l m n : ℤ) : χ k l * χ m n = χ (k + m) (l + n) := by
  funext t
  simp only [Pi.mul_apply, χ, add_smul]
  rw [add_add_add_comm (k • t.1) (m • t.1) (l • t.2) (n • t.2)]
  exact (congrArg (fun z : Circle => (z : ℂ)) (AddCircle.toCircle_add _ _)).symm

theorem chi_add (k l : ℤ) (x y : Torus) : χ k l (x + y) = χ k l x * χ k l y := by
  change phase (k • (x.1 + y.1) + l • (x.2 + y.2)) = _
  rw [smul_add, smul_add, add_add_add_comm]
  exact congrArg (fun z : Circle => (z : ℂ)) (AddCircle.toCircle_add _ _)

theorem chi_nsmul (k l : ℤ) (t : Torus) (n : ℕ) : χ k l (n • t) = χ k l t ^ n := by
  induction n with
  | zero => simp [χ, phase]
  | succ n ih => rw [succ_nsmul, chi_add, ih, pow_succ]

theorem chi_fifth {t : Torus} (ht : Fifth t) (k l : ℤ) : χ k l t ^ 5 = 1 := by
  change (5 : ℕ) • t = 0 at ht
  rw [← chi_nsmul, ht]
  simp [χ, phase]

namespace Trig

variable {R : Subring ℂ} {f : Torus → ℂ}

theorem one : Trig R 1 := const R.one_mem

theorem pow (hf : Trig R f) (n : ℕ) : Trig R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- Applying any integer polynomial to a symbol preserves its coefficient ring. -/
theorem aeval (hf : Trig R f) (P : Polynomial ℤ) :
    Trig R (fun t => Polynomial.aeval (f t) P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    exact (const (intCast_mem R a)).mul (hf.pow n)

theorem prod {ι : Type*} (s : Finset ι) (F : ι → Torus → ℂ)
    (hF : ∀ i ∈ s, Trig R (F i)) : Trig R (∏ i ∈ s, F i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one hF

theorem prod_apply {ι : Type*} (s : Finset ι) (F : ι → Torus → ℂ)
    (hF : ∀ i ∈ s, Trig R (F i)) : Trig R (fun t => ∏ i ∈ s, F i t) := by
  simp_rw [← Finset.prod_apply]
  exact prod s F hF

/-- The shift contributes the constant fifth root at `-t`. -/
theorem chi_sub (hR : ∀ z : ℂ, z ^ 5 = 1 → z ∈ R) {t : Torus} (ht : Fifth t)
    (k l : ℤ) : Trig R (fun x => χ k l (x - t)) := by
  have hneg : Fifth (-t) := by
    unfold Fifth at *
    rw [smul_neg, ht, neg_zero]
  simp only [sub_eq_add_neg, chi_add]
  exact (chi k l).mul (const (hR _ (chi_fifth hneg k l)))

/-- Testing characters suffices for every symbol, without multiplicativity of `L`. -/
theorem linearMap_mem (hf : Trig R f) (L : (Torus → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ k l : ℤ, L (χ k l) ∈ R) : L f ∈ R := by
  induction hf generalizing L with
  | @const c hc =>
    have he : (fun _ : Torus => c) = c • χ 0 0 := by
      rw [chi_zero_zero]
      funext t
      simp
    rw [he, map_smul, smul_eq_mul]
    exact R.mul_mem hc (hL 0 0)
  | chi k l => exact hL k l
  | add _ _ ihf ihg =>
    rw [map_add]
    exact R.add_mem (ihf L hL) (ihg L hL)
  | @mul f g _ _ ihf ihg =>
    refine ihf (L.comp (LinearMap.mulRight ℂ g)) ?_
    intro k l
    refine ihg (L.comp (LinearMap.mulLeft ℂ (χ k l))) ?_
    intro m n
    change L (χ k l * χ m n) ∈ R
    rw [chi_mul_chi]
    exact hL _ _

end Trig

end PlaneGap.Symbols
