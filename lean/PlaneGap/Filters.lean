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

/-!
# Integer filters and the two denominators on the fifth grid

Algebra for Part II. The filter variable is the character of the shift, possibly
twisted by a fifth root of unity. All evaluations at one are in the coefficient
ring, and the vanishing conditions are complex evaluations.
-/

@[expose] public section

noncomputable section

namespace PlaneGap.Filters

open Polynomial

/-! ## Filters for one order -/

/-- The geometric sum in the character raised to the power `d / p`. -/
def primeFilter (d p : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range p, (X ^ (d / p)) ^ j

@[simp] theorem primeFilter_eval_one (d p : ℕ) :
    (primeFilter d p).eval 1 = (p : ℤ) := by
  simp [primeFilter, eval_finsetSum]

theorem primeFilter_aeval_zero {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hpd : p ∣ d)
    {z : ℂ} (hz : IsPrimitiveRoot z d) :
    aeval z (primeFilter d p) = 0 := by
  have h : IsPrimitiveRoot (z ^ (d / p)) p :=
    IsPrimitiveRoot.pow hd hz (Nat.div_mul_cancel hpd).symm
  simp only [primeFilter, map_sum, map_pow, aeval_X]
  exact h.geom_sum_eq_zero hp.one_lt

theorem exists_prime_filter {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hpd : p ∣ d) :
    ∃ P : ℤ[X], P.eval 1 = (p : ℤ) ∧ ∀ z : ℂ, orderOf z = d → aeval z P = 0 :=
  ⟨primeFilter d p, primeFilter_eval_one d p, fun _ hz =>
    primeFilter_aeval_zero hd hp hpd (IsPrimitiveRoot.iff_orderOf.mpr hz)⟩

/-- Bézout's combination keeps all primitive zeros and has value one at one. -/
theorem exists_unit_filter {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpd : p ∣ d) (hqd : q ∣ d) :
    ∃ P : ℤ[X], P.eval 1 = 1 ∧ ∀ z : ℂ, orderOf z = d → aeval z P = 0 := by
  obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes hp hq).mpr hne).isCoprime
  obtain ⟨P, hP, hPz⟩ := exists_prime_filter hd hp hpd
  obtain ⟨Q, hQ, hQz⟩ := exists_prime_filter hd hq hqd
  refine ⟨C a * P + C b * Q, ?_, ?_⟩
  · simpa only [eval_add, eval_mul, eval_C, hP, hQ] using hab
  · intro z hz
    simp only [map_add, map_mul, hPz z hz, hQz z hz, mul_zero, add_zero]

theorem exists_unit_filter_of_not_isPrimePow {d : ℕ} (hd : 1 < d) (h : ¬ IsPrimePow d) :
    ∃ P : ℤ[X], P.eval 1 = 1 ∧ ∀ z : ℂ, orderOf z = d → aeval z P = 0 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hd).mp h
  exact exists_unit_filter (by omega : 0 < d) (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) hpq (Nat.dvd_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hq)

/-! ## The denominator prime to five -/

/-- The non-five prime divisor survives the passage to the character of `5 • v`. -/
theorem exists_prime_dvd_div_gcd_five {d : ℕ} (hd : 0 < d) (h : ∀ k : ℕ, d ≠ 5 ^ k) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime 5 ∧ p ∣ d / d.gcd 5 := by
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ p ≠ 5 := by
    by_contra! hall
    exact h _ (Nat.eq_prime_pow_of_unique_prime_dvd hd.ne' fun {p} => hall p)
  obtain ⟨p, hp, hpd, hp5⟩ := hex
  have hc : p.Coprime 5 := (Nat.coprime_primes hp (by norm_num)).mpr hp5
  refine ⟨p, hp, hc, Nat.dvd_div_of_mul_dvd_right ?_⟩
  exact (hc.of_dvd_right (Nat.gcd_dvd_right d 5)).mul_dvd_of_dvd_of_dvd hpd
    (Nat.gcd_dvd_left d 5)

/-- Part II §1. Use `P` on the fifth power of the character. -/
theorem exists_filter_coprime_five {d : ℕ} (hd : 0 < d) (h : ∀ k : ℕ, d ≠ 5 ^ k) :
    ∃ (p : ℕ) (P : ℤ[X]), p.Prime ∧ p.Coprime 5 ∧ P.eval 1 = (p : ℤ) ∧
      ∀ z : ℂ, orderOf z = d → aeval (z ^ 5) P = 0 := by
  obtain ⟨p, hp, hc, hpd⟩ := exists_prime_dvd_div_gcd_five hd h
  have hg := Nat.gcd_pos_of_pos_left 5 hd
  have hd' := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d 5)) hg
  refine ⟨p, primeFilter (d / d.gcd 5) p, hp, hc, primeFilter_eval_one _ _, ?_⟩
  intro z hz
  exact primeFilter_aeval_zero hd' hp hpd
    ((IsPrimitiveRoot.iff_orderOf.mpr hz).pow_div_gcd 5 hg.ne')

/-- The common value on all fifth roots, for the unscaled character. -/
theorem aeval_at_fifth_power {z : ℂ} (hz : z ^ 5 = 1) (P : ℤ[X]) :
    aeval (z ^ 5) P = ((P.eval 1 : ℤ) : ℂ) := by
  rw [hz]
  simpa using aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 : ℤ) P

/-- The product of the factors keeps the required coprimality, even for no factors. -/
theorem coprime_five_prod {ι : Type*} {s : Finset ι} {p : ι → ℕ}
    (hp : ∀ i ∈ s, (p i).Coprime 5) :
    (∏ i ∈ s, p i).Coprime 5 :=
  Nat.Coprime.prod_left hp

/-- One filter per component for §1, with a jointly positive denominator. -/
theorem exists_first_filters {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i) (h : ∀ i ∈ s, ∀ k : ℕ, d i ≠ 5 ^ k) :
    ∃ (M : ℕ) (P : ι → ℤ[X]), 0 < M ∧ M.Coprime 5 ∧
      (∏ i ∈ s, (P i).eval 1) = (M : ℤ) ∧
      ∀ i ∈ s, ∀ z : ℂ, orderOf z = d i → aeval (z ^ 5) (P i) = 0 := by
  choose! p P hp hc hP hz using fun i hi => exists_filter_coprime_five (hd i hi) (h i hi)
  refine ⟨∏ i ∈ s, p i, P, Finset.prod_pos (fun i hi => (hp i hi).pos),
    coprime_five_prod hc, ?_, hz⟩
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl hP

/-- A family of filters has its prescribed value on the whole fifth grid. -/
theorem prod_aeval_at_fifth_power {ι : Type*} {s : Finset ι} (P : ι → ℤ[X]) {z : ι → ℂ}
    (hz : ∀ i ∈ s, z i ^ 5 = 1) :
    (∏ i ∈ s, aeval (z i ^ 5) (P i)) = ((∏ i ∈ s, (P i).eval 1 : ℤ) : ℂ) := by
  rw [Int.cast_prod]
  exact Finset.prod_congr rfl fun i hi => aeval_at_fifth_power (hz i hi) (P i)

/-! ## The second family of filters -/

/-- A prime power order other than two is assumed to be divisible by five. -/
theorem exists_second_filter {d : ℕ} (hd : 1 < d)
    (h : IsPrimePow d → d = 2 ∨ 5 ∣ d) :
    ∃ (b : ℕ) (P : ℤ[X]), P.eval 1 = (2 : ℤ) ^ (if d = 2 then 1 else 0 : ℕ) * 5 ^ b ∧
      ∀ z : ℂ, orderOf z = d → aeval z P = 0 := by
  by_cases h2 : d = 2
  · subst d
    obtain ⟨P, hP, hz⟩ := exists_prime_filter (by norm_num : 0 < 2) Nat.prime_two (dvd_refl 2)
    exact ⟨0, P, by simp [hP], hz⟩
  by_cases hpow : IsPrimePow d
  · obtain ⟨P, hP, hz⟩ := exists_prime_filter (by omega : 0 < d)
      (by norm_num : Nat.Prime 5) ((h hpow).resolve_left h2)
    exact ⟨1, P, by simp [hP, h2], hz⟩
  obtain ⟨P, hP, hz⟩ := exists_unit_filter_of_not_isPrimePow hd hpow
  exact ⟨0, P, by simp [hP, h2], hz⟩

/-- Part II §2. At most one component may need the factor two. -/
theorem exists_second_filters {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 1 < d i)
    (h : ∀ i ∈ s, IsPrimePow (d i) → d i = 2 ∨ 5 ∣ d i)
    (h2 : (s.filter fun i => d i = 2).card ≤ 1) :
    ∃ (a b : ℕ) (P : ι → ℤ[X]), a ≤ 1 ∧
      (∏ i ∈ s, (P i).eval 1) = (2 : ℤ) ^ a * 5 ^ b ∧
      ∀ i ∈ s, ∀ z : ℂ, orderOf z = d i → aeval z (P i) = 0 := by
  choose! b P hP hz using fun i hi => exists_second_filter (hd i hi) (h i hi)
  refine ⟨∑ i ∈ s, if d i = 2 then 1 else 0, ∑ i ∈ s, b i, P, ?_, ?_, hz⟩
  · simpa only [Finset.sum_boole, Nat.cast_id] using h2
  · rw [Finset.prod_congr rfl hP, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]

/-- Supply the extra factor two when the exceptional point was absent. -/
theorem complete_second_denominator {z : ℂ} {a b : ℕ} (ha : a ≤ 1)
    (hz : IsIntegral ℤ (2 ^ a * 5 ^ b * z)) : IsIntegral ℤ (2 * 5 ^ b * z) := by
  interval_cases a
  · simpa [nsmul_eq_mul, mul_assoc] using hz.nsmul 2
  · simpa using hz

/-! ## Intersection of the two denominators -/

/-- A rational complex number integral over the integers is an integer. -/
theorem integer_of_isIntegral_of_nat_mul {z : ℂ} {M : ℕ} (hM : M ≠ 0)
    (hm : ∃ m : ℤ, (M : ℂ) * z = m) (hz : IsIntegral ℤ z) :
    ∃ n : ℤ, z = n := by
  obtain ⟨m, hm⟩ := hm
  have he : (((m : ℚ) / M : ℚ) : ℂ) = z := by
    push_cast
    apply (div_eq_iff (by exact_mod_cast hM : (M : ℂ) ≠ 0)).mpr
    rw [mul_comm, hm]
  have hq : IsIntegral ℤ ((m : ℚ) / M) := by
    apply (isIntegral_ratCast_iff (K := ℂ)).mp
    rwa [he]
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  refine ⟨n, ?_⟩
  rw [← he, ← hn]
  simp

/-- Part II, (3) and the second denominator imply (2). -/
theorem denominator_intersection {z : ℂ} {M b : ℕ} (hM : M.Coprime 5)
    (hm : ∃ m : ℤ, (M : ℂ) * z = m) (h5 : IsIntegral ℤ (2 * 5 ^ b * z)) :
    ∃ n : ℤ, 2 * z = n := by
  have hM0 : M ≠ 0 := by
    intro h
    subst M
    norm_num at hM
  obtain ⟨m, hm⟩ := hm
  have hm' : (M : ℂ) * (2 * z) = ((2 * m : ℤ) : ℂ) := by
    push_cast
    rw [← hm]
    ring
  apply integer_of_isIntegral_of_nat_mul hM0 ⟨2 * m, hm'⟩
  obtain ⟨a, c, hac⟩ := (hM.pow_right b).isCoprime
  have he := congrArg (fun n : ℤ => (n : ℂ)) hac
  push_cast at he
  have h1 : IsIntegral ℤ ((M : ℂ) * (2 * z)) := hm'.symm ▸ isIntegral_intCast (2 * m)
  have heq : 2 * z = (a : ℂ) * (M * (2 * z)) + (c : ℂ) * (2 * 5 ^ b * z) := by
    calc
      _ = ((a : ℂ) * M + (c : ℂ) * 5 ^ b) * (2 * z) := by rw [he, one_mul]
      _ = _ := by ring
  rw [heq]
  exact ((isIntegral_intCast a).mul h1).add ((isIntegral_intCast c).mul h5)

/-! ## Common exponent for the fifth-grid sum -/

theorem isIntegral_fifth_root {u : ℂ} (hu : u ^ 5 = 1) : IsIntegral ℤ u := by
  apply IsIntegral.of_pow (by norm_num : 0 < 5)
  rw [hu]
  exact isIntegral_one

theorem fifth_root_zpow {u : ℂ} (hu : u ^ 5 = 1) (k : ℤ) : (u ^ k) ^ 5 = 1 := by
  rw [← zpow_natCast, zpow_comm, zpow_natCast, hu, one_zpow]

theorem increase_exponent {z : ℂ} {b B : ℕ} (h : b ≤ B)
    (hz : IsIntegral ℤ (2 * 5 ^ b * z)) : IsIntegral ℤ (2 * 5 ^ B * z) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h5 : IsIntegral ℤ (5 : ℂ) := by simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 5)
  rw [show 2 * 5 ^ (b + k) * z = 2 * 5 ^ b * z * 5 ^ k by rw [pow_add]; ring]
  exact hz.mul (h5.pow k)

/-- The exponent is uniform in the phases, hence also in the evaluation site. -/
theorem second_denominator {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (hc : ∀ t ∈ s, ∃ b : ℕ, IsIntegral ℤ (2 * 5 ^ b * c t)) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ χ : ι → ℂ, (∀ t ∈ s, χ t ^ 5 = 1) →
      IsIntegral ℤ (2 * 5 ^ B * (∑ t ∈ s, c t * χ t)) := by
  choose! b hb using hc
  refine ⟨s.sup b + 1, Nat.succ_pos _, ?_⟩
  intro χ hχ
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro t ht
  rw [← mul_assoc]
  have hle : b t ≤ s.sup b + 1 := (Finset.le_sup (f := b) ht).trans (Nat.le_succ _)
  exact (increase_exponent hle (hb t ht)).mul (isIntegral_fifth_root (hχ t ht))

/-- Part II §2, allowing the distinguished frequency to have coefficient `1 / 10`. -/
theorem second_denominator_with_constant {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (t₀ : ι) (h0 : c t₀ = 1 / 10)
    (hc : ∀ t ∈ s, t ≠ t₀ → ∃ b : ℕ, IsIntegral ℤ (2 * 5 ^ b * c t)) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ χ : ι → ℂ, (∀ t ∈ s, χ t ^ 5 = 1) →
      IsIntegral ℤ (2 * 5 ^ B * (∑ t ∈ s, c t * χ t)) := by
  apply second_denominator
  intro t ht
  by_cases h : t = t₀
  · refine ⟨1, ?_⟩
    rw [h, h0, show (2 : ℂ) * 5 ^ 1 * (1 / 10) = 1 by norm_num]
    exact isIntegral_one
  · exact hc t ht h

/-- Half-integrality at a site from (3) and the separate coefficient bounds. -/
theorem half_integral_sum {ι : Type*} (s : Finset ι) (c χ : ι → ℂ)
    (t₀ : ι) (h0 : c t₀ = 1 / 10)
    (hc : ∀ t ∈ s, t ≠ t₀ → ∃ b : ℕ, IsIntegral ℤ (2 * 5 ^ b * c t))
    (hχ : ∀ t ∈ s, χ t ^ 5 = 1) {M : ℕ} (hM : M.Coprime 5)
    (hm : ∃ m : ℤ, (M : ℂ) * (∑ t ∈ s, c t * χ t) = m) :
    ∃ n : ℤ, 2 * (∑ t ∈ s, c t * χ t) = n := by
  obtain ⟨_, _, hB⟩ := second_denominator_with_constant s c t₀ h0 hc
  exact denominator_intersection hM hm (hB χ hχ)

end PlaneGap.Filters
