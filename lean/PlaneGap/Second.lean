-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions
public import PlaneGap.Filters
public import PlaneGap.Symbols

/-!
# The second denominator

Each adapted coset outside the exceptional pair can be removed at a cost
of a power of five. A single final factor separates the two exceptional
frequencies, independently of the number of cosets in the cover.
-/

@[expose] public section
noncomputable section

namespace PlaneGap.Second

open PlaneGap.Symbols Polynomial

private abbrev R : Subring ℂ := (integralClosure ℤ ℂ).toSubring

private theorem fifth_mem (z : ℂ) (hz : z ^ 5 = 1) : z ∈ R :=
  Filters.isIntegral_fifth_root hz

private theorem chi_zero (k l : ℤ) : χ k l 0 = 1 := by
  simp [χ, phase]

private theorem chi_star : χ 1 0 star = -1 := by
  simp only [χ, star, one_smul, zero_smul, add_zero, phase, AddCircle.toCircle_apply_mk]
  rw [show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem polynomial {d : ℕ} (hd : 1 < d) (h : IsPrimePow d → 5 ∣ d) :
    ∃ (b : ℕ) (Q : ℤ[X]), aeval (1 : ℂ) Q = 5 ^ b ∧
      ∀ z : ℂ, orderOf z = d → aeval z Q = 0 := by
  by_cases hp : IsPrimePow d
  · obtain ⟨Q, hQ, hzero⟩ := Filters.exists_prime_filter (by omega : 0 < d)
      (by norm_num : Nat.Prime 5) (h hp)
    refine ⟨1, Q, ?_, hzero⟩
    simpa [hQ] using Filters.aeval_at_fifth_power (z := 1) (by simp) Q
  · obtain ⟨Q, hQ, hzero⟩ := Filters.exists_unit_filter_of_not_isPrimePow hd hp
    refine ⟨0, Q, ?_, hzero⟩
    simpa [hQ] using Filters.aeval_at_fifth_power (z := 1) (by simp) Q

private def Adapted (t : Torus) (A : Set Torus) : Prop :=
  (∀ x ∈ A, x = t ∨ x = t + star) ∨
  ∃ (k l : ℤ) (d : ℕ), 1 < d ∧ (∀ x ∈ A, orderOf (χ k l (x - t)) = d) ∧
    (IsPrimePow d → 5 ∣ d)

private theorem one_component {t : Torus} (ht : Fifth t) {A : Set Torus} (ha : Adapted t A) :
    ∃ (b : ℕ) (f : Torus → ℂ), Trig R f ∧ f t = 5 ^ b ∧
      ∀ x ∈ A, x ≠ t → x ≠ t + star → f x = 0 := by
  rcases ha with h | ⟨k, l, d, hd, hord, hpow⟩
  · refine ⟨0, 1, Trig.one, by simp, ?_⟩
    intro x hx hxt hxs
    exact ((h x hx).elim hxt hxs).elim
  · obtain ⟨b, Q, hQ, hzero⟩ := polynomial hd hpow
    refine ⟨b, fun x => aeval (χ k l (x - t)) Q,
      (Trig.chi_sub fifth_mem ht k l).aeval Q, ?_, ?_⟩
    · simp only [sub_self, chi_zero, hQ]
    · exact fun x hx _ _ => hzero _ (hord x hx)

/-- Keep both exceptional points until all other components have been removed. -/
private theorem separate {t : Torus} (ht : Fifth t) (I : Finset (Set Torus))
    (haux : ∀ A ∈ I, Adapted t A) :
    ∃ (b : ℕ) (f : Torus → ℂ), Trig R f ∧ f t = 5 ^ b ∧
      ∀ A ∈ I, ∀ x ∈ A, x ≠ t → x ≠ t + star → f x = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, 1, Trig.one, by simp, by simp⟩
  | @insert A I _ ih =>
    obtain ⟨b, f, hf, hft, hkill⟩ := ih (fun B hB => haux B (Finset.mem_insert_of_mem hB))
    obtain ⟨c, q, hq, hqt, hA⟩ := one_component ht (haux A (Finset.mem_insert_self ..))
    refine ⟨c + b, q * f, hq.mul hf, ?_, ?_⟩
    · rw [Pi.mul_apply, hqt, hft, pow_add]
    · intro B hB x hx hxt hxs
      rw [Pi.mul_apply]
      rcases Finset.mem_insert.mp hB with rfl | hBI
      · rw [hA x hx hxt hxs, zero_mul]
      · rw [hkill B hBI x hx hxt hxs, mul_zero]

/-- Part II §2. The adapted cover gives a second denominator for a single mass. -/
theorem bound (g : Plane) (hg : Binary g) (P : Pairing g) (t : Torus) (ht : Fifth t)
    (I : Finset (Set Torus)) (cover : Cover (spectrum g) I)
    (haux : ∀ A ∈ I, (∀ x ∈ A, x = t ∨ x = t + star) ∨
      ∃ (k l : ℤ) (d : ℕ), 1 < d ∧ (∀ x ∈ A, orderOf (χ k l (x - t)) = d) ∧
        (IsPrimePow d → 5 ∣ d)) :
    ∃ b : ℕ, IsIntegral ℤ (2 * 5 ^ b * P.mass t) := by
  obtain ⟨b, f, hf, hft, hkill⟩ := separate ht I haux
  let F : Torus → ℂ := fun x => (1 + χ 1 0 (x - t)) * f x
  have hF : Trig R F := (Trig.one.add (Trig.chi_sub fifth_mem ht 1 0)).mul hf
  have heq : Set.EqOn F ((2 * 5 ^ b : ℂ) • atom t) (spectrum g) := by
    intro x hx
    by_cases h : t = x
    · subst x
      simp [F, hft, chi_zero, atom, one_add_one_eq_two]
    · simp only [F, Pi.smul_apply, atom, ite_eq_right h, smul_zero]
      by_cases hs : x = t + star
      · rw [hs, add_sub_cancel_left, chi_star, add_neg_cancel, zero_mul]
      · obtain ⟨A, hA, hxA⟩ := (cover.2 x).mp hx
        rw [hkill A hA x hxA (Ne.symm h) hs, mul_zero]
  have hL : ∀ k l : ℤ, P.L (χ k l) ∈ R := by
    intro k l
    rw [P.mode]
    rcases hg k l with h | h
    · rw [h]
      exact R.zero_mem
    · rw [h]
      exact R.one_mem
  have hint := hF.linearMap_mem P.L hL
  rw [P.restrict _ _ heq, map_smul, smul_eq_mul] at hint
  exact ⟨b, hint⟩

end PlaneGap.Second
