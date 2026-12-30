-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions
public import PlaneGap.Matrix

@[expose] public section
noncomputable section
namespace PlaneGap.Matrix

/-! The two frequency lines give an integer matrix in the coordinates
u = k + 2l and v = k - 2l modulo five. -/

private theorem phase_cast_val (x : UnitAddCircle) (hx : (5 : ℕ) • x = 0) (n : ℤ) :
    phase ((n : ZMod 5).val • x) = phase (n • x) := by
  rw [← natCast_zsmul, ZMod.val_intCast, Int.emod_def, sub_smul,
    mul_comm, mul_smul, natCast_zsmul, hx, smul_zero, sub_zero]

/-- Translating the five residues by one multiplies the sum by a phase
different from one, so the sum vanishes. -/
theorem sum_fifth_phase (x : UnitAddCircle) (hx : (5 : ℕ) • x = 0) (hne : x ≠ 0) :
    ∑ u : ZMod 5, phase (u.val • x) = 0 := by
  have hshift (u : ZMod 5) :
      phase ((u + 1).val • x) = phase (u.val • x) * phase x := by
    simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one,
      add_smul, natCast_zsmul, one_smul, phase, AddCircle.toCircle_add, Circle.coe_mul]
      using phase_cast_val x hx ((u.val : ℤ) + 1)
  have hsum : (∑ u : ZMod 5, phase (u.val • x)) * phase x =
      ∑ u : ZMod 5, phase (u.val • x) := by
    rw [Finset.sum_mul]
    simp_rw [← hshift]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun u : ZMod 5 => phase (u.val • x))
  by_contra hs
  have h : phase x = 1 := mul_left_cancel₀ hs (hsum.trans (mul_one _).symm)
  apply hne
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa [phase] using h

open scoped Classical in
private def uvChar (t : Torus) (u v : ZMod 5) : ℂ :=
  if Line 1 t then phase (u.val • t.1) else phase (v.val • t.1)

private theorem chi_eq_uvChar (t : Torus) (ht : Lines t) (k l : ℤ) :
    χ k l t = uvChar t ↑(k + 2 * l) ↑(k - 2 * l) := by
  have hline (ε : ℤ) (h : Line ε t) :
      χ k l t = phase (((k + 2 * ε * l : ℤ) : ZMod 5).val • t.1) := by
    rw [phase_cast_val t.1 h.1, χ, h.2, ← mul_smul, mul_comm l, ← add_smul]
  unfold uvChar
  split
  · rename_i h
    simpa only [mul_one] using hline 1 h
  · rename_i h
    simpa only [mul_neg_one, neg_mul, ← sub_eq_add_neg] using hline (-1) (ht.resolve_left h)

private theorem sum_uvChar (t : Torus) (ht : Lines t) (hne : t ≠ 0) :
    ∑ u, ∑ v, uvChar t u v = 0 := by
  have haux (ε : ℤ) (h : Line ε t) : (5 : ℕ) • t.1 = 0 ∧ t.1 ≠ 0 := by
    refine ⟨h.1, fun hz => hne (Prod.ext hz ?_)⟩
    rw [h.2, hz, smul_zero]
    rfl
  obtain ⟨h5, hx⟩ := ht.elim (haux 1) (haux (-1))
  by_cases h : Line 1 t
  · rw [Finset.sum_comm]
    simp [uvChar, h, sum_fifth_phase t.1 h5 hx]
  · simp [uvChar, h, sum_fifth_phase t.1 h5 hx]

private def uvProj (s : Finset Torus) (c : Torus → ℂ) (u v : ZMod 5) : ℂ :=
  ∑ t ∈ s, c t * uvChar t u v

private theorem proj_eq_uvProj (s : Finset Torus) (c : Torus → ℂ)
    (hlines : ∀ t ∈ s, Lines t) (k l : ℤ) :
    proj s c k l = uvProj s c ↑(k + 2 * l) ↑(k - 2 * l) := by
  unfold proj uvProj
  exact Finset.sum_congr rfl fun t ht => congrArg (c t * ·) (chi_eq_uvChar t (hlines t ht) k l)

private theorem uvProj_parallelogram (s : Finset Torus) (c : Torus → ℂ)
    (u v u' v' : ZMod 5) :
    uvProj s c u v + uvProj s c u' v' = uvProj s c u v' + uvProj s c u' v := by
  unfold uvProj
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold uvChar
  split <;> ring

private theorem uvProj_total (s : Finset Torus) (c : Torus → ℂ)
    (h0 : 0 ∈ s) (hlines : ∀ t ∈ s, Lines t) (hc : c 0 = 1 / 10) :
    ∑ u, ∑ v, uvProj s c u v = 5 / 2 := by
  unfold uvProj
  rw [Finset.sum_comm_cycle, Finset.sum_eq_single_of_mem 0 h0]
  · have hz (u v : ZMod 5) : uvChar 0 u v = 1 := by simp [uvChar, phase]
    norm_num [hz, hc, ZMod.card]
  · intro t ht hne
    simp_rw [← Finset.mul_sum]
    rw [sum_uvChar t (hlines t ht) hne, mul_zero]

private theorem uv_surjective (u v : ZMod 5) :
    ∃ k l : ℤ, ((k + 2 * l : ℤ) : ZMod 5) = u ∧ ((k - 2 * l : ℤ) : ZMod 5) = v := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  refine ⟨(3 * (u + v)).val, (4 * (u - v)).val, ?_, ?_⟩
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      ZMod.natCast_zmod_val]
    linear_combination (2 * u - v) * h5
  · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      ZMod.natCast_zmod_val]
    linear_combination (2 * v - u) * h5

/-- Twice the projection descends to a nonnegative integer matrix of mass five.
The two frequency lines supply its parallelogram identity. -/
theorem proj_matrix (s : Finset Torus) (c : Torus → ℂ)
    (h0 : 0 ∈ s) (hlines : ∀ t ∈ s, Lines t) (hc : c 0 = 1 / 10)
    (hint : ∀ k l : ℤ, ∃ m : ℤ, 2 * proj s c k l = m)
    (hnonneg : ∀ k l : ℤ, 0 ≤ (proj s c k l).re) :
    ∃ M : ZMod 5 → ZMod 5 → ℤ,
      (∀ k l : ℤ, 2 * proj s c k l = (M ↑(k + 2 * l) ↑(k - 2 * l) : ℂ)) ∧
      (∀ u v, 0 ≤ M u v) ∧ (∑ u, ∑ v, M u v) = 5 ∧
      ∀ u v u' v', M u v + M u' v' = M u v' + M u' v := by
  have hw (u v : ZMod 5) : ∃ m : ℤ, 2 * uvProj s c u v = m ∧ 0 ≤ m := by
    obtain ⟨k, l, hu, hv⟩ := uv_surjective u v
    rw [← hu, ← hv, ← proj_eq_uvProj s c hlines]
    obtain ⟨m, hm⟩ := hint k l
    refine ⟨m, hm, ?_⟩
    have hr : 0 ≤ (m : ℂ).re := by
      rw [← hm]
      simpa [Complex.mul_re] using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (hnonneg k l)
    simpa using hr
  choose M hM hMnn using hw
  refine ⟨M, ?_, hMnn, ?_, ?_⟩
  · intro k l
    rw [proj_eq_uvProj s c hlines, hM]
  · have ht : (∑ u, ∑ v, (M u v : ℂ)) = 5 := by
      simp_rw [← hM, ← Finset.mul_sum]
      rw [uvProj_total s c h0 hlines hc]
      norm_num
    exact_mod_cast ht
  · intro u v u' v'
    have hp : (M u v : ℂ) + M u' v' = (M u v' : ℂ) + M u' v := by
      simp_rw [← hM, ← mul_add]
      rw [uvProj_parallelogram s c u v u' v']
    exact_mod_cast hp

/-- The array is supported on one congruence class modulo five, and the
projection is exactly one half throughout that class. -/
theorem projection_bridge (s : Finset Torus) (c : Torus → ℂ) (g : Plane)
    (h0 : 0 ∈ s) (hlines : ∀ t ∈ s, Lines t) (hc : c 0 = 1 / 10)
    (hint : ∀ k l : ℤ, ∃ m : ℤ, 2 * proj s c k l = m)
    (hnonneg : ∀ k l : ℤ, 0 ≤ (proj s c k l).re)
    (hzero : ∀ k l : ℤ, proj s c k l = 0 → g k l = 0) :
    ∃ ε r : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ k l, ¬ OnClass ε r k l → g k l = 0) ∧
      ∀ k l, OnClass ε r k l → proj s c k l = 1 / 2 := by
  obtain ⟨M, hM, hMnn, htotal, hpara⟩ := proj_matrix s c h0 hlines hc hint hnonneg
  obtain ⟨ε, r, hε, hline⟩ := line_indicator M hMnn htotal hpara
  refine ⟨ε, r, hε, ?_, ?_⟩
  · intro k l h
    apply hzero k l
    unfold OnClass at h
    have heq := hM k l
    rw [hline, ite_eq_right h, Int.cast_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
  · intro k l h
    unfold OnClass at h
    have heq := hM k l
    rw [hline, ite_eq_left h, Int.cast_one] at heq
    linear_combination heq / 2

end PlaneGap.Matrix
