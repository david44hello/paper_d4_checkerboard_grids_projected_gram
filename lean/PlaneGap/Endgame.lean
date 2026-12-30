-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions
public import PlaneGap.Matrix
public import PlaneGap.Quotient

/-!
# From a single residue class modulo five to the parity classification

On the occupied class all characters indexed by sites agree on the line.
On its translate by `star` their common value acquires a parity factor.
-/

@[expose] public section

noncomputable section

namespace PlaneGap.Endgame

open scoped Classical

/-- A character is constant as the site varies over the specified class. -/
theorem character_on_line {ε r k l : ℤ} {u : Torus}
    (hu : Line ε u) (hc : OnClass ε r k l) : χ k l u = χ r 0 u := by
  have h5 : (5 : ℤ) • u.1 = 0 := by rw [ofNat_zsmul, hu.1]
  obtain ⟨m, hm⟩ := Int.dvd_iff_emod_eq_zero.mpr hc
  have he : k + l * (2 * ε) = r + m * 5 := by linear_combination hm
  unfold χ
  rw [hu.2, ← mul_smul, ← add_smul, he, add_smul, mul_smul, h5, smul_zero, zero_smul]

/-- Translation by a line frequency is modulation by a single nonzero
scalar on the support of the array. This identity holds for any integer
orientation, so the sign hypothesis is only needed by the caller. -/
theorem invariance {g : Plane} {ε r : ℤ} (_hε : ε = 1 ∨ ε = -1)
    (hbinary : Binary g) (hoff : ∀ k l, ¬ OnClass ε r k l → g k l = 0)
    (hmod : ModulationInput) :
    ∀ t ∈ spectrum g, ∀ u, Line ε u → t + u ∈ spectrum g := by
  intro t ht u hu
  refine hmod g hbinary u (χ r 0 u) (Circle.coe_ne_zero _) ?_ t ht
  intro k l
  by_cases hc : OnClass ε r k l
  · rw [character_on_line hu hc]
  · rw [hoff k l hc, mul_zero, mul_zero]

private theorem character_add (k l : ℤ) (x y : Torus) :
    χ k l (x + y) = χ k l x * χ k l y := by
  have he : k • (x + y).1 + l • (x + y).2 =
      (k • x.1 + l • x.2) + (k • y.1 + l • y.2) := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add]
    abel
  unfold χ phase
  rw [he, AddCircle.toCircle_add, Circle.coe_mul]

theorem character_star (k l : ℤ) : χ k l star = (-1 : ℂ) ^ (k + l) := by
  change (AddCircle.toCircle (k • ((↑(1 / 2 : ℝ)) : UnitAddCircle) +
    l • ((↑(1 / 2 : ℝ)) : UnitAddCircle)) : ℂ) = _
  rw [← add_smul, AddCircle.toCircle_zsmul, Circle.coe_zpow, AddCircle.toCircle_apply_mk,
    show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem character_on_shift {ε r k l : ℤ} {t : Torus}
    (ht : Line ε (t - star)) (hc : OnClass ε r k l) :
    χ k l t = χ r 0 (t - star) * (-1 : ℂ) ^ (k + l) := by
  calc
    χ k l t = χ k l (t - star + star) := by rw [sub_add_cancel]
    _ = _ := by rw [character_add, character_on_line ht hc, character_star]

private theorem fifth_of_line {ε : ℤ} {t : Torus} (ht : Line ε t) : Fifth t := by
  change ((5 : ℕ) • t.1, (5 : ℕ) • t.2) = ((0 : UnitAddCircle), (0 : UnitAddCircle))
  rw [ht.2, smul_comm (5 : ℕ) (2 * ε), ht.1, smul_zero]

/-- Finite restriction of a function, expressed in the atom basis of the pairing. -/
private def expansion (s : Finset Torus) (f : Torus → ℂ) : Torus → ℂ :=
  ∑ t ∈ s, f t • atom t

private theorem expansion_apply (s : Finset Torus) (f : Torus → ℂ) (x : Torus) :
    expansion s f x = if x ∈ s then f x else 0 := by
  simp [expansion, Finset.sum_apply, atom]

private theorem pair_expansion {g : Plane} (P : Pairing g) (s : Finset Torus) (k l : ℤ) :
    P.L (expansion s (χ k l)) = proj s P.mass k l := by
  simp [expansion, proj, Pairing.mass, mul_comm]

/-- After removing the fifth-grid contribution, the remaining frequencies are
on the shifted line. Their contribution has one fixed coefficient on the class. -/
theorem parity_remainder {g : Plane} (P : Pairing g) (s : Finset Torus)
    (hs : ∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t) (hfinite : (spectrum g).Finite)
    {ε r : ℤ} (hspec : ∀ t ∈ spectrum g, Line ε t ∨ Line ε (t - star)) :
    ∃ b : ℂ, ∀ k l, OnClass ε r k l →
      g k l = proj s P.mass k l + b * (-1 : ℂ) ^ (k + l) := by
  let d := hfinite.toFinset \ s
  let f : Torus → ℂ := fun t => χ r 0 (t - star)
  refine ⟨P.L (expansion d f), ?_⟩
  intro k l hc
  have he := P.restrict (χ k l)
    (expansion s (χ k l) + ((-1 : ℂ) ^ (k + l)) • expansion d f)
  rw [← P.mode, he, map_add, map_smul, pair_expansion, smul_eq_mul, mul_comm _ (P.L _)]
  intro x hx
  have hd : x ∈ d ↔ x ∉ s := by simp [d, hx]
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expansion_apply, expansion_apply]
  by_cases hxs : x ∈ s
  · simp [hd, hxs]
  · have hshift := (hspec x hx).resolve_left fun hline =>
      hxs ((hs x).mpr ⟨hx, fifth_of_line hline⟩)
    simp only [ite_eq_right hxs, ite_eq_left (hd.mpr hxs), zero_add]
    rw [character_on_shift hshift hc, mul_comm]

/-- The on-class projection and the parity term determine a single class modulo ten. -/
theorem finish {g : Plane} (P : Pairing g) (s : Finset Torus)
    (hs : ∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t) (hfinite : (spectrum g).Finite)
    {ε r : ℤ} (hε : ε = 1 ∨ ε = -1) (hbinary : Binary g)
    (hoff : ∀ k l, ¬ OnClass ε r k l → g k l = 0)
    (hon : ∀ k l, OnClass ε r k l → proj s P.mass k l = 1 / 2)
    (hspec : ∀ t ∈ spectrum g, Line ε t ∨ Line ε (t - star)) : Classified g := by
  obtain ⟨b, hb⟩ := parity_remainder (r := r) P s hs hfinite hspec
  apply Matrix.parity_to_mod10 g ε r b hε hbinary hoff
  intro k l h
  rw [hb k l h, hon k l h]

end PlaneGap.Endgame
