-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

/-!
# An upper bound for the edge lengths of an approximating grid

Test the covering property at zero and at distance 6(R+1) along an edge.
In the error between the resulting node difference and this displacement,
each summand is parallel to its corresponding edge. Near orthogonality
controls each summand by twice the norm of the error.
-/

@[expose] public section
noncomputable section
namespace PlaneGap.Lengths

open scoped InnerProductSpace

/- Project onto a summand of maximal norm. The four possible losses in
   this projection together cost at most 4/10 of its squared norm. -/
private theorem term_bound (v : Fin 4 → E)
    (hv : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ 1 / 10 * ‖v i‖ * ‖v j‖) (i : Fin 4) :
    ‖v i‖ ≤ 2 * ‖∑ j, v j‖ := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun j => ‖v j‖
  have hterm (j : Fin 4) :
      (if j = p then ‖v p‖ ^ 2 else 0) - 1 / 10 * ‖v p‖ ^ 2 ≤ ⟪v p, v j⟫_ℝ := by
    by_cases hj : j = p
    · subst j
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      exact sub_le_self _ (by positivity)
    · rw [ite_eq_right hj, zero_sub]
      have hl := (abs_le.mp (hv p j (Ne.symm hj))).1
      have hm := mul_le_mul_of_nonneg_left (hp j)
        (show 0 ≤ 1 / 10 * ‖v p‖ by positivity)
      linarith only [hl, hm]
  have hlower : ‖v p‖ ^ 2 - 4 * (1 / 10 * ‖v p‖ ^ 2) ≤ ⟪v p, ∑ j, v j⟫_ℝ := by
    rw [inner_sum]
    simpa [Finset.sum_sub_distrib, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j)
  apply (hp i).trans
  rcases (norm_nonneg (v p)).eq_or_lt with hz | hpos
  · rw [← hz]
    positivity
  · apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hlower, real_inner_le_norm (v p) (∑ j, v j), sq_nonneg ‖v p‖]

private theorem coeff_bound (G : Grid)
    (hang : ∀ i j, i ≠ j →
      |inner ℝ (G.edge i) (G.edge j)| ≤ 1 / 10 * ‖G.edge i‖ * ‖G.edge j‖)
    (a : Fin 4 → ℝ) (i : Fin 4) :
    ‖a i • G.edge i‖ ≤ 2 * ‖∑ j, a j • G.edge j‖ := by
  refine term_bound (fun j => a j • G.edge j) ?_ i
  intro p q hpq
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ |a p| * (|a q| * (1 / 10 * ‖G.edge p‖ * ‖G.edge q‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hang p q hpq) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/- Subtract the test displacement in the i-th coefficient before applying
   the bound, so the norm on the right is just the approximation error. -/
private theorem shifted_bound (G : Grid)
    (hang : ∀ i j, i ≠ j →
      |inner ℝ (G.edge i) (G.edge j)| ≤ 1 / 10 * ‖G.edge i‖ * ‖G.edge j‖)
    (k l : Index) (i : Fin 4) (r : ℝ) :
    ‖((k i - l i : ℤ) : ℝ) • G.edge i - r • G.edge i‖ ≤
      2 * ‖G.node k - G.node l - r • G.edge i‖ := by
  let a (j : Fin 4) : ℝ := (k j : ℝ) - (l j : ℝ) - (if j = i then r else 0)
  have hsum : ∑ j, a j • G.edge j = G.node k - G.node l - r • G.edge i := by
    simp [a, Grid.node, sub_smul, ite_smul, Finset.sum_sub_distrib]
  have h := coeff_bound G hang a i
  rw [hsum] at h
  simpa [a, sub_smul] using h

/-- A covering test in a fixed ball controls the grid edge lengths uniformly. -/
theorem upper_length_bound (R : ℝ) (hR : 0 < R) (X : Counts)
    (hcover : ∀ y : E, ∃ x : E, X x ≠ 0 ∧ dist x y ≤ R)
    (G : Grid)
    (hang : ∀ i j, i ≠ j →
      |inner ℝ (G.edge i) (G.edge j)| ≤ 1 / 10 * ‖G.edge i‖ * ‖G.edge j‖)
    (hfit : ∀ x, X x ≠ 0 → ‖x‖ ≤ 10 * (R + 1) → ∃ k, dist x (G.node k) ≤ 1) :
    ∀ i, ‖G.edge i‖ ≤ 100 * (R + 1) := by
  have near (y : E) (hy : ‖y‖ ≤ 6 * (R + 1)) : ∃ k, dist (G.node k) y ≤ R + 1 := by
    obtain ⟨x, hx, hxy⟩ := hcover y
    have hxn : ‖x‖ ≤ 10 * (R + 1) := by
      have ht := dist_triangle x y 0
      rw [dist_zero_right, dist_zero_right] at ht
      linarith
    obtain ⟨k, hk⟩ := hfit x hx hxn
    refine ⟨k, (dist_triangle (G.node k) x y).trans ?_⟩
    rw [dist_comm (G.node k) x]
    linarith
  obtain ⟨l, hl⟩ := near 0 (by rw [norm_zero]; positivity)
  rw [dist_zero_right] at hl
  intro i
  have hi : 0 < ‖G.edge i‖ := norm_pos_iff.mpr (G.independent.ne_zero i)
  let r : ℝ := 6 * (R + 1) / ‖G.edge i‖
  have hr : 0 < r := by unfold r; positivity
  have hy : ‖r • G.edge i‖ = 6 * (R + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact div_mul_cancel₀ _ hi.ne'
  obtain ⟨k, hk⟩ := near _ hy.le
  rw [dist_eq_norm] at hk
  have hdiff : ‖G.node k - G.node l - r • G.edge i‖ ≤ 2 * (R + 1) := by
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith only [hk, hl])
  let z : ℤ := k i - l i
  have herr : ‖(z : ℝ) • G.edge i - r • G.edge i‖ ≤ 4 * (R + 1) :=
    (shifted_bound G hang k l i r).trans (by linarith only [hdiff])
  have hsize := abs_le.mp ((abs_norm_sub_norm_le _ _).trans herr)
  rw [hy] at hsize
  -- The integer step in this direction is nonzero, and its length is at most 10(R+1).
  have hz : z ≠ 0 := by
    intro he
    have hlo := hsize.1
    rw [he, Int.cast_zero, zero_smul, norm_zero] at hlo
    linarith only [hR, hlo]
  have hone : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hlen : ‖G.edge i‖ ≤ ‖(z : ℝ) • G.edge i‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact le_mul_of_one_le_left hi.le hone
  linarith only [hR, hlen, hsize.2]

end PlaneGap.Lengths
