-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Occurrence

/-! Rectangular grids containing the literal checkerboard. Only the final
    `Realized` statements require the unit gap of the checkerboard. -/

private def edges (p q r t : ℝ) : Fin 4 → E :=
  ![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, p, q], !₂[0, 0, r, t]]

private theorem edges_det (p q r t : ℝ) :
    (Matrix.of (fun i j => edges p q r t i j)).det = p * t - q * r := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [edges]
  rw [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply]

private theorem edges_orthogonal {p q r t : ℝ} (ho : p * r + q * t = 0) :
    Pairwise fun i j => inner ℝ (edges p q r t i) (edges p q r t j) = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals norm_num [edges, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_four]
  · rw [mul_comm r, mul_comm t, ho]
  · exact ho

private theorem edges_weight {p q r t u v : ℝ}
    (hp : (p ^ 2 + q ^ 2)⁻¹ = u) (hr : (r ^ 2 + t ^ 2)⁻¹ = v) :
    (fun i => (‖edges p q r t i‖ ^ 2)⁻¹) = ![1, 1, u, v] := by
  funext i
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> norm_num [edges, Fin.sum_univ_four, hp, hr]

/-- The last two edges form a plane block. An integral lift in this block
    suffices for support because the first two edges are unchanged. -/
private theorem block_grid (p q r t : ℝ) {u v d : ℝ}
    (ho : p * r + q * t = 0) (hp : (p ^ 2 + q ^ 2)⁻¹ = u)
    (hr : (r ^ 2 + t ^ 2)⁻¹ = v) (hu : 1 ≤ u) (huv : u ≤ v)
    (hd : |p * t - q * r|⁻¹ = d)
    (lift : ∀ x y : ℤ, ∃ k l : ℤ, (k : ℝ) * p + (l : ℝ) * r = x ∧
      (k : ℝ) * q + (l : ℝ) * t = y) :
    ∃ G : Grid, Rect G ∧ G.density = d ∧ Supports checker G ∧ G.w = ![1, 1, u, v] := by
  have hm : Monotone (![1, 1, u, v] : Weight) := by
    apply Fin.monotone_iff_le_succ.2
    intro i
    fin_cases i
    · exact le_rfl
    · exact hu
    · exact huv
  have hw := edges_weight hp hr
  have hne (i : Fin 4) : edges p q r t i ≠ 0 := by
    intro hi
    have h1 : 1 ≤ (![1, 1, u, v] : Weight) i := hm (Fin.zero_le i)
    rw [← hw] at h1
    norm_num [hi] at h1
  have horth := edges_orthogonal ho
  let G : Grid := ⟨0, edges p q r t, linearIndependent_of_ne_zero_of_inner_eq_zero hne horth⟩
  have hw' : G.w = ![1, 1, u, v] := hw
  refine ⟨G, ⟨hw'.symm ▸ hm, fun _ _ hij => horth hij⟩, ?_, ?_, hw'⟩
  · change |(Matrix.of (fun i j => edges p q r t i j)).det|⁻¹ = d
    rw [edges_det, hd]
  · intro x hx
    unfold checker at hx
    split at hx
    · rename_i h
      obtain ⟨n, rfl, _⟩ := h
      obtain ⟨k, l, hk, hl⟩ := lift (n 2) (n 3)
      refine ⟨![n 0, n 1, k, l], ?_⟩
      ext i
      fin_cases i <;> simp [Grid.node, G, edges, Fin.sum_univ_four, integralPoint, hk, hl]
    · exact (hx rfl).elim

/-- The ordinary unit grid contains the checkerboard. -/
theorem unit_cubic :
    ∃ G : Grid, Rect G ∧ G.density = 1 ∧ Supports checker G ∧ G.w = ![1, 1, 1, 1] := by
  refine block_grid 1 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_ (fun x y => ⟨x, y, ?_, ?_⟩) <;> norm_num

/-- Subdivide the last coordinate of the unit grid into fifths. -/
theorem grid_11125 :
    ∃ G : Grid, Rect G ∧ G.density = 5 ∧ Supports checker G ∧ G.w = ![1, 1, 1, 25] := by
  refine block_grid 1 0 0 (1 / 5) ?_ ?_ ?_ ?_ ?_ ?_
    (fun x y => ⟨x, 5 * y, ?_, ?_⟩) <;> norm_num
  ring

/-- The last two edges are (1,2)/5 and (2,-1)/5 in the last plane. -/
theorem grid_1155 :
    ∃ G : Grid, Rect G ∧ G.density = 5 ∧ Supports checker G ∧ G.w = ![1, 1, 5, 5] := by
  refine block_grid (1 / 5) (2 / 5) (2 / 5) (-1 / 5) ?_ ?_ ?_ ?_ ?_ ?_
    (fun x y => ⟨x + 2 * y, 2 * x - y, ?_, ?_⟩) <;> norm_num <;> ring

theorem realized_11125 (hgap : UnitGap checker) : Realized ![1, 1, 1, 25] := by
  obtain ⟨G, hrect, hd, hs, hw⟩ := grid_11125
  exact ⟨checker, G, hgap, hrect, hd, hs, hw⟩

theorem realized_1155 (hgap : UnitGap checker) : Realized ![1, 1, 5, 5] := by
  obtain ⟨G, hrect, hd, hs, hw⟩ := grid_1155
  exact ⟨checker, G, hgap, hrect, hd, hs, hw⟩

end PlaneGap.Occurrence
end
