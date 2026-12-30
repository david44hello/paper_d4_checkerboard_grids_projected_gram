-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Stability

open Filter Matrix
open scoped Topology

/-! Stability of grid parameters and fits under convergence of edges and offsets.
    The limit is itself a grid, so its edge matrix is nonsingular. -/

variable {G : ℕ → Grid} {G₀ : Grid} {δ ε : ℕ → ℝ} {η e : ℝ} {y : ℕ → E} {x : E}
  {X : Counts}

private def rows (A : Grid) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => A.edge i j

private theorem det_unit (A : Grid) : IsUnit (rows A).det := by
  let f := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  apply (rows A).isUnit_iff_isUnit_det.mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  exact A.independent.map' f.toLinearMap f.ker

private theorem tendsto_rows
    (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge)) :
    Tendsto (fun n => rows (G n)) atTop (𝓝 (rows G₀)) := by
  have hc : Continuous (fun v : Fin 4 → E => Matrix.of fun i j => v i j) :=
    continuous_matrix fun i j => (PiLp.continuous_apply 2 _ j).comp (continuous_apply i)
  exact (hc.tendsto G₀.edge).comp he

theorem tendsto_density
    (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge)) :
    Tendsto (fun n => (G n).density) atTop (𝓝 G₀.density) := by
  have hd : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det) :=
    continuous_id.matrix_det
  exact ((hd.tendsto _).comp (tendsto_rows he)).abs.inv₀ (abs_ne_zero.mpr (det_unit G₀).ne_zero)

theorem tendsto_w (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge)) :
    Tendsto (fun n => (G n).w) atTop (𝓝 G₀.w) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  exact ((tendsto_pi_nhds.mp he i).norm.pow 2).inv₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (G₀.independent.ne_zero i)))

theorem admissible_limit_of_eventually
    (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ n in atTop, Admissible η (δ n) (G n)) :
    Rect G₀ ∧ G₀.density ≤ 66 / 13 ∧ η ≤ |G₀.density - 24 / 5| := by
  have hd := tendsto_density he
  have hw := tendsto_pi_nhds.mp (tendsto_w he)
  have hedge := tendsto_pi_nhds.mp he
  have hcap : Tendsto (fun n => 66 / 13 + δ n) atTop (𝓝 (66 / 13)) := by
    simpa only [add_zero] using hδ.const_add (66 / 13)
  refine ⟨⟨?_, ?_⟩, le_of_tendsto_of_tendsto hd hcap (h.mono fun _ hn => hn.2.1),
    ge_of_tendsto (hd.sub_const (24 / 5)).abs (h.mono fun _ hn => hn.2.2.1)⟩
  · intro i j hij
    exact le_of_tendsto_of_tendsto (hw i) (hw j) (h.mono fun _ hn => hn.1 hij)
  · intro i j hij
    have hleft : Tendsto (fun n => |inner ℝ ((G n).edge i) ((G n).edge j)|) atTop
        (𝓝 |inner ℝ (G₀.edge i) (G₀.edge j)|) :=
      ((hedge i).inner (hedge j)).abs
    have hright : Tendsto (fun n => δ n * ‖(G n).edge i‖ * ‖(G n).edge j‖) atTop
        (𝓝 0) := by
      simpa only [zero_mul] using (hδ.mul (hedge i).norm).mul (hedge j).norm
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hleft hright
      (h.mono fun _ hn => hn.2.2.2 i j hij))

theorem admissible_limit (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ n, Admissible η (δ n) (G n)) :
    Rect G₀ ∧ G₀.density ≤ 66 / 13 ∧ η ≤ |G₀.density - 24 / 5| :=
  admissible_limit_of_eventually he hδ (Eventually.of_forall h)

theorem isClosed_clear (η : ℝ) : IsClosed {w : Weight | Clear η w} := by
  simp only [Clear, Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2

theorem clear_limit_of_eventually (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (h : ∀ᶠ n in atTop, Clear η (G n).w) : Clear η G₀.w :=
  (isClosed_clear η).mem_of_tendsto (tendsto_w he) h

theorem clear_limit (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (h : ∀ n, Clear η (G n).w) : Clear η G₀.w :=
  clear_limit_of_eventually he (Eventually.of_forall h)

private theorem tendsto_rows_inv (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge)) :
    Tendsto (fun n => (rows (G n))⁻¹) atTop (𝓝 (rows G₀)⁻¹) := by
  have hi : ContinuousAt Ring.inverse (rows G₀).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_unit G₀).ne_zero
  exact (continuousAt_matrix_inv _ hi).tendsto.comp (tendsto_rows he)

/-- Row coordinates relative to the offset of the grid. -/
private def coords (A : Grid) (z : E) : Fin 4 → ℝ :=
  WithLp.ofLp (z - A.base) ᵥ* (rows A)⁻¹

private theorem tendsto_coords (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base)) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => coords (G n) (y n)) atTop (𝓝 (coords G₀ x)) := by
  have hc : Continuous (fun p : E × Matrix (Fin 4) (Fin 4) ℝ => WithLp.ofLp p.1 ᵥ* p.2) :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_fst).matrix_vecMul continuous_snd
  exact (hc.tendsto _).comp ((hy.sub hb).prodMk_nhds (tendsto_rows_inv he))

private theorem node_sub_base (A : Grid) (k : Index) :
    WithLp.ofLp (A.node k - A.base) = (fun i => (k i : ℝ)) ᵥ* rows A := by
  rw [Grid.node, add_sub_cancel_left, Matrix.vecMul_eq_sum, WithLp.ofLp_sum]
  rfl

private theorem coords_node (A : Grid) (k : Index) :
    coords A (A.node k) = fun i => (k i : ℝ) := by
  rw [coords, node_sub_base, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (det_unit A),
    Matrix.vecMul_one]

private theorem node_eq_of_coords {A : Grid} {k : Index} {z : E}
    (h : coords A z = fun i => (k i : ℝ)) : A.node k = z := by
  suffices hsub : A.node k - A.base = z - A.base by
    simpa only [sub_add_cancel] using congrArg (· + A.base) hsub
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  change WithLp.ofLp (A.node k - A.base) = WithLp.ofLp (z - A.base)
  rw [node_sub_base, ← h, coords, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (det_unit A),
    Matrix.vecMul_one]

/-- A convergent sequence of grid nodes has an integral coordinate vector in the limit. -/
theorem node_limit (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base))
    (k : ℕ → Index) (hy : Tendsto (fun n => (G n).node (k n)) atTop (𝓝 x)) :
    ∃ j : Index, G₀.node j = x := by
  have hc := tendsto_pi_nhds.mp (tendsto_coords he hb hy)
  have hint (i : Fin 4) : ∃ a : ℤ, (a : ℝ) = coords G₀ x i := by
    apply Real.isClosed_range_intCast.mem_of_tendsto (hc i)
    exact Eventually.of_forall fun n => ⟨k n i, (congrFun (coords_node (G n) (k n)) i).symm⟩
  choose j hj using hint
  exact ⟨j, node_eq_of_coords (funext fun i => (hj i).symm)⟩

/-- Only the tail needs witnesses. The selected nodes are eventually bounded,
    and one convergent subsequence is enough to pass the closed distance bound. -/
theorem exists_node_limit (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base))
    (hy : Tendsto y atTop (𝓝 x)) (hε : Tendsto ε atTop (𝓝 e))
    (h : ∀ᶠ n in atTop, ∃ k : Index, dist (y n) ((G n).node k) ≤ ε n) :
    ∃ k : Index, dist x (G₀.node k) ≤ e := by
  let k (n : ℕ) : Index := Classical.epsilon fun j => dist (y n) ((G n).node j) ≤ ε n
  let z (n : ℕ) := (G n).node (k n)
  have hd : ∀ᶠ n in atTop, dist (y n) (z n) ≤ ε n :=
    h.mono fun _ hn => Classical.epsilon_spec hn
  have hsum : Tendsto (fun n => dist x (y n) + ε n) atTop (𝓝 e) := by
    simpa only [dist_self, zero_add] using ((tendsto_const_nhds (x := x)).dist hy).add hε
  have hball : ∀ᶠ n in atTop, z n ∈ Metric.closedBall x (e + 1) := by
    filter_upwards [hd, hsum.eventually_le_const (show e < e + 1 by linarith)] with n hn hu
    rw [Metric.mem_closedBall, dist_comm]
    exact (dist_triangle x (y n) (z n)).trans ((add_le_add le_rfl hn).trans hu)
  obtain ⟨a, _, φ, hφ, hz⟩ := (isCompact_closedBall x (e + 1)).tendsto_subseq' hball.frequently
  have ht := hφ.tendsto_atTop
  obtain ⟨j, hj⟩ := node_limit (G := G ∘ φ) (he.comp ht) (hb.comp ht) (k ∘ φ) hz
  refine ⟨j, ?_⟩
  rw [hj]
  exact le_of_tendsto_of_tendsto ((hy.comp ht).dist hz) (hε.comp ht) (ht.eventually hd)

theorem exists_node_limit_of_forall (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base))
    (hy : Tendsto y atTop (𝓝 x)) (hε : Tendsto ε atTop (𝓝 e))
    (h : ∀ n, ∃ k : Index, dist (y n) ((G n).node k) ≤ ε n) :
    ∃ k : Index, dist x (G₀.node k) ≤ e :=
  exists_node_limit he hb hy hε (Eventually.of_forall h)

theorem supports_limit (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base)) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ x, X x ≠ 0 → ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, ∃ k : Index, dist (y n) ((G n).node k) ≤ ε n) :
    Supports X G₀ := by
  intro x hx
  obtain ⟨y, hy, hfit⟩ := h x hx
  obtain ⟨j, hj⟩ := exists_node_limit he hb hy hε hfit
  exact ⟨j, (dist_le_zero.mp hj).symm⟩

theorem fits_limit {p : E} {r : ℝ}
    (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base)) (hε : Tendsto ε atTop (𝓝 e))
    (h : ∀ x, X x ≠ 0 → dist x p ≤ r → ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, ∃ k : Index, dist (y n) ((G n).node k) ≤ ε n) :
    Fits X p r e G₀ := by
  intro x hx hxp
  obtain ⟨y, hy, hfit⟩ := h x hx hxp
  exact exists_node_limit he hb hy hε hfit

/-- At the boundary of the target ball the approximating points must eventually
    lie inside their respective fitting windows. The windows may vary with n. -/
theorem fits_limit_of_eventually {p : E} {r : ℝ} {Y : ℕ → Counts} {q : ℕ → E} {R : ℕ → ℝ}
    (he : Tendsto (fun n => (G n).edge) atTop (𝓝 G₀.edge))
    (hb : Tendsto (fun n => (G n).base) atTop (𝓝 G₀.base)) (hε : Tendsto ε atTop (𝓝 e))
    (hfit : ∀ᶠ n in atTop, Fits (Y n) (q n) (R n) (ε n) (G n))
    (h : ∀ x, X x ≠ 0 → dist x p ≤ r → ∃ y : ℕ → E, Tendsto y atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, Y n (y n) ≠ 0 ∧ dist (y n) (q n) ≤ R n) :
    Fits X p r e G₀ := by
  apply fits_limit he hb hε
  intro x hx hxp
  obtain ⟨y, hy, hin⟩ := h x hx hxp
  refine ⟨y, hy, ?_⟩
  filter_upwards [hin, hfit] with n hn hfn
  exact hfn (y n) hn.1 hn.2

end PlaneGap.Stability
end
