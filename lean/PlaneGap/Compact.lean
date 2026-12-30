-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Compact

open Filter

private def recenter (G : Grid) (k : Index) : Grid :=
  { G with base := G.node k }

private theorem range_recenter (G : Grid) (k : Index) :
    Set.range (recenter G k).node = Set.range G.node := by
  have shift (m : Index) : (recenter G k).node m = G.node (k + m) := by
    simp only [recenter, Grid.node, Pi.add_apply, Int.cast_add, add_smul,
      Finset.sum_add_distrib, add_assoc]
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨k + m, (shift m).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m - k, by rw [shift, add_sub_cancel]⟩

private theorem independent_iff (v : Fin 4 → E) :
    LinearIndependent ℝ v ↔ (Matrix.of (fun i j => v i j)).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  let e := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
  exact (e.toLinearMap.linearIndependent_iff (v := v) (LinearMap.ker_eq_bot.mpr e.injective)).symm

private theorem independent_limit (G : ℕ → Grid) {D : ℝ} {v : Fin 4 → E}
    (hd : ∀ n, (G n).density ≤ D)
    (hv : Tendsto (fun n => (G n).edge) atTop (nhds v)) :
    LinearIndependent ℝ v := by
  have hc : Continuous (fun w : Fin 4 → E => Matrix.of (fun i j => w i j)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun w : Fin 4 → E => w i j)
    fun_prop
  -- The product bound remains closed even at a singular matrix.
  have bound : 1 ≤ D * |(Matrix.of (fun i j => v i j)).det| := by
    refine ge_of_tendsto' ((continuous_const.mul hc.matrix_det.abs).tendsto v |>.comp hv) ?_
    intro n
    have hne := (independent_iff _).mp (G n).independent
    exact (inv_le_iff_one_le_mul₀ (abs_pos.mpr hne)).mp (hd n)
  apply (independent_iff v).mpr
  intro hzero
  rw [hzero, abs_zero, mul_zero] at bound
  exact zero_lt_one.not_ge bound

/-- Bounded grids with bounded density and a bounded choice of nodes have a convergent
subsequence after moving each base to the chosen node. -/
theorem exists_recentered_subseq (G : ℕ → Grid) (M D : ℝ)
    (he : ∀ n i, ‖(G n).edge i‖ ≤ M)
    (hd : ∀ n, (G n).density ≤ D)
    (hb : ∀ n, ∃ k, ‖(G n).node k‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (F : ℕ → Grid) (G₀ : Grid), StrictMono σ ∧
      (∀ n, (F n).edge = (G (σ n)).edge) ∧
      (∀ n, Set.range (F n).node = Set.range (G (σ n)).node) ∧
      Tendsto (fun n => (F n).edge) atTop (nhds G₀.edge) ∧
      Tendsto (fun n => (F n).base) atTop (nhds G₀.base) := by
  choose k hk using hb
  let H (n : ℕ) := recenter (G n) (k n)
  let B := Metric.closedBall (0 : E) M
  have hB : IsCompact B := isCompact_closedBall _ _
  have hK : IsCompact {w : Fin 4 → E | ∀ i, w i ∈ B} :=
    isCompact_pi_infinite fun _ => hB
  have hmem (n : ℕ) : ((H n).edge, (H n).base) ∈ {w : Fin 4 → E | ∀ i, w i ∈ B} ×ˢ B :=
    ⟨fun i => mem_closedBall_zero_iff.mpr (he n i), mem_closedBall_zero_iff.mpr (hk n)⟩
  obtain ⟨⟨v, b⟩, _, σ, hσ, hlim⟩ := (hK.prod hB).tendsto_subseq hmem
  have hi : LinearIndependent ℝ v :=
    independent_limit (fun n => G (σ n)) (fun n => hd (σ n)) hlim.fst_nhds
  exact ⟨σ, H ∘ σ, ⟨b, v, hi⟩, hσ, fun _ => rfl,
    fun n => range_recenter (G (σ n)) (k (σ n)), hlim.fst_nhds, hlim.snd_nhds⟩

end PlaneGap.Compact
