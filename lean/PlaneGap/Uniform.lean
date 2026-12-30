-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Lengths

/-!
# Uniform grid bounds from approximation on a fixed window

Local finiteness lets us approximate all support points in the covering test
at once. Half a unit of error in each of the two approximations suffices.
-/

@[expose] public section
noncomputable section
namespace PlaneGap.Uniform

open Filter
open scoped Topology

/-- The approximating grids eventually have bounded edges, bounded density,
and a node at bounded distance from the origin. -/
theorem bounds (X : Counts) (hX : UnitGap X) (R : ℝ) (hR : 0 < R)
    (hcover : ∀ y : E, ∃ x : E, X x ≠ 0 ∧ dist x y ≤ R)
    (Y : ℕ → Counts) (hY : Approaches Y X) (G : ℕ → Grid) (η : ℝ)
    (r ε δ : ℕ → ℝ)
    (hgood : ∀ᶠ n in atTop, 10 * (R + 1) + 1 ≤ r n ∧ ε n ≤ 1 / 2 ∧ δ n ≤ 1 / 10 ∧
      Admissible η (δ n) (G n) ∧ Fits (Y n) 0 (r n) (ε n) (G n)) :
    ∀ᶠ n in atTop, (∀ i, ‖(G n).edge i‖ ≤ 100 * (R + 1)) ∧ (G n).density ≤ 6 ∧
      ∃ k, ‖(G n).node k‖ ≤ 100 * (R + 1) := by
  have hnear : ∀ᶠ n in atTop, ∀ x ∈ {x : E | X x ≠ 0 ∧ ‖x‖ ≤ 10 * (R + 1)},
      ∃ y : E, Y n y ≠ 0 ∧ dist y x < 1 / 2 := by
    apply (eventually_all_finite (hX.1 (10 * (R + 1)))).mpr
    intro x hx
    obtain ⟨y, hy, hmem⟩ := hY x hx.1
    filter_upwards [hmem, Metric.tendsto_nhds.mp hy (1 / 2) (by norm_num)] with n hn hd
    exact ⟨y n, hn, hd⟩
  filter_upwards [hnear, hgood] with n hn hg
  obtain ⟨hr, hε, hδ, hadm, hfit⟩ := hg
  have htest (x : E) (hx : X x ≠ 0) (hsize : ‖x‖ ≤ 10 * (R + 1)) :
      ∃ k, dist x ((G n).node k) ≤ 1 := by
    obtain ⟨y, hy, hd⟩ := hn x ⟨hx, hsize⟩
    have hyr : dist y 0 ≤ r n := by
      apply (dist_triangle y x 0).trans
      rw [dist_zero_right]
      linarith only [hd, hsize, hr]
    obtain ⟨k, hk⟩ := hfit y hy hyr
    refine ⟨k, (dist_triangle x y _).trans ?_⟩
    rw [dist_comm x y]
    linarith only [hd, hk, hε]
  refine ⟨Lengths.upper_length_bound R hR X hcover (G n) ?_ htest, ?_, ?_⟩
  · intro i j hij
    exact (hadm.2.2.2 i j hij).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
        (norm_nonneg _))
  · linarith only [hadm.2.1, hδ]
  · obtain ⟨x, hx, hxR⟩ := hcover 0
    rw [dist_zero_right] at hxR
    obtain ⟨k, hk⟩ := htest x hx (by linarith only [hxR, hR])
    refine ⟨k, ?_⟩
    have ht := dist_triangle ((G n).node k) x 0
    rw [dist_zero_right, dist_zero_right, dist_comm _ x] at ht
    linarith only [ht, hk, hxR, hR]

end PlaneGap.Uniform
