-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Openness
open Filter
open scoped Topology

/-- Only finitely many occupied sites can enter the ball when the center moves
less than one unit. Those strictly outside at p stay outside near p. -/
private lemma nearby_sites {X : Counts} (hf : LocallyFiniteCounts X) (p : E) (r : ℝ) :
    ∀ᶠ q in 𝓝 p, ∀ x, X x ≠ 0 → dist x q ≤ r → dist x p ≤ r := by
  let B := {x | X x ≠ 0 ∧ ‖x‖ ≤ ‖p‖ + (r + 1)}
  have hB : B.Finite := hf _
  have h : ∀ᶠ q in 𝓝 p, ∀ x ∈ B, dist x q ≤ r → dist x p ≤ r := by
    refine (eventually_all_finite hB).2 ?_
    intro x _
    by_cases hx : dist x p ≤ r
    · exact Eventually.of_forall fun _ _ => hx
    · have hout : ∀ᶠ q in 𝓝 p, r < dist x q :=
        (isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds
          (lt_of_not_ge hx)
      exact hout.mono fun _ hq hxq => (hq.not_ge hxq).elim
  filter_upwards [Metric.ball_mem_nhds p zero_lt_one, h] with q hq h
  intro x hx hxq
  have hxp : dist x p ≤ r + 1 :=
    (dist_triangle x q p).trans (add_le_add hxq (Metric.mem_ball.mp hq).le)
  exact h x ⟨hx, norm_le_norm_add_const_of_dist_le hxp⟩ hxq

theorem pass_open {X : Counts} (hf : LocallyFiniteCounts X) (η r ε δ : ℝ) :
    IsOpen (Passing η r ε δ X) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro p ⟨G, hG, hfit⟩
  filter_upwards [nearby_sites hf p r] with q hq
  exact ⟨G, hG, fun x hx hxq => hfit x hx (hq x hx hxq)⟩

theorem mark_open {X : Counts} (hf : LocallyFiniteCounts X) (η r ε δ : ℝ) :
    IsOpen (Marked η r ε δ X) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro p ⟨G, hG, hfit, hclear⟩
  filter_upwards [nearby_sites hf p r] with q hq
  exact ⟨G, hG, fun x hx hxq => hfit x hx (hq x hx hxq), hclear⟩

/-- Translation changes only the base, preserving admissibility and clearance. -/
def translateGrid (G : Grid) (v : E) : Grid := { G with base := G.base + v }

theorem node_translate (G : Grid) (v : E) (n : Index) :
    (translateGrid G v).node n = G.node n + v := by
  exact add_right_comm _ _ _

theorem fits_translate (X : Counts) (p v : E) (r ε : ℝ) (G : Grid) :
    Fits X p r ε G ↔ Fits (fun x => X (x - v)) (p + v) r ε (translateGrid G v) := by
  constructor
  · intro h x hx hxp
    rw [← dist_sub_eq_dist_add_left] at hxp
    obtain ⟨n, hn⟩ := h (x - v) hx hxp
    exact ⟨n, by rwa [node_translate, ← dist_sub_eq_dist_add_left]⟩
  · intro h x hx hxp
    obtain ⟨n, hn⟩ := h (x + v) (by simpa only [add_sub_cancel_right]) (by rwa [dist_add_right])
    exact ⟨n, by rwa [node_translate, dist_add_right] at hn⟩

theorem pass_translate (X : Counts) (η r ε δ : ℝ) (p v : E) :
    p ∈ Passing η r ε δ X ↔ p + v ∈ Passing η r ε δ (fun x => X (x - v)) := by
  constructor
  · rintro ⟨G, hG, hfit⟩
    exact ⟨translateGrid G v, hG, (fits_translate X p v r ε G).mp hfit⟩
  · rintro ⟨G, hG, hfit⟩
    refine ⟨translateGrid G (-v), hG, ?_⟩
    apply (fits_translate X p v r ε _).mpr
    simpa [translateGrid] using hfit

theorem mark_translate (X : Counts) (η r ε δ : ℝ) (p v : E) :
    p ∈ Marked η r ε δ X ↔ p + v ∈ Marked η r ε δ (fun x => X (x - v)) := by
  constructor
  · rintro ⟨G, hG, hfit, hclear⟩
    exact ⟨translateGrid G v, hG, (fits_translate X p v r ε G).mp hfit, hclear⟩
  · rintro ⟨G, hG, hfit, hclear⟩
    refine ⟨translateGrid G (-v), hG, ?_, hclear⟩
    apply (fits_translate X p v r ε _).mpr
    simpa [translateGrid] using hfit

end PlaneGap.Openness
