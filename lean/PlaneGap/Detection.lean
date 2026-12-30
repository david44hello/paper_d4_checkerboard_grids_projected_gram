-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Openness
public import PlaneGap.RigidGrid
public import PlaneGap.Extract

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

private theorem same_window {X Y : Counts} {G : Grid} {p : E} {r ε : ℝ}
    (he : ∀ x, dist x p ≤ r → X x = Y x) (h : Fits X p r ε G) :
    Fits Y p r ε G := by
  intro x hx hxp
  exact h x (by rwa [he x hxp]) hxp

theorem passing_local (η ε δ : ℝ) {r : ℝ} (hr : 0 < r) : LocalEvent (Passing η r ε δ) := by
  refine ⟨fun _ h => (Openness.pass_open h η r ε δ).measurableSet,
    fun X p v => Openness.pass_translate X η r ε δ p v, r,hr,?_⟩
  rintro X Y p he ⟨G,ha,hf⟩
  exact ⟨G,ha,same_window he hf⟩

theorem marked_local (η ε δ : ℝ) {r : ℝ} (hr : 0 < r) : LocalEvent (Marked η r ε δ) := by
  refine ⟨fun _ h => (Openness.mark_open h η r ε δ).measurableSet,
    fun X p v => Openness.mark_translate X η r ε δ p v, r,hr,?_⟩
  rintro X Y p he ⟨G,ha,hf,hc⟩
  exact ⟨G,ha,same_window he hf,hc⟩

theorem margin (η r δ : ℝ) {ε : ℝ} (he : 0 < ε) :
    Margin (Passing η (r+3) (ε/4) δ) (Passing η (r+1) (ε/2) δ) (r+3) := by
  refine ⟨ε/4,by positivity,?_⟩
  rintro X Y p ⟨G,ha,hf⟩ hm
  refine ⟨G,ha,?_⟩
  intro y hy hyp
  obtain ⟨x,hx,hxp,hd⟩ := hm y hy (by linarith)
  obtain ⟨k,hk⟩ := hf x hx hxp
  exact ⟨k,(dist_triangle y x (G.node k)).trans (by linarith)⟩

theorem fits_checker {X : Counts} (hX : IsChecker X) {η δ : ℝ}
    (hη : η ≤ 1/5) (hδ : 0 < δ) :
    ∃ G, Admissible η δ G ∧ Supports X G := by
  obtain ⟨G,hr,hd,hs,_⟩ := RigidGrid.rigid_grid X hX
  refine ⟨G,⟨hr.1,by rw [hd]; linarith,by rw [hd]; norm_num; linarith,?_⟩,hs⟩
  intro i j hne
  rw [hr.2 i j hne,abs_zero]
  positivity

/-- In the internal test the extra unit of radius retains the boundary
sites of the exact test in the limit. In the converse direction a grid
containing the limiting checkerboard works for all nearby centers at once. -/
theorem detections {R η r ε δ : ℝ} (hR : 0 < R)
    (cov : ∀ X, UnitGap X → Covers R X)
    (hη : η ≤ 1/5) (hr : 10*(R+1) ≤ r)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (hx : Exact η r ε δ) : Detects (Passing η (r+1) (ε/2) δ) := by
  constructor
  · intro Y X hX hY hpass
    choose G ha hf using (show ∀ n, ∃ G, Admissible η δ G ∧ Fits (Y n) 0
        (r+1) (ε/2) G from hpass)
    have hg : ∀ᶠ n in atTop, 10*(R+1)+1 ≤ r+1 ∧ ε/2 ≤ 1/2 ∧ δ ≤ 1/10 ∧
        Admissible η δ (G n) ∧ Fits (Y n) 0 (r+1) (ε/2) (G n) :=
      Eventually.of_forall fun n => ⟨by linarith,by linarith,hd',ha n,hf n⟩
    obtain ⟨σ,F,H,hσ,hedge,hrange,hlim,hbase⟩ :=
      Extract.extract X hX R hR (cov X hX) Y hY G η
        (fun _ => r+1) (fun _ => ε/2) (fun _ => δ) hg
    obtain ⟨had,hfit⟩ := Extract.fixed_limit X R Y hY G η r ε δ hg σ F H hσ
      hedge hrange hlim hbase he.le
    exact (hx X hX).1 ⟨0,H,had,hfit⟩
  · intro Y X hX hY
    obtain ⟨G,ha,hs⟩ := fits_checker hX hη hd
    filter_upwards [hY (r+3) (ε/2) (by positivity)] with n hn
    intro p hp
    refine ⟨G,ha,?_⟩
    intro y hy hyp
    have hnorm : ‖y‖ ≤ r+3 := by
      have h := dist_triangle y p 0
      rw [dist_zero_right,dist_zero_right] at h
      linarith
    obtain ⟨x,hx,hdist⟩ := hn y hy hnorm
    obtain ⟨k,hk⟩ := hs x hx
    exact ⟨k,by rwa [hk]⟩

end PlaneGap
