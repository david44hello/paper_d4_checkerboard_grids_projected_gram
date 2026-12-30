-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Limit

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

private theorem exact_shrink {η r ε δ : ℝ} (he : 0 < ε) (h : Exact η r ε δ) :
    Exact η (r+3) (ε/4) δ := by
  intro X hu
  have hf (p : E) (G : Grid) (hfit : Fits X p (r+3) (ε/4) G) : Fits X p r ε G := by
    intro x hx hd
    obtain ⟨k,hk⟩ := hfit x hx (by linarith)
    exact ⟨k,by linarith⟩
  constructor
  · rintro ⟨p,G,ha,hg⟩
    exact (h X hu).1 ⟨p,G,ha,hf p G hg⟩
  · apply eq_empty_of_forall_notMem
    rintro p ⟨G,ha,hg,hm⟩
    have hp : p ∈ Marked η r ε δ X := ⟨G,ha,hf p G hg,hm⟩
    rw [(h X hu).2] at hp
    exact hp

theorem volume_scale {R η : ℝ} (hR : 0 < R) (cov : ∀ X, UnitGap X → Covers R X)
    (hη : 0 < η) (five : FiveConclusion) (prior : DensityInput) (vol : VolumeInput)
    (r ε δ : ℕ → ℝ) (hr : Tendsto r atTop atTop) (he : Tendsto ε atTop (nhds 0))
    (hd : Tendsto δ atTop (nhds 0)) (hr' : ∀ n, 0 < r n) (N : ℕ) :
    ∃ n ≥ N, VolumeBound (Marked η (r n) (ε n) (δ n)) := by
  by_contra hn
  push Not at hn
  let A : ℕ → Event := fun i => Marked η (r (N+i)) (ε (N+i)) (δ (N+i))
  obtain ⟨σ,Y,X,hσ,hX,hY,hm⟩ := vol A (fun _ => marked_local _ _ _ (hr' _))
    (fun i => hn (N+i) (by omega))
  let a : ℕ → ℕ := fun i => N + σ i
  have ht : Tendsto a atTop atTop := tendsto_atTop_mono
    (show ∀ i, σ i ≤ a i from fun i => Nat.le_add_left _ _) hσ.tendsto_atTop
  choose G ha hf hc using (show ∀ i, ∃ G, Admissible η (δ (a i)) G ∧
    Fits (Y i) 0 (r (a i)) (ε (a i)) G ∧ Clear η G.w from hm)
  exact (expanding hR cov hη five prior Y X hX hY G (r ∘ a) (ε ∘ a) (δ ∘ a)
    (hr.comp ht) (he.comp ht) (hd.comp ht) ha hf).2 (Eventually.of_forall hc)

theorem local_bounds (five : FiveConclusion) (prior : DensityInput) (compact : GapCompactInput)
    (volume : VolumeInput) (broad : BroadInput)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/5) : LocalConclusion η := by
  obtain ⟨R,hR,cov,seq⟩ := compact
  let r : ℕ → ℝ := fun n => n + 10*(R+1)
  let e : ℕ → ℝ := fun n => (n + 11 : ℝ)⁻¹
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_mono (show ∀ n : ℕ, (n : ℝ) ≤ r n by intro n; unfold r; linarith)
      tendsto_natCast_atTop_atTop
  have he : Tendsto e atTop (nhds 0) :=
    (tendsto_atTop_mono (show ∀ n : ℕ, (n : ℝ) ≤ n + 11 by simp)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exact hR cov seq hη five prior r e e hr he he)
  have hr' : Tendsto (fun n => r n + 3) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)) hr
  have he' : Tendsto (fun n => e n / 4) atTop (nhds 0) := by
    simpa using he.div_const 4
  obtain ⟨n,hn,hv⟩ := volume_scale hR cov hη five prior volume
    (fun n => r n + 3) (fun n => e n / 4) e hr' he' he (by intro n; unfold r; positivity) N
  have hl : 10*(R+1) ≤ r n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpos : 0 < r n := by unfold r; positivity
  have hep : 0 < e n := by unfold e; positivity
  have hsmall : e n ≤ 1/10 := by
    unfold e
    rw [one_div]
    apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hex := hN n hn
  have hdet := detections hR cov hη' hl hep (by linarith) hep hsmall hex
  obtain ⟨κ,t₀,hκ,ht,hcomp⟩ :=
    broad _ _ (r n + 3) (by linarith) (passing_local _ _ _ (by linarith))
      (passing_local _ _ _ (by linarith)) (margin _ _ _ hep) hdet
  obtain ⟨C,β,hC,hβ,hβ',hpen⟩ := hv
  exact ⟨r n + 3,e n/4,e n,κ,t₀,C,β,by linarith,by positivity,hep,hκ,ht,hC,hβ,hβ',
    exact_shrink hep hex,hpen,hcomp⟩

end PlaneGap
