-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Detection
public import PlaneGap.GridTheorem

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

/-- Every unit-gap limit of expanding fits is a checkerboard.
A subsequence of fits with the shape clearance is impossible. -/
theorem expanding {R η : ℝ} (hR : 0 < R) (cov : ∀ X, UnitGap X → Covers R X)
    (hη : 0 < η) (five : FiveConclusion) (prior : DensityInput)
    (Y : ℕ → Counts) (X : Counts) (hx : UnitGap X) (hy : Uniform.Approaches Y X)
    (G : ℕ → Grid) (r ε δ : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (he : Tendsto ε atTop (nhds 0))
    (hd : Tendsto δ atTop (nhds 0))
    (had : ∀ n, Admissible η (δ n) (G n))
    (hfit : ∀ n, Fits (Y n) 0 (r n) (ε n) (G n)) :
    IsChecker X ∧ ¬ (∀ᶠ n in atTop, Clear η (G n).w) := by
  have good : ∀ᶠ n in atTop,
      10*(R+1)+1 ≤ r n ∧ ε n ≤ 1/2 ∧ δ n ≤ 1/10 ∧
      Admissible η (δ n) (G n) ∧ Fits (Y n) 0 (r n) (ε n) (G n) := by
    filter_upwards [hr.eventually (eventually_ge_atTop (10*(R+1)+1)),
      he.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
      hd.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/10))] with n hr' he' hd'
    exact ⟨hr',he',hd',had n,hfit n⟩
  obtain ⟨σ,F,H,hσ,hedge,hrange,hlim,hbase⟩ :=
    Extract.extract X hx R hR (cov X hx) Y hy G η r ε δ good
  obtain ⟨hrect,hcap,haway,hs,_⟩ := Extract.limit X R Y hy G η r ε δ good
    σ F H hσ hedge hrange hlim hbase hr he hd
  have hne : H.density ≠ 24/5 := by
    intro h
    rw [h,sub_self,abs_zero] at haway
    exact hη.not_ge haway
  obtain ⟨hc,hw⟩ := through_ceiling five prior hx hrect hs hcap hne
  refine ⟨hc,?_⟩
  intro hm
  have hf : ∀ᶠ n in atTop, Clear η (F n).w := by
    filter_upwards [hσ.tendsto_atTop.eventually hm] with n hn
    have hw : (F n).w = (G (σ n)).w := by unfold Grid.w; rw [hedge n]
    rw [hw]
    exact hn
  have hbad := Stability.clear_limit_of_eventually hlim hf H.w hw
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hbad
  exact (sq_pos_of_pos hη).not_ge hbad

def GapSequences : Prop :=
  ∀ (Y : ℕ → Counts) (p : ℕ → E), (∀ n, UnitGap (Y n)) →
    ∃ (σ : ℕ → ℕ) (X : Counts), StrictMono σ ∧ UnitGap X ∧
      Uniform.Approaches (fun n x => Y (σ n) (x + p (σ n))) X ∧
      (IsChecker X → ∀ᶠ n in atTop, IsChecker (Y (σ n)))

private theorem bad_exact {η r ε δ : ℝ} (h : ¬ Exact η r ε δ) :
    ∃ (X : Counts) (p : E) (G : Grid), UnitGap X ∧ Admissible η δ G ∧
      Fits (fun x => X (x+p)) 0 r ε G ∧ (IsChecker X → Clear η G.w) := by
  unfold Exact at h
  push Not at h
  obtain ⟨X,hX,hn⟩ := h
  by_cases hc : IsChecker X
  · obtain ⟨p,hp⟩ := hn fun _ => hc
    have ht := (Openness.mark_translate X η r ε δ p (-p)).mp hp
    simp only [add_neg_cancel,sub_neg_eq_add] at ht
    obtain ⟨G,ha,hf,hm⟩ := ht
    exact ⟨X,p,G,hX,ha,hf,fun _ => hm⟩
  · have hp : (Passing η r ε δ X).Nonempty := by
      by_contra he
      obtain ⟨p,G,ha,hf,_⟩ := hn fun h' => (he h').elim
      exact he ⟨p,G,ha,hf⟩
    obtain ⟨p,hp⟩ := hp
    have ht := (Openness.pass_translate X η r ε δ p (-p)).mp hp
    simp only [add_neg_cancel,sub_neg_eq_add] at ht
    obtain ⟨G,ha,hf⟩ := ht
    exact ⟨X,p,G,hX,ha,hf,fun h' => (hc h').elim⟩

theorem eventually_exact {R η : ℝ} (hR : 0 < R) (cov : ∀ X, UnitGap X → Covers R X)
    (seq : GapSequences) (hη : 0 < η) (five : FiveConclusion) (prior : DensityInput)
    (r ε δ : ℕ → ℝ) (hr : Tendsto r atTop atTop) (he : Tendsto ε atTop (nhds 0))
    (hd : Tendsto δ atTop (nhds 0)) :
    ∀ᶠ n in atTop, Exact η (r n) (ε n) (δ n) := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose a ha hbad using hn
  choose Y p G hY haG hf hc using fun n => bad_exact (hbad n)
  obtain ⟨σ,X,hσ,hX,hy,hc'⟩ := seq Y p hY
  have htop : Tendsto (a ∘ σ) atTop atTop :=
    (tendsto_atTop_mono ha tendsto_id).comp hσ.tendsto_atTop
  obtain ⟨hcheck,hnm⟩ := expanding hR cov hη five prior _ X hX hy (G ∘ σ)
    (r ∘ a ∘ σ) (ε ∘ a ∘ σ) (δ ∘ a ∘ σ) (hr.comp htop) (he.comp htop) (hd.comp htop)
    (fun i => haG (σ i)) (fun i => hf (σ i))
  exact hnm ((hc' hcheck).mono fun i hi => hc (σ i) hi)

end PlaneGap
