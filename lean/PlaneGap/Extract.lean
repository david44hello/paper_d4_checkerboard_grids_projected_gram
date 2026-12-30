-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Uniform
public import PlaneGap.Stability
public import PlaneGap.Compact

/-!
# Extraction and limits of approximating grids

The uniform bounds hold on a tail. Recentring the grids on this tail preserves
both the edge data and the set of nodes, so the two kinds of convergence can
be used separately for the grid parameters and the support points.
-/

@[expose] public section
noncomputable section
namespace PlaneGap.Extract

open Filter

/-- Extract a convergent subsequence after moving the bases to bounded nodes. -/
theorem extract (X : Counts) (hX : UnitGap X) (R : ℝ) (hR : 0 < R)
    (hcover : ∀ y : E, ∃ x : E, X x ≠ 0 ∧ dist x y ≤ R)
    (Y : ℕ → Counts) (hY : Uniform.Approaches Y X) (G : ℕ → Grid) (η : ℝ)
    (r ε δ : ℕ → ℝ)
    (hgood : ∀ᶠ n in atTop, 10 * (R + 1) + 1 ≤ r n ∧ ε n ≤ 1 / 2 ∧ δ n ≤ 1 / 10 ∧
      Admissible η (δ n) (G n) ∧ Fits (Y n) 0 (r n) (ε n) (G n)) :
    ∃ (σ : ℕ → ℕ) (F : ℕ → Grid) (G₀ : Grid), StrictMono σ ∧
      (∀ n, (F n).edge = (G (σ n)).edge) ∧
      (∀ n, Set.range (F n).node = Set.range (G (σ n)).node) ∧
      Tendsto (fun n => (F n).edge) atTop (nhds G₀.edge) ∧
      Tendsto (fun n => (F n).base) atTop (nhds G₀.base) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Uniform.bounds X hX R hR hcover Y hY G η r ε δ hgood)
  let τ (n : ℕ) := N + n
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_left h N
  have ht (n : ℕ) := hN (τ n) (Nat.le_add_right N n)
  obtain ⟨φ, F, G₀, hφ, hedge, hrange, he, hb⟩ :=
    Compact.exists_recentered_subseq (G ∘ τ) (100 * (R + 1)) 6
      (fun n => (ht n).1) (fun n => (ht n).2.1) (fun n => (ht n).2.2)
  exact ⟨τ ∘ φ, F, G₀, hτ.comp hφ, hedge, hrange, he, hb⟩

/- One extra unit of radius suffices to fit the approximating points, even
   when the limiting point lies on the boundary of a fixed window. -/
private theorem approx_nodes {X : Counts} {Y : ℕ → Counts} {G F : ℕ → Grid}
    {σ : ℕ → ℕ} {r ε : ℕ → ℝ} {x : E}
    (hY : Uniform.Approaches Y X)
    (hfit : ∀ᶠ n in atTop, Fits (Y n) 0 (r n) (ε n) (G n))
    (hσ : StrictMono σ) (hrange : ∀ n, Set.range (F n).node = Set.range (G (σ n)).node)
    (hx : X x ≠ 0) (hr : ∀ᶠ n in atTop, dist x 0 + 1 ≤ r n) :
    ∃ y : ℕ → E, Tendsto y atTop (nhds x) ∧
      ∀ᶠ n in atTop, ∃ k : Index, dist (y n) ((F n).node k) ≤ ε (σ n) := by
  obtain ⟨y, hy, hmem⟩ := hY x hx
  have hyball : ∀ᶠ n in atTop, dist (y n) 0 ≤ dist x 0 + 1 :=
    (hy.dist (tendsto_const_nhds (x := (0 : E)))).eventually_le_const (by linarith)
  have ht := hσ.tendsto_atTop
  refine ⟨y ∘ σ, hy.comp ht, ?_⟩
  filter_upwards [ht.eventually hfit, ht.eventually hmem, ht.eventually hyball,
    ht.eventually hr] with n hf hm hd hrad
  obtain ⟨k, hk⟩ := hf _ hm (hd.trans hrad)
  have hnode : (G (σ n)).node k ∈ Set.range (F n).node := by
    rw [hrange n]
    exact ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := hnode
  refine ⟨j, ?_⟩
  rw [hj]
  exact hk

/-- Expanding windows and vanishing errors yield a rectangular supporting grid.
Any uniform clearance from the listed shapes persists in the limit. -/
theorem limit (X : Counts) (R : ℝ) (Y : ℕ → Counts) (hY : Uniform.Approaches Y X)
    (G : ℕ → Grid) (η : ℝ) (r ε δ : ℕ → ℝ)
    (hgood : ∀ᶠ n in atTop, 10 * (R + 1) + 1 ≤ r n ∧ ε n ≤ 1 / 2 ∧ δ n ≤ 1 / 10 ∧
      Admissible η (δ n) (G n) ∧ Fits (Y n) 0 (r n) (ε n) (G n))
    (σ : ℕ → ℕ) (F : ℕ → Grid) (G₀ : Grid) (hσ : StrictMono σ)
    (hedge : ∀ n, (F n).edge = (G (σ n)).edge)
    (hrange : ∀ n, Set.range (F n).node = Set.range (G (σ n)).node)
    (he : Tendsto (fun n => (F n).edge) atTop (nhds G₀.edge))
    (hb : Tendsto (fun n => (F n).base) atTop (nhds G₀.base))
    (hr : Tendsto r atTop atTop) (hε : Tendsto ε atTop (nhds 0))
    (hδ : Tendsto δ atTop (nhds 0)) :
    Rect G₀ ∧ G₀.density ≤ 66 / 13 ∧ η ≤ |G₀.density - 24 / 5| ∧ Supports X G₀ ∧
      ((∀ n, Clear η (G n).w) → Clear η G₀.w) := by
  have ht := hσ.tendsto_atTop
  have he' : Tendsto (fun n => ((G ∘ σ) n).edge) atTop (nhds G₀.edge) :=
    he.congr' (Eventually.of_forall hedge)
  obtain ⟨hrect, hcap, hsep⟩ := Stability.admissible_limit_of_eventually he' (hδ.comp ht)
    (ht.eventually (hgood.mono fun _ hn => hn.2.2.2.1))
  refine ⟨hrect, hcap, hsep, ?_, fun hc => Stability.clear_limit he' (fun n => hc (σ n))⟩
  apply Stability.supports_limit he hb (hε.comp ht)
  intro x hx
  exact approx_nodes (σ := σ) (ε := ε) (r := r) hY
    (hgood.mono fun _ hn => hn.2.2.2.2) hσ hrange hx
    (hr.eventually (eventually_ge_atTop (dist x 0 + 1)))

/- With a fixed tolerance the angle bound remains an inequality. -/
private theorem admissible_fixed {G : ℕ → Grid} {G₀ : Grid} {η δ₀ : ℝ}
    (he : Tendsto (fun n => (G n).edge) atTop (nhds G₀.edge))
    (h : ∀ᶠ n in atTop, Admissible η δ₀ (G n)) :
    Admissible η δ₀ G₀ := by
  have hd := Stability.tendsto_density he
  have hw := tendsto_pi_nhds.mp (Stability.tendsto_w he)
  have hedge := tendsto_pi_nhds.mp he
  refine ⟨?_, le_of_tendsto hd (h.mono fun _ hn => hn.2.1),
    ge_of_tendsto (hd.sub_const (24 / 5)).abs (h.mono fun _ hn => hn.2.2.1), ?_⟩
  · intro i j hij
    exact le_of_tendsto_of_tendsto (hw i) (hw j) (h.mono fun _ hn => hn.1 hij)
  · intro i j hij
    have hl : Tendsto (fun n => |inner ℝ ((G n).edge i) ((G n).edge j)|) atTop
        (nhds |inner ℝ (G₀.edge i) (G₀.edge j)|) :=
      ((hedge i).inner (hedge j)).abs
    exact le_of_tendsto_of_tendsto hl (((hedge i).norm.const_mul δ₀).mul (hedge j).norm)
      (h.mono fun _ hn => hn.2.2.2 i j hij)

/-- A fixed enlarged window gives a fit on the original closed window, with
the same admissibility tolerance. -/
theorem fixed_limit (X : Counts) (R : ℝ) (Y : ℕ → Counts) (hY : Uniform.Approaches Y X)
    (G : ℕ → Grid) (η r₀ ε₀ δ₀ : ℝ)
    (hgood : ∀ᶠ n in atTop, 10 * (R + 1) + 1 ≤ r₀ + 1 ∧ ε₀ / 2 ≤ 1 / 2 ∧
      δ₀ ≤ 1 / 10 ∧ Admissible η δ₀ (G n) ∧ Fits (Y n) 0 (r₀ + 1) (ε₀ / 2) (G n))
    (σ : ℕ → ℕ) (F : ℕ → Grid) (G₀ : Grid) (hσ : StrictMono σ)
    (hedge : ∀ n, (F n).edge = (G (σ n)).edge)
    (hrange : ∀ n, Set.range (F n).node = Set.range (G (σ n)).node)
    (he : Tendsto (fun n => (F n).edge) atTop (nhds G₀.edge))
    (hb : Tendsto (fun n => (F n).base) atTop (nhds G₀.base))
    (hε₀ : 0 ≤ ε₀) :
    Admissible η δ₀ G₀ ∧ Fits X 0 r₀ ε₀ G₀ := by
  have he' : Tendsto (fun n => ((G ∘ σ) n).edge) atTop (nhds G₀.edge) :=
    he.congr' (Eventually.of_forall hedge)
  refine ⟨admissible_fixed he' (hσ.tendsto_atTop.eventually
    (hgood.mono fun _ hn => hn.2.2.2.1)), ?_⟩
  apply Stability.fits_limit he hb (tendsto_const_nhds (x := ε₀))
  intro x hx hdist
  obtain ⟨y, hy, hnodes⟩ := approx_nodes (r := fun _ => r₀ + 1) (ε := fun _ => ε₀ / 2)
    hY (hgood.mono fun _ hn => hn.2.2.2.2) hσ hrange hx
    (Eventually.of_forall fun _ => add_le_add hdist le_rfl)
  refine ⟨y, hy, hnodes.mono ?_⟩
  rintro n ⟨k, hk⟩
  exact ⟨k, hk.trans (half_le_self hε₀)⟩

end PlaneGap.Extract
