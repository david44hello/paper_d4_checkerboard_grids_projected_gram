-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.First
public import PlaneGap.Second
public import PlaneGap.Positive
public import PlaneGap.Primary
public import PlaneGap.Translate
public import PlaneGap.Projection
public import PlaneGap.Endgame

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

open Components

theorem PlaneGapOn.mono {g : Plane} {U V : Set (Space 2)}
    (h : PlaneGapOn g V) (huv : U ⊆ V) : PlaneGapOn g U :=
  fun φ hf => h φ ⟨hf.1,hf.2.1,hf.2.2.trans huv⟩

theorem hole_of_gap {g : Plane} {b : Bool} {U : Set (Space 2)}
    (hu : IsOpen U) (hw : W b ⊆ U) (hgap : PlaneGapOn g U) : Hole b (spectrum g) := by
  intro x y hspec hxy
  by_contra hn
  have hn' : !₂[x,y] ≠ (0 : Space 2) := by
    intro he
    exact hn ⟨congrArg (fun v : Space 2 => v 0) he, congrArg (fun v : Space 2 => v 1) he⟩
  obtain ⟨φ,hφ,hne⟩ := hspec (U \ {0}) (hu.sdiff isClosed_singleton)
    ⟨!₂[x,y], ⟨hw hxy, hn'⟩,rfl⟩
  have h0 : φ 0 = 0 := by
    by_contra hz
    exact (hφ.2.2 (subset_tsupport φ hz)).2 rfl
  apply hne
  rw [hgap.mono (sdiff_subset (t := {(0 : Space 2)})) φ hφ,h0,zero_div]

theorem Pairing.zero_mem {g : Plane} (P : Pairing g) (h0 : P.mass 0 = 1/10) :
    0 ∈ spectrum g := by
  by_contra hn
  have he : EqOn (atom 0) 0 (spectrum g) := by
    intro x hx
    have hne : (0 : Torus) ≠ x := by rintro rfl; contradiction
    simp [atom, hne]
  unfold Pairing.mass at h0
  rw [P.restrict _ _ he, map_zero] at h0
  norm_num at h0

private theorem shifted {S : Set Torus} {b : Bool} (ho : Orbit S) (hh : Hole b S)
    {t : Torus} (ht : Lines t) (hne : t ≠ 0) : ShiftBound S t := by
  intro p hp h5 x hx hprim
  by_cases he : x = t
  · exact Or.inl he
  have hh0 := sub_ne_zero.mpr he
  have hm : t + (x - t) ∈ S := by rwa [add_sub_cancel]
  have hs := Translate.spectral_shift ho hh ht hne hp h5 hprim hh0 hm
  exact Or.inr (by rw [← hs, add_sub_cancel])

theorem projection_line (coord : CoordinatesInput) {g : Plane} (hg : Binary g)
    {b : Bool} (ho : Orbit (spectrum g)) (hh : Hole b (spectrum g))
    {I : Finset (Set Torus)} (hc : Cover (spectrum g) I)
    (P : Pairing g) (h0 : P.mass 0 = 1 / 10) (hB : BumpFormula P) :
    ∃ (s : Finset Torus) (ε r : ℤ), (∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t) ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ k l, ¬ OnClass ε r k l → g k l = 0) ∧
      ∀ k l, OnClass ε r k l → proj s P.mass k l = 1/2 := by
  classical
  have h5 : RegularFive (spectrum g) :=
    ⟨Primary.lines_finite.subset fun _ h => Primary.spectral_primary ho hh h.1 h.2,
      fun _ h hp => (Primary.spectral_primary ho hh h hp).fifth⟩
  have hf : {x | x ∈ spectrum g ∧ Fifth x}.Finite :=
    h5.1.subset fun _ h => ⟨h.1,h.2.primary⟩
  let s := hf.toFinset
  have hs (t) : t ∈ s ↔ t ∈ spectrum g ∧ Fifth t := hf.mem_toFinset
  have hline (t) (ht : t ∈ s) : Lines t :=
    Primary.spectral_primary ho hh ((hs t).mp ht).1 ((hs t).mp ht).2.primary
  have hcoeff (t) (ht : t ∈ s) (hne : t ≠ 0) :
      ∃ a : ℕ, IsIntegral ℤ (2 * 5 ^ a * P.mass t) := by
    have hft := ((hs t).mp ht).2
    exact Second.bound g hg P t hft I hc fun _ ha =>
      second_data hc coord hft (shifted ho hh (hline t ht) hne) ha
  obtain ⟨M,hM,hm⟩ := First.bound hg P hc coord h5 s hs
  have hint (k l : ℤ) : ∃ m : ℤ, 2 * proj s P.mass k l = m :=
    Filters.half_integral_sum s P.mass (χ k l) 0 h0 hcoeff
      (fun t ht => Symbols.chi_fifth (hline t ht).fifth k l) hM (hm k l)
  have hpos := Positive.positive g hg P hB s hs (off_fifths_closed hc coord h5)
  obtain ⟨ε,r,hε,hoff,hon⟩ := Matrix.projection_bridge s P.mass g
    ((hs 0).mpr ⟨P.zero_mem h0,smul_zero _⟩) hline h0 hint
    (fun k l => (hpos k l).1) (fun k l => (hpos k l).2)
  exact ⟨s,ε,r,hs,hε,hoff,hon⟩

/-- Rigidity for either of the two closed test sets with a spectral margin. -/
theorem rigidity (spec : ArraySpectrumInput) (coord : CoordinatesInput)
    (mult : MultiplierInput) (modul : ModulationInput)
    (g : Plane) (hg : Binary g) (hgap : NearTest g) : Classified g := by
  obtain ⟨b,U,hu,hw,hgU⟩ := hgap
  obtain ⟨ho,I,hc⟩ := spec g hg
  have hh := hole_of_gap hu hw hgU
  have hw0 : (0 : Space 2) ∈ W b := by cases b <;> norm_num [W]
  obtain ⟨P,h0,hB⟩ := mult g hg ⟨I,hc⟩ U hu (hw hw0) hgU
  obtain ⟨s,ε,r,hs,hε,hoff,hon⟩ := projection_line coord hg ho hh hc P h0 hB
  have hinv := Endgame.invariance hε hg hoff modul
  let B := {x | Line ε x ∨ Line ε (x - star)}
  have hf : B.Finite := by
    have hf' : {t | Line ε t}.Finite := by
      rcases hε with rfl | rfl
      · exact Primary.lines_finite.subset fun _ ht => Or.inl ht
      · exact Primary.lines_finite.subset fun _ ht => Or.inr ht
    exact hf'.union (hf'.preimage (show Set.InjOn (fun t => t - star) _ from
      fun _ _ _ _ he => sub_left_injective he))
  have hsub : spectrum g ⊆ B := hc.dense coord hf.isClosed (fun _ ht ht' =>
    Quotient.spectral_parity hε ho hh hinv ht ht')
  exact Endgame.finish P s hs (hf.subset hsub) hε hg hoff hon (fun _ ht => hsub ht)

theorem disk_suffices (g : Plane) {q : ℝ} (hq : 2/25 < q)
    (h : PlaneGapOn g (Disk q)) : NearTest g := by
  let V := {x : Space 2 | x 0 ^ 2 + x 1 ^ 2 < min q (1/4)}
  refine ⟨false,V,isOpen_lt (by fun_prop) continuous_const,?_,h.mono ?_⟩
  · intro x hx
    change x 0 ^ 2 + x 1 ^ 2 ≤ 2/25 at hx
    exact lt_min (hx.trans_lt hq) (by linarith)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show x 0 ^ 2 + x 1 ^ 2 < min q (1/4) from hx)
    refine ⟨h₁,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;> constructor <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem sharpness (poisson : PlanarPoissonInput) :
    Binary endpoint ∧ PlaneGapOn endpoint (Disk (2/25)) ∧ ¬ Classified endpoint := by
  refine ⟨Quotient.endpoint_binary,?_,Quotient.endpoint_not_classified⟩
  have h := poisson 4 10 (by decide) (Disk (2/25)) (by
    norm_num
    simpa only [neg_mul] using Quotient.endpoint_disk)
  simpa [PlaneGapOn, endpoint] using h

end PlaneGap
