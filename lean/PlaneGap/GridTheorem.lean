-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.GridData
public import PlaneGap.HighMode
public import PlaneGap.Occurrence
public import PlaneGap.PlaneTheorem
public import PlaneGap.Modulation

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

theorem doubled_slice (slice : SliceInput) (lift : LiftInput)
    (half : ∀ z : UnitAddCircle, ‖z‖ ≤ 1/2) {X : Counts} {G : Grid}
    (h : SupportedFive X G) (b : Bounds G.w)
    (hclass : ∀ i j, Classified (tile X G i j)) :
    1 ≤ G.w 2 * (2/5) ^ 2 + G.w 3 * (1/5) ^ 2 := by
  obtain ⟨ε,hε,hne⟩ := HighMode.exists_coeff_ne_zero HighMode.primitive (hclass 0 0)
  obtain ⟨hcost,hpar,hdoubled⟩ := slice X G h b.hs
    (fun i j => (hclass i j).periodTen) ε hε
  have hmode := hpar fun t ht ht' => forced_half lift half b ht' (hcost t ht ht')
  have hzero : mode X G ε 1 0 0 ≠ 0 := hne
  refine hdoubled ⟨mode X G ε 1 0 0 ^ 2,pow_ne_zero _ hzero,?_⟩
  intro i j
  have h1 : mode X G ε 1 i j ≠ 0 := by
    rw [hmode i j]
    exact mul_ne_zero hzero (zpow_ne_zero _ (by norm_num))
  have hh : mode X G ε 2 i j = mode X G ε 1 i j ^ 2 :=
    HighMode.coeff_two_eq_sq HighMode.primitive (hclass i j) hε h1
  have hs : ((-1 : ℂ) ^ (i + j)) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    exact (show Even (i + j + (i + j)) from ⟨_, rfl⟩).neg_one_zpow
  rw [hh, hmode i j, mul_pow, hs, mul_one]

theorem through_ceiling (five : FiveConclusion) (prior : DensityInput)
    {X : Counts} {G : Grid} (hu : UnitGap X) (hr : Rect G) (hs : Supports X G)
    (hd : G.density ≤ 66/13) (hne : G.density ≠ 24/5) : IsChecker X ∧ G.w ∈ shapes := by
  rcases prior X G hu hr hs hd with he | he | ⟨hx,hw⟩
  · exact (hne he).elim
  · obtain ⟨hx,hw⟩ := five X G ⟨hu,hr,he,hs⟩
    exact ⟨hx,hw.imp_right Or.inl⟩
  · exact ⟨hx,Or.inr (Or.inr hw)⟩

end PlaneGap
