-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions
public import PlaneGap.Ellipse

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

theorem Classified.periodTen {g : Plane} (h : Classified g) : PeriodTen g := by
  obtain ⟨ε,r,hs,he⟩ := h
  intro k l
  rw [he,he,he]
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;>
    split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega

structure Bounds (w : Weight) : Prop where
  ha : 1 ≤ w 0
  hab : w 0 ≤ w 1
  hbc : w 1 ≤ w 2
  hcs : w 2 ≤ w 3
  hs : w 3 ≤ 6
  prod : w 0 * w 1 * w 2 * w 3 = 25
  hc : 3 < w 2
  lo : 163 / 10 < w 2 * w 3
  hi : w 2 * w 3 ≤ 25

theorem setup (ci : GridSetupInput) {X : Counts} {G : Grid}
    (h : SupportedFive X G) (hs : G.w 3 ≤ 6) :
    Bounds G.w ∧ ∀ i j, Binary (tile X G i j) ∧ NearTest (tile X G i j) := by
  obtain ⟨ha,hprod,hc,hlo,hplane⟩ := ci X G h hs
  have hab := h.2.1.1 (show (0:Fin 4) ≤ 1 by decide)
  have hbc := h.2.1.1 (show (1:Fin 4) ≤ 2 by decide)
  have hcs := h.2.1.1 (show (2:Fin 4) ≤ 3 by decide)
  have hi : G.w 2 * G.w 3 ≤ 25 := by
    have hp : 1 ≤ G.w 0 * G.w 1 := one_le_mul_of_one_le_of_one_le ha (ha.trans hab)
    have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ G.w 2 * G.w 3 by linarith)
    linarith only [hmul,hprod]
  refine ⟨⟨ha,hab,hbc,hcs,hs,hprod,hc,hlo,hi⟩,?_⟩
  intro i j
  obtain ⟨hbin,hgap⟩ := hplane i j
  refine ⟨hbin,true,gapEllipse G.w,isOpen_lt (by fun_prop) continuous_const,?_,hgap⟩
  intro x hx
  change x 0 ^ 2 + x 1 ^ 2 ≤ 17/200 ∧ 9*x 0 ^ 2 + 15*x 1 ^ 2 ≤ 1 at hx
  exact Ellipse.w2_inclusion ha hab hbc hcs hs hprod hc hlo hi hx.1 hx.2

theorem forced_half (lift : LiftInput) (half : ∀ z : UnitAddCircle, ‖z‖ ≤ 1/2)
    {w : Weight} (b : Bounds w) {t : Torus} (ht : Torsion t)
    (hcost : SliceCost w t) : t = star := by
  obtain ⟨n,hn,he⟩ := ht
  have hn' : 0 < 10*n := by omega
  have hd : 10 ∣ 10*n := dvd_mul_right _ _
  have hz : (10*n) • t = 0 := by rw [mul_smul,he,smul_zero]
  have bad (a : ℕ) (ha : a.Coprime (10*n)) (ha1 : a % 10 = 1)
      (hxy : (‖a • t.1‖ ≤ 2/5 ∧ ‖a • t.2‖ ≤ 1/2) ∨
        (‖a • t.1‖ ≤ 1/2 ∧ ‖a • t.2‖ ≤ 2/5)) : False :=
    (Ellipse.first_slice_lt b.ha b.hab b.hbc b.hcs b.hs b.prod b.hc b.lo b.hi
      (norm_nonneg _) (norm_nonneg _) hxy).not_ge (hcost _ hn' hd hz a ha ha1)
  apply Prod.ext
  · by_contra hx
    obtain ⟨a,ha,h1,hsmall⟩ := lift t.1 _ hn' hd (congrArg Prod.fst hz) hx
    exact bad a ha h1 (.inl ⟨hsmall,half _⟩)
  · by_contra hy
    obtain ⟨a,ha,h1,hsmall⟩ := lift t.2 _ hn' hd (congrArg Prod.snd hz) hy
    exact bad a ha h1 (.inr ⟨half _,hsmall⟩)

end PlaneGap
