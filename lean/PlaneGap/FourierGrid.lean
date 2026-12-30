-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.SliceGeometry
public import PlaneGap.Matching

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

theorem derive_setup (occ : OccupationInput) (restriction : RestrictionInput) :
    GridSetupInput := by
  intro X G h hs
  obtain ⟨ha,hp,hc,hlo,hbin,_⟩ := occ X G h hs
  have hb := ha.trans (h.2.1.1 (show (0:Fin 4) ≤ 1 by decide))
  refine ⟨ha,hp,hc,hlo,fun i j => ⟨hbin i j,?_⟩⟩
  apply (restriction X G h hs).1 (gapEllipse G.w) (isOpen_lt (by fun_prop) continuous_const) _ i j
  intro p hp x y hx hy
  change G.w 2 * p 0 ^ 2 + G.w 3 * p 1 ^ 2 < 1 - (G.w 0 + G.w 1) / 4 at hp
  have hx2 : x^2 ≤ 1/4 := by nlinarith [sq_abs x,abs_nonneg x]
  have hy2 : y^2 ≤ 1/4 := by nlinarith [sq_abs y,abs_nonneg y]
  linarith only [hp, mul_le_mul_of_nonneg_left hx2 (by linarith : 0 ≤ G.w 0),
    mul_le_mul_of_nonneg_left hy2 (by linarith : 0 ≤ G.w 1)]

theorem mode_finite (X : Counts) (G : Grid) (ε m : ℤ)
    (hbin : ∀ i j, Binary (tile X G i j)) :
    (Set.range (fun n : ℤ × ℤ => mode X G ε m n.1 n.2)).Finite := by
  classical
  let lift : (Fin 10 → Fin 10 → Bool) → Plane := fun f k l =>
    if f (Fin.ofNat 10 k.toNat) (Fin.ofNat 10 l.toNat) then 1 else 0
  apply (Set.finite_range (fun f => HighMode.coeff rootTen ε m (lift f))).subset
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine ⟨fun k l => decide (tile X G i j k l = 1), ?_⟩
  unfold mode HighMode.coeff
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mem_range] at hk hl
  have he : lift (fun a b => decide (tile X G i j a b = 1)) k l = tile X G i j k l := by
    rcases hbin i j k l with hz | hz <;>
      simp [lift, Fin.ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,hz]
  rw [he]

theorem single_star {g : Plane} (P : Pairing g) (h : spectrum g ⊆ {star}) (i j : ℤ) :
    g i j = g 0 0 * (-1 : ℂ) ^ (i+j) := by
  have eq : EqOn (χ i j) (χ i j star • χ 0 0) (spectrum g) := by
    intro x hx
    rw [show x = star from h hx]
    simp [Symbols.chi_zero_zero]
  rw [← P.mode i j,P.restrict _ _ eq,map_smul,P.mode,smul_eq_mul,Endgame.character_star,mul_comm]

end PlaneGap
