-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Poisson
public import PlaneGap.Square

@[expose] public section
noncomputable section
namespace PlaneGap.Examples
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

/-- No nonzero dual vector of the intended square class has squared
length below 1/10 after division of the coordinates by ten. -/
theorem short_dual (x y : ℤ) (h : (3*x+y)%10 = 0) (hs : x^2+y^2 < 10) : x=0 ∧ y=0 := by
  have ⟨k, hy⟩ : ∃ k : ℤ, y = 10 * k - 3 * x := ⟨(3 * x + y) / 10, by omega⟩
  have ⟨q, hq⟩ : ∃ q : ℤ, x ^ 2 + y ^ 2 = 10 * q :=
    ⟨x ^ 2 + 10 * k ^ 2 - 6 * k * x, by rw [hy]; ring⟩
  have hx_nn : 0 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hy_nn : 0 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have hx2 : x ^ 2 = 0 := by omega
  have hy2 : y ^ 2 = 0 := by omega
  exact ⟨sq_eq_zero_iff.mp hx2, sq_eq_zero_iff.mp hy2⟩

/-- A nonempty coset passing both closed tests, giving an unconditional
example to which the planar rigidity implication applies. -/
def squarePlane : Plane := fun k l => if (k - 3*l) % 10 = 0 then 1 else 0

theorem square_plane (b : Bool) :
    Binary squarePlane ∧ squarePlane 0 0 = 1 ∧ Classified squarePlane ∧
      ∃ U, IsOpen U ∧ W b ⊆ U ∧ PlaneGapOn squarePlane U := by
  refine ⟨?_, by norm_num [squarePlane], ?_, ?_⟩
  · intro k l
    unfold squarePlane
    split <;> simp
  · refine ⟨1,0,Or.inl rfl,?_⟩
    intro k l
    unfold squarePlane
    simp only [one_mul,sub_zero]
    split_ifs <;> first | rfl | omega
  let U := {x : Space 2 | x 0 ^ 2 + x 1 ^ 2 < 1/10}
  refine ⟨U,isOpen_lt (by fun_prop) continuous_const,?_,?_⟩
  · intro p hp
    change p 0 ^ 2 + p 1 ^ 2 < 1/10
    cases b <;> simp only [W,Set.mem_ofPred_eq,Bool.false_eq_true,↓reduceIte] at hp
    · linarith
    · linarith [hp.1]
  · have h := Poisson.planar 3 10 (by decide) U (by
      intro j a b hp
      norm_num at hp ⊢
      change ((j : ℝ) / 10 + a) ^ 2 + (-(3 * (j : ℝ)) / 10 + b) ^ 2 < 1/10 at hp
      have hs : (j + 10*a)^2 + (-3*j+10*b)^2 < 10 := by
        have hh : ((j:ℝ)+10*a)^2+(-3*j+10*b)^2 < 10 := by linarith
        exact_mod_cast hh
      obtain ⟨hx,hy⟩ := short_dual _ _ (by omega) hs
      have hr := congrArg (fun z : ℤ => (z : ℝ)) hx
      have hr' := congrArg (fun z : ℤ => (z : ℝ)) hy
      push_cast at hr hr'
      constructor <;> linarith)
    simpa [PlaneGapOn,squarePlane] using h

theorem square_coset {g : Plane} (h : Classified g) :
    ∃ ε r : ℤ, (ε = 1 ∨ ε = -1) ∧ (1 : ℤ)*3 + (-3*ε)*ε = 0 ∧
      (1 : ℤ)^2 + (-3*ε)^2 = 10 ∧ (3 : ℤ)^2 + ε^2 = 10 ∧
      |(1 : ℤ)*ε - 3*(-3*ε)| = 10 ∧
      ∀ k l, g k l = 1 ↔ ∃ u v : ℤ, k = u + 3*v ∧ l = ε*r - 3*ε*u + ε*v := by
  obtain ⟨ε,r,hε,hg⟩ := h
  obtain ⟨ha,hb,hc,hd,he⟩ := Square.lattice ε r hε
  refine ⟨ε,r,hε,ha,hb,hc,hd,?_⟩
  intro k l
  rw [hg,← he k l]
  split <;> simp_all

end PlaneGap.Examples
