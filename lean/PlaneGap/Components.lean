-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions
public import PlaneGap.Symbols

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

theorem Line.fifth {ε : ℤ} {t : Torus} (h : Line ε t) : Fifth t := by
  unfold Fifth
  ext <;> simp [h.2, smul_comm (5 : ℕ) (2 * ε), h.1]

theorem Lines.fifth {t : Torus} (h : Lines t) : Fifth t :=
  h.elim Line.fifth Line.fifth

theorem Fifth.primary {t : Torus} (h : Fifth t) : PrimaryAt 5 t :=
  ⟨1, by rw [pow_one]; exact h⟩

theorem Fifth.torsion {t : Torus} (h : Fifth t) : Torsion t := ⟨5, by decide, h⟩

theorem Cover.sub {S : Set Torus} {I : Finset (Set Torus)} (h : Cover S I)
    {A : Set Torus} (ha : A ∈ I) : A ⊆ S := fun x hx => (h.2 x).mpr ⟨A, ha, hx⟩

theorem Cover.dense {S : Set Torus} {I : Finset (Set Torus)} (h : Cover S I)
    (coord : CoordinatesInput) {B : Set Torus} (hc : IsClosed B)
    (ht : ∀ x ∈ S, Torsion x → x ∈ B) : S ⊆ B := by
  intro x hx
  obtain ⟨A, ha, hxa⟩ := (h.2 x).mp hx
  exact closure_minimal (s := {y | y ∈ A ∧ Torsion y}) (fun y hy => ht y (h.sub ha hy.1) hy.2) hc
    ((coord A (h.1 A ha)).2.1 hxa)

namespace Components

variable {S : Set Torus} {I : Finset (Set Torus)} {A : Set Torus}

def RegularFive (S : Set Torus) : Prop :=
  {x | x ∈ S ∧ PrimaryAt 5 x}.Finite ∧ ∀ x ∈ S, PrimaryAt 5 x → Fifth x

def ShiftBound (S : Set Torus) (t : Torus) : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 5 → ∀ x ∈ S, PrimaryAt p (x - t) → x = t ∨ x = t + star

theorem first_data (h : Cover S I) (coord : CoordinatesInput) (h5 : RegularFive S)
    (ha : A ∈ I) :
    (∀ x ∈ A, Fifth x) ∨ ∃ (k l : ℤ) (d : ℕ), 0 < d ∧
      (∀ x ∈ A, orderOf (χ k l x) = d) ∧ ∀ b : ℕ, d ≠ 5 ^ b := by
  obtain ⟨k,l,d,hd,hord,hp⟩ := (coord A (h.1 A ha)).2.2 0 ⟨1, one_pos, smul_zero _⟩
  simp only [sub_zero] at hord hp
  by_cases he : ∃ b : ℕ, d = 5 ^ b
  · rcases hp 5 (by decide) he with hall | hinf
    · exact Or.inl fun x hx => h5.2 x (h.sub ha hx) (hall x hx)
    · exact False.elim (hinf (h5.1.subset fun x hx => ⟨h.sub ha hx.1, hx.2⟩))
  · exact Or.inr ⟨k,l,d,hd,hord,not_exists.mp he⟩

theorem second_data (h : Cover S I) (coord : CoordinatesInput)
    {t : Torus} (ht : Fifth t) (hs : ShiftBound S t) (ha : A ∈ I) :
    (∀ x ∈ A, x = t ∨ x = t+star) ∨ ∃ (k l : ℤ) (d : ℕ), 1 < d ∧
      (∀ x ∈ A, orderOf (χ k l (x - t)) = d) ∧ (IsPrimePow d → 5 ∣ d) := by
  obtain ⟨k,l,d,hd,hord,hp⟩ := (coord A (h.1 A ha)).2.2 t ht.torsion
  by_cases hsmall : ∀ x ∈ A, x = t ∨ x = t + star
  · exact Or.inl hsmall
  have exclude (p : ℕ) (hpr : p.Prime) (hp5 : p ≠ 5) (b : ℕ) (hb : d = p^b) : False := by
    rcases hp p hpr ⟨b,hb⟩ with hall | hinf
    · exact hsmall fun x hx => hs p hpr hp5 x (h.sub ha hx) (hall x hx)
    · apply hinf
      apply (Set.finite_singleton (t + star) |>.insert t).subset
      intro x hx
      exact hs p hpr hp5 x (h.sub ha hx.1) hx.2
  have hne : d ≠ 1 := fun he => exclude 2 (by decide) (by decide) 0 (by simpa)
  refine Or.inr ⟨k,l,d,by omega,hord,?_⟩
  intro hprime
  obtain ⟨p,b,hp',hb,rfl⟩ := (isPrimePow_nat_iff d).mp hprime
  by_cases he : p = 5
  · subst p
    exact dvd_pow_self 5 (by omega)
  · exact (exclude p hp' he b rfl).elim

theorem off_fifths_closed (h : Cover S I) (coord : CoordinatesInput) (h5 : RegularFive S) :
    IsClosed (S ∩ {x | ¬ Fifth x}) := by
  classical
  have eq : S ∩ {x | ¬ Fifth x} = ⋃ A ∈ I, A ∩ {x | ¬ Fifth x} := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, h.2 x]
    aesop
  rw [eq]
  apply Set.Finite.isClosed_biUnion I.finite_toSet
  intro A ha
  rcases first_data h coord h5 ha with ha5 | ⟨k,l,d,_,hord,hpow⟩
  · have he : A ∩ {x | ¬ Fifth x} = ∅ :=
      eq_empty_of_forall_notMem (fun x hx => hx.2 (ha5 x hx.1))
    rw [he]
    exact isClosed_empty
  · have hn : A ⊆ {x | ¬ Fifth x} := by
      intro x hx hfx
      have hχ := Symbols.chi_fifth hfx k l
      have hd : d ∣ 5 := by rw [← hord x hx]; exact orderOf_dvd_of_pow_eq_one hχ
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with hd | hd
      · exact hpow 0 hd
      · exact hpow 1 (by simpa using hd)
    rw [inter_eq_self_of_subset_left hn]
    exact (coord A (h.1 A ha)).1

end Components
end PlaneGap
