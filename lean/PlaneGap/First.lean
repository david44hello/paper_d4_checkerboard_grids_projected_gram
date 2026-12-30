-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Components
public import PlaneGap.Filters

@[expose] public section
noncomputable section
namespace PlaneGap.First
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

open Symbols Components

private abbrev Z : Subring ℂ := (Int.castRingHom ℂ).range

private theorem factor {S : Set Torus} {I : Finset (Set Torus)}
    (h : Cover S I) (coord : CoordinatesInput) (h5 : RegularFive S)
    (A : Set Torus) (ha : A ∈ I) :
    ∃ (p : ℕ) (f : Torus → ℂ), p.Coprime 5 ∧ Trig Z f ∧
      (∀ t, Fifth t → f t = p) ∧ ∀ t ∈ A, ¬ Fifth t → f t = 0 := by
  rcases first_data h coord h5 ha with hA | ⟨k,l,d,hd,ho,hpow⟩
  · exact ⟨1,1,by decide,Trig.one,by simp,fun t ht hn => (hn (hA t ht)).elim⟩
  obtain ⟨p,P,_,hc,h1,h0⟩ := Filters.exists_filter_coprime_five hd hpow
  refine ⟨p,_,hc,((Trig.chi (R := Z) k l).pow 5).aeval P,?_,?_⟩
  · intro t ht
    simp only [Pi.pow_apply, Filters.aeval_at_fifth_power (chi_fifth ht k l), h1,
      Int.cast_natCast]
  · exact fun t ht _ => h0 _ (ho t ht)

/-- An integer symbol annihilates the spectrum outside the fifth grid,
taking one common value prime to five on that grid. -/
private theorem multiplier {S : Set Torus} {I : Finset (Set Torus)}
    (h : Cover S I) (coord : CoordinatesInput) (h5 : RegularFive S) :
    ∃ (M : ℕ) (F : Torus → ℂ), M.Coprime 5 ∧ Trig Z F ∧
      (∀ t, Fifth t → F t = M) ∧ ∀ t ∈ S, ¬ Fifth t → F t = 0 := by
  classical
  choose! p f hp hf he hz using factor h coord h5
  refine ⟨∏ A ∈ I, p A, _, Filters.coprime_five_prod hp, Trig.prod_apply I f hf, ?_, ?_⟩
  · intro t ht
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun A ha => he A ha t ht
  · intro t ht hn
    obtain ⟨A,ha,htA⟩ := (h.2 t).mp ht
    exact Finset.prod_eq_zero ha (hz A ha t htA hn)

private theorem evaluate {g : Plane} (P : Pairing g) (s : Finset Torus)
    (hs : ∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t)
    {M : ℕ} {F : Torus → ℂ} (he : ∀ t, Fifth t → F t = M)
    (hz : ∀ t ∈ spectrum g, ¬ Fifth t → F t = 0) (k l : ℤ) :
    P.L (F * χ k l) = (M : ℂ) * proj s P.mass k l := by
  classical
  let a : Torus → ℂ := fun t => (M : ℂ) * χ k l t
  have eq : EqOn (F * χ k l) (∑ t ∈ s, a t • atom t) (spectrum g) := by
    intro x hx
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, atom,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hs, hx, true_and]
    by_cases hfx : Fifth x
    · simp [hfx, he x hfx, a]
    · simp [hfx, hz x hx hfx]
  rw [P.restrict _ _ eq, map_sum, proj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, smul_eq_mul]
  unfold a Pairing.mass
  ring

theorem bound {g : Plane} (hg : Binary g) (P : Pairing g)
    {I : Finset (Set Torus)} (h : Cover (spectrum g) I) (coord : CoordinatesInput)
    (h5 : RegularFive (spectrum g)) (s : Finset Torus)
    (hs : ∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t) :
    ∃ M : ℕ, M.Coprime 5 ∧ ∀ k l : ℤ, ∃ n : ℤ, (M : ℂ) * proj s P.mass k l = n := by
  obtain ⟨M,F,hM,hF,he,hz⟩ := multiplier h coord h5
  refine ⟨M,hM,?_⟩
  intro k l
  have hL (i j : ℤ) : P.L (χ i j) ∈ Z := by
    rw [P.mode]
    rcases hg i j with hz' | ho
    · exact hz'.symm ▸ Z.zero_mem
    · exact ho.symm ▸ Z.one_mem
  obtain ⟨n, hn⟩ := (hF.mul (Trig.chi k l)).linearMap_mem P.L hL
  exact ⟨n, (evaluate P s hs he hz k l).symm.trans hn.symm⟩

end PlaneGap.First
