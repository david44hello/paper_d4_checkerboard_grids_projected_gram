-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Identification

/-- Unit axes in physical space, expressed in the original grid edges. -/
private def axes (G : Grid) (ε : ℤ) : Fin 4 → E :=
  ![G.edge 0, G.edge 1,
    G.edge 2 + (2 * (ε : ℝ)) • G.edge 3,
    (2 : ℝ) • G.edge 2 - (ε : ℝ) • G.edge 3]

private theorem axes_orthonormal (G : Grid) (hr : Rect G) (hw : G.w = ![1,1,5,5])
    (ε : ℤ) (he : ε = 1 ∨ ε = -1) : Orthonormal ℝ (axes G ε) := by
  have gram (i j : Fin 4) : inner ℝ (G.edge i) (G.edge j) =
      if i = j then ((![1,1,5,5] : Weight) i)⁻¹ else 0 := by
    rw [← hw]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      simp [Grid.w]
    · rw [ite_eq_right hij, hr.2 i j hij]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [axes, -inner_self_eq_norm_sq_to_K, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, gram]
  all_goals rcases he with rfl | rfl <;> norm_num

/-- The inverse basis representation followed by translation to the residue's origin. -/
private theorem exists_isometry (G : Grid) (hr : Rect G) (hw : G.w = ![1,1,5,5])
    (ε r : ℤ) (he : ε = 1 ∨ ε = -1) :
    ∃ f : E ≃ᵢ E, ∀ i j u v : ℤ, f (integralPoint ![i,j,u,v]) =
      G.node ![i,j,u+2*v,ε*(r+2*u-v)] := by
  have hon := axes_orthonormal G hr hw ε he
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E := by simp [E, Space]
  let B := OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have hB : ⇑B = axes G ε := OrthonormalBasis.coe_mk _ _
  let t := G.node ![0,0,0,ε*r]
  refine ⟨B.repr.symm.toIsometryEquiv.trans (IsometryEquiv.addLeft t), ?_⟩
  intro i j u v
  change t + B.repr.symm (integralPoint ![i,j,u,v]) = _
  rw [← B.sum_repr_symm, hB]
  simp [t, Grid.node, Fin.sum_univ_four, integralPoint, axes]
  module

/-- On the congruence class, the integer sum s = u + v determines the inverse
coordinates u = 2s - k and v = k - s. -/
private theorem residue_iff (ε r : ℤ) (he : ε = 1 ∨ ε = -1) (i j k l : ℤ) :
    (3*k+ε*l-(r+5*(i+j)))%10 = 0 ↔
      ∃ u v : ℤ, u+2*v = k ∧ ε*(r+2*u-v) = l ∧ Even (i+j+u+v) := by
  have hε : ε * ε = 1 := by rcases he with rfl | rfl <;> norm_num
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h
    let s := i + j + 2*m
    refine ⟨2*s-k, k-s, by ring, ?_, i+j+m, ?_⟩
    · have hl : r + 2*(2*s-k) - (k-s) = ε*l := by unfold s; omega
      rw [hl, ← mul_assoc, hε, one_mul]
    · unfold s
      ring
  · rintro ⟨u, v, rfl, rfl, m, hm⟩
    rw [← mul_assoc ε ε, hε, one_mul]
    exact Int.emod_eq_zero_of_dvd ⟨m-(i+j), by omega⟩

/-- The matched planes of Part IV §2 are the image of the even-sum integer lattice. -/
theorem identify (X : Counts) (G : Grid) (hr : Rect G) (hs : Supports X G)
    (hw : G.w = ![1,1,5,5]) (ε r : ℤ) (he : ε = 1 ∨ ε = -1)
    (hf : ∀ i j k l : ℤ, X (G.node ![i,j,k,l]) =
      if (3*k+ε*l-(r+5*(i+j)))%10 = 0 then 1 else 0) : IsChecker X := by
  obtain ⟨f, hmap⟩ := exists_isometry G hr hw ε r he
  have tuple (n : Index) : ![n 0,n 1,n 2,n 3] = n := by
    funext i
    fin_cases i <;> rfl
  refine ⟨f, fun x => ?_⟩
  unfold checker
  split
  · rename_i hx
    obtain ⟨n, rfl, hn⟩ := hx
    rw [← tuple n, hmap, hf, ite_eq_left]
    rw [Fin.sum_univ_four] at hn
    exact (residue_iff ε r he _ _ _ _).mpr ⟨n 2, n 3, rfl, rfl, hn⟩
  · rename_i hx
    by_contra h
    obtain ⟨n, hn⟩ := hs _ h
    rw [← tuple n] at hn
    rw [← hn, hf] at h
    split at h
    · rename_i hres
      obtain ⟨u, v, hk, hl, hev⟩ := (residue_iff ε r he _ _ _ _).mp hres
      apply hx
      refine ⟨![n 0,n 1,u,v], f.injective ?_, ?_⟩
      · rw [hmap, hk, hl, hn]
      · rw [Fin.sum_univ_four]
        exact hev
    · exact h rfl

end PlaneGap.Identification
