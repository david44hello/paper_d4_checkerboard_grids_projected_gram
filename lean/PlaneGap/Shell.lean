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
namespace PlaneGap.Shell

private lemma checker_mem {x : E} (hx : checker x ≠ 0) :
    ∃ n : Index, integralPoint n = x ∧ Even (∑ i, n i) := by
  by_contra h
  exact hx (by simp [checker, h])

private lemma checker_one (n : Index) (hn : Even (∑ i, n i)) :
    checker (integralPoint n) = 1 := by
  unfold checker
  exact ite_eq_left ⟨n, rfl, hn⟩

private lemma integralPoint_injective : Function.Injective integralPoint := by
  intro m n h
  funext i
  have hi : (m i : ℝ) = (n i : ℝ) := congrArg (fun x : E => x i) h
  exact_mod_cast hi

private lemma integral_dist_sq (m n : Index) :
    dist (integralPoint m) (integralPoint n) ^ 2 =
      ((∑ i, (m - n) i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [integralPoint, Real.dist_eq]

-- Each integer square has the same parity as its base.
private lemma even_sum_sq (v : Index) (hv : Even (∑ i, v i)) :
    Even (∑ i, v i ^ 2) := by
  have h : Even ((∑ i, v i ^ 2) - ∑ i, v i) := by
    rw [← Finset.sum_sub_distrib, even_iff_two_dvd]
    refine Finset.dvd_sum fun i _ => ?_
    simpa only [mul_sub, mul_one, sq] using (Int.even_mul_pred_self (v i)).two_dvd
  simpa using h.add hv

private lemma separated {m n : Index} (hm : Even (∑ i, m i)) (hn : Even (∑ i, n i))
    (hne : integralPoint m ≠ integralPoint n) :
    2 ≤ dist (integralPoint m) (integralPoint n) ^ 2 := by
  have he : Even (∑ i, (m - n) i) := by
    simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using hm.sub hn
  have hp := pow_pos (dist_pos.mpr hne) 2
  rw [integral_dist_sq] at hp ⊢
  have hpos : (0 : ℤ) < ∑ i, (m - n) i ^ 2 := by exact_mod_cast hp
  exact_mod_cast Int.le_of_dvd hpos (even_sum_sq _ he).two_dvd

-- Four sign choices for each of the six pairs of coordinates.
private def root : Fin 24 → Index :=
  ![![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0],
    ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0],
    ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1],
    ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0],
    ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1],
    ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1]]

private lemma root_properties :
    ∀ i, Even (∑ k, root i k) ∧ ∑ k, root i k ^ 2 = 2 := by
  simp only [Fin.sum_univ_four, Int.even_iff]
  decide

private lemma root_injective : Function.Injective root := by
  unfold Function.Injective
  decide

/-- Each occupied point has multiplicity one, squared separation at least two,
and 24 distinct neighbors at squared distance two. -/
theorem shell (X : Counts) (h : IsChecker X) :
    ∀ x : E, X x ≠ 0 → X x = 1 ∧
      (∀ y, X y ≠ 0 → y ≠ x → 2 ≤ dist y x ^ 2) ∧
      ∃ f : Fin 24 → E, Function.Injective f ∧
        ∀ i, X (f i) ≠ 0 ∧ dist (f i) x ^ 2 = 2 := by
  obtain ⟨g, hg⟩ := h
  intro x hx
  obtain ⟨u, rfl⟩ := g.surjective x
  rw [hg] at hx ⊢
  obtain ⟨n, rfl, hn⟩ := checker_mem hx
  refine ⟨checker_one n hn, ?_, ?_⟩
  · intro y hy hyx
    obtain ⟨v, rfl⟩ := g.surjective y
    rw [hg] at hy
    obtain ⟨m, rfl, hm⟩ := checker_mem hy
    rw [g.dist_eq]
    exact separated hm hn (fun e => hyx (congrArg g e))
  · refine ⟨fun i => g (integralPoint (root i + n)), ?_, ?_⟩
    · intro i j hij
      exact root_injective (add_right_cancel (integralPoint_injective (g.injective hij)))
    · intro i
      obtain ⟨he, hsq⟩ := root_properties i
      have ha : Even (∑ k, (root i + n) k) := by
        simpa only [Pi.add_apply, Finset.sum_add_distrib] using he.add hn
      rw [hg, checker_one _ ha, g.dist_eq, integral_dist_sq, add_sub_cancel_right, hsq]
      simp

end PlaneGap.Shell
