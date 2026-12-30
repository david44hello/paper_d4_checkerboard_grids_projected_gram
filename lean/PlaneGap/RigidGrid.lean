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
public import PlaneGap.Occurrence

@[expose] public section
noncomputable section
namespace PlaneGap.RigidGrid

private def imageGrid (G : Grid) (L : E ≃ₗᵢ[ℝ] E) (a : E) : Grid where
  base := a + L G.base
  edge i := L (G.edge i)
  independent := G.independent.map' L.toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr L.injective)

private theorem imageGrid_node (G : Grid) (L : E ≃ₗᵢ[ℝ] E) (a : E) (n : Index) :
    (imageGrid G L a).node n = a + L (G.node n) := by
  simp only [Grid.node, imageGrid, map_add, map_sum, map_smul, add_assoc]

/-- The edge Gram matrix determines the absolute determinant, even for reflections. -/
private theorem imageGrid_density (G : Grid) (L : E ≃ₗᵢ[ℝ] E) (a : E) :
    (imageGrid G L a).density = G.density := by
  let A := Matrix.of (fun i j => G.edge i j)
  let B := Matrix.of (fun i j => L (G.edge i) j)
  have hgram : B * B.transpose = A * A.transpose := by
    ext i j
    simpa only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      PiLp.inner_apply, Real.inner_apply] using L.inner_map_map (G.edge i) (G.edge j)
  have hdet := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    ← sq, ← sq, sq_eq_sq_iff_abs_eq_abs] at hdet
  change |B.det|⁻¹ = |A.det|⁻¹
  rw [hdet]

/-- A rigid copy of the checkerboard lies on a rectangular unit grid. -/
theorem rigid_grid (X : Counts) (h : IsChecker X) :
    ∃ G : Grid, Rect G ∧ G.density = 1 ∧ Supports X G ∧ G.w = ![1, 1, 1, 1] := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨G, hrect, hd, hs, hw⟩ := Occurrence.unit_cubic
  let L := f.toRealLinearIsometryEquiv
  let H := imageGrid G L (f 0)
  have hweight : H.w = G.w := by
    funext i
    exact congrArg (fun r : ℝ => (r ^ 2)⁻¹) (L.norm_map (G.edge i))
  refine ⟨H, ⟨hweight.symm ▸ hrect.1, ?_⟩, (imageGrid_density G L (f 0)).trans hd,
    ?_, hweight.trans hw⟩
  · intro i j hij
    exact (L.inner_map_map (G.edge i) (G.edge j)).trans (hrect.2 i j hij)
  · intro x hx
    obtain ⟨y, rfl⟩ := f.surjective x
    obtain ⟨n, hn⟩ := hs y (by rwa [← hf])
    refine ⟨n, ?_⟩
    rw [show H = imageGrid G L (f 0) from rfl, imageGrid_node, hn]
    exact add_sub_cancel _ _

/-- Translating the counts preserves and reflects checkerboard congruence. -/
theorem rigid_translate (X : Counts) (v : E) :
    IsChecker (fun x => X (x - v)) ↔ IsChecker X := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans (IsometryEquiv.subRight v), hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (IsometryEquiv.addRight v), fun x => ?_⟩
    change X (f x + v - v) = checker x
    rw [add_sub_cancel_right, hf]

end PlaneGap.RigidGrid
end
