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
namespace PlaneGap.Trace
open Set
open scoped ContDiff

/-- Descend through restriction to S, then extend from the range of restriction
to the full vector space of functions on S. -/
private theorem extendTrace {X : Type*} (S : Set X) (V : Submodule ℂ (X → ℂ))
    (D : V →ₗ[ℂ] ℂ) (hD : ∀ f : V, EqOn f.val 0 S → D f = 0) :
    ∃ A : (S → ℂ) →ₗ[ℂ] ℂ, ∀ f : V, A (fun x : S => f.val x.val) = D f := by
  let R : V →ₗ[ℂ] (S → ℂ) := (LinearMap.funLeft ℂ ℂ (Subtype.val : S → X)).comp V.subtype
  have hker : LinearMap.ker R ≤ LinearMap.ker D := by
    intro f hf
    apply LinearMap.mem_ker.mpr
    apply hD f
    intro x hx
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨x, hx⟩
  let d := ((LinearMap.ker R).liftQ D hker).comp R.quotKerEquivRange.symm.toLinearMap
  obtain ⟨A, hA⟩ := d.exists_extend
  refine ⟨A, fun f => ?_⟩
  let y : LinearMap.range R := ⟨R f, LinearMap.mem_range_self R f⟩
  calc
    A (fun x : S => f.val x.val) = d y := LinearMap.congr_fun hA y
    _ = D f := by
      change (LinearMap.ker R).liftQ D hker (R.quotKerEquivRange.symm ⟨R f, _⟩) = D f
      rw [R.quotKerEquivRange_symm_apply_image]
      rfl

/-- Pull the extended trace back to the torus to obtain the required pairing. -/
theorem multiplier (h : SmoothInput) : MultiplierInput := by
  intro g hg hcover U hU h0 hgap
  obtain ⟨D, hD, hmode, ⟨c, hc, hmass⟩, hbump⟩ := h g hg hcover U hU h0 hgap
  obtain ⟨A, hA⟩ := extendTrace (spectrum g) smooth D hD
  let L := A.comp (LinearMap.funLeft ℂ ℂ (Subtype.val : spectrum g → Torus))
  have hL (f : smooth) : L f.val = D f := hA f
  have hrestrict (f f' : Torus → ℂ) (he : EqOn f f' (spectrum g)) : L f = L f' :=
    congrArg A (funext fun x : spectrum g => he x.property)
  have hm (k l : ℤ) : L (χ k l) = g k l := by
    obtain ⟨hs, he⟩ := hmode k l
    exact (hL ⟨χ k l, hs⟩).trans he
  refine ⟨⟨L, hrestrict, hm⟩, ?_, ?_⟩
  · exact (hrestrict _ _ hc.symm).trans ((hL c).trans hmass)
  · intro V hV hV0
    obtain ⟨f, J, hf, hsupp, hJ0, hJ, _, hsum⟩ := hbump V hV hV0
    refine ⟨f.val, J, hf, hsupp, hJ0, hJ, ?_⟩
    intro m k l
    obtain ⟨hs, he⟩ := hsum m k l
    rw [← hL] at he
    exact he

end PlaneGap.Trace
