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
namespace PlaneGap.Constant
open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace ContDiff

private lemma lattice_in_ball (a b : ℤ)
    (h : !₂[(a : ℝ), (b : ℝ)] ∈ Metric.ball (0 : Space 2) 1) :
    (a : ℝ) = 0 ∧ (b : ℝ) = 0 := by
  have small (m : ℤ) (hm : ‖(m : ℝ)‖ < 1) : (m : ℝ) = 0 := by
    rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
      Int.abs_lt_one_iff] at hm
    exact_mod_cast hm
  rw [Metric.mem_ball, dist_zero_right] at h
  exact ⟨small a ((PiLp.norm_apply_le _ 0).trans_lt h),
    small b ((PiLp.norm_apply_le _ 1).trans_lt h)⟩

/-- A bump supported near zero has lattice Fourier sum one by Poisson summation. -/
private lemma bump_sum (poisson : PlanarPoissonInput) (V : Set (Space 2))
    (hV : IsOpen V) (h0 : 0 ∈ V) :
    ∃ φ, Test V φ ∧ (∑' n : ℤ × ℤ, 𝓕 φ !₂[(n.1 : ℝ), (n.2 : ℝ)]) = 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hV.mem_nhds h0) (Metric.ball_mem_nhds _ zero_lt_one))
  let f : ContDiffBump (0 : Space 2) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let φ := Complex.ofRealCLM ∘ f
  have hsm : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hc : HasCompactSupport φ := f.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
  have hs : tsupport φ ⊆ V ∩ Metric.ball 0 1 := by
    apply (tsupport_comp_subset (map_zero Complex.ofRealCLM) f).trans
    rw [f.tsupport_eq]
    exact hsub
  have hφ : φ 0 = 1 := by
    change (f 0 : ℂ) = 1
    rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le), Complex.ofReal_one]
  refine ⟨φ, ⟨hsm, hc, hs.trans Set.inter_subset_left⟩, ?_⟩
  have hsum := poisson 0 1 zero_lt_one (Metric.ball 0 1) (by
    intro j a b
    simp only [Nat.cast_one, Int.cast_zero, neg_zero, zero_mul, div_one, zero_add,
      ← Int.cast_add]
    exact lattice_in_ball (j + a) b) φ ⟨hsm, hc, hs.trans Set.inter_subset_right⟩
  simpa [hφ] using hsum

/-- Translation by a lift of the torus origin fixes all lattice samples. -/
private lemma fourier_translate (ψ : Space 2 → ℂ) (v : Space 2)
    (hv : ((v 0 : UnitAddCircle), (v 1 : UnitAddCircle)) = (0 : Torus)) (k l : ℤ) :
    𝓕 (ψ ∘ (· + v)) !₂[(k : ℝ), (l : ℝ)] = 𝓕 ψ !₂[(k : ℝ), (l : ℝ)] := by
  have hphase : (𝐞 ⟪v, !₂[(k : ℝ), (l : ℝ)]⟫ : ℂ) = 1 := by
    calc
      _ = χ k l ((v 0 : UnitAddCircle), (v 1 : UnitAddCircle)) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        change (𝐞 ((k : ℝ) * v 0 + (l : ℝ) * v 1) : ℂ) =
          (AddCircle.toCircle (↑(k • v 0 + l • v 1) : UnitAddCircle) : ℂ)
        rw [AddCircle.toCircle_apply_mk, div_one, zsmul_eq_mul, zsmul_eq_mul,
          Real.fourierChar_apply']
      _ = 1 := by rw [hv]; simp [χ, phase]
  rw [← one_mul (𝓕 ψ _), ← hphase, ← smul_eq_mul, ← Circle.smul_def]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume
    (innerₗ (Space 2)) ψ v) !₂[(k : ℝ), (l : ℝ)]

/-- Every nonzero constant plane has the torus origin in its spectrum. -/
theorem origin (poisson : PlanarPoissonInput) (g : Plane) (z : ℂ) (hz : z ≠ 0)
    (hg : ∀ k l, g k l = z) : (0 : Torus) ∈ spectrum g := by
  intro U hU
  rintro ⟨v, hvU, hv⟩
  let V := (fun y : Space 2 => y + v) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have h0 : 0 ∈ V := by
    change 0 + v ∈ U
    rwa [zero_add]
  obtain ⟨φ, ⟨hsm, hc, hs⟩, hsum⟩ := bump_sum poisson V hV h0
  let ψ := φ ∘ Homeomorph.subRight v
  have hψ : Test U ψ := by
    refine ⟨hsm.comp (contDiff_id.sub contDiff_const),
      hc.comp_homeomorph (Homeomorph.subRight v), ?_⟩
    unfold ψ
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have hy' : y - v + v ∈ U := hs hy
    rwa [sub_add_cancel] at hy'
  have hback : ψ ∘ (· + v) = φ := by
    funext y
    change φ (y + v - v) = φ y
    rw [add_sub_cancel_right]
  refine ⟨ψ, hψ, ?_⟩
  rw [← hback] at hsum
  simp_rw [fourier_translate ψ v hv] at hsum
  simp_rw [hg]
  rw [tsum_mul_left, hsum, mul_one]
  exact hz

end PlaneGap.Constant
