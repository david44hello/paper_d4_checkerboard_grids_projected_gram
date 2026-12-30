-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Modulation
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

private lemma phase_at_lattice (v : Space 2) (k l : ℤ) :
    (𝐞 ⟪v, !₂[(k : ℝ), (l : ℝ)]⟫ : ℂ) =
      χ k l ((v 0 : UnitAddCircle), (v 1 : UnitAddCircle)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change (𝐞 ((k : ℝ) * v 0 + (l : ℝ) * v 1) : ℂ) =
    (AddCircle.toCircle (↑(k • v 0 + l • v 1) : UnitAddCircle) : ℂ)
  rw [AddCircle.toCircle_apply_mk, div_one, zsmul_eq_mul, zsmul_eq_mul,
    Real.fourierChar_apply']

private lemma fourier_translate (ψ : Space 2 → ℂ) (v : Space 2) (k l : ℤ) :
    𝓕 (ψ ∘ (· + v)) !₂[(k : ℝ), (l : ℝ)] =
      χ k l ((v 0 : UnitAddCircle), (v 1 : UnitAddCircle)) *
        𝓕 ψ !₂[(k : ℝ), (l : ℝ)] := by
  rw [← phase_at_lattice, ← smul_eq_mul, ← Circle.smul_def]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume
    (innerₗ (Space 2)) ψ v) !₂[(k : ℝ), (l : ℝ)]

/-- Pull the open set back by a lift of the shift, then transport its
nonvanishing test forward. The positive translation phase acts by z. -/
theorem modulation : ModulationInput := by
  intro g _ u z _ hχ t ht U hU
  rintro ⟨x, hx, hxt⟩
  obtain ⟨v, hv⟩ : ∃ v : Space 2,
      ((v 0 : UnitAddCircle), (v 1 : UnitAddCircle)) = u := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective u.1
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective u.2
    exact ⟨!₂[a, b], Prod.ext ha hb⟩
  let V := (fun y : Space 2 => y + v) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hxv : x - v ∈ V := by
    change x - v + v ∈ U
    rwa [sub_add_cancel]
  have ht' : (((x - v) 0 : UnitAddCircle), ((x - v) 1 : UnitAddCircle)) = t := by
    change ((x 0 : UnitAddCircle), (x 1 : UnitAddCircle)) -
      ((v 0 : UnitAddCircle), (v 1 : UnitAddCircle)) = t
    rw [hxt, hv, add_sub_cancel_right]
  obtain ⟨φ, ⟨hsm, hc, hs⟩, hφ⟩ := ht V hV ⟨x - v, hxv, ht'⟩
  let ψ := φ ∘ Homeomorph.subRight v
  have hψ : Test U ψ := by
    refine ⟨hsm.comp (contDiff_id.sub contDiff_const),
      hc.comp_homeomorph (Homeomorph.subRight v), ?_⟩
    unfold ψ
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have hy' : y - v + v ∈ U := hs hy
    rwa [sub_add_cancel] at hy'
  refine ⟨ψ, hψ, ?_⟩
  have hback : ψ ∘ (· + v) = φ := by
    funext y
    change φ (y + v - v) = φ y
    rw [add_sub_cancel_right]
  intro hzero
  apply hφ
  rw [← hback]
  calc
    _ = ∑' n : ℤ × ℤ, z * (g n.1 n.2 * 𝓕 ψ !₂[(n.1 : ℝ), (n.2 : ℝ)]) := by
      apply tsum_congr
      intro n
      rw [fourier_translate, hv, ← mul_assoc, mul_comm (g n.1 n.2), hχ, mul_assoc]
    _ = 0 := by rw [tsum_mul_left, hzero, mul_zero]

end PlaneGap.Modulation
