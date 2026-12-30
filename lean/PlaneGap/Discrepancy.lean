-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

private theorem of_band_mass (inv : InversionInput) {A : Event} {c β : ℝ}
    (hc : 0 < c) (hb : 0 < β) (hb' : β < 1)
    (h : ∀ X, HalfDensity X → ENNReal.ofReal (c * fraction (A X)) ≤ BandMass X β) :
    VolumeBound A := by
  refine ⟨2*c,β,by positivity,hb,hb',?_⟩
  intro X hx t ht
  apply le_trans _ (inv X hx β hb hb' t ht)
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul_right
  apply le_trans ENNReal.ofReal_add_le
  apply add_le_add_right
  rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc (2 : ℝ) c,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_left (mul_le_mul_right (h X hx) _) _

/-- A failed bound at every scale gives one finite witness at each
scale. The same determining family works throughout the extraction. -/
theorem volume_transfer (tests : DeterminingInput) (win : InteriorInput)
    (inv : InversionInput) : VolumeInput := by
  intro A hA hn
  obtain ⟨φ,hφ,hex⟩ := tests
  have chooseBad (n : ℕ) : ∃ Y, FiniteCounts Y ∧ (0 : E) ∈ A n Y ∧
      TestSum φ n Y < ((n:ℝ)+1)⁻¹ := by
    by_contra! h
    obtain ⟨c,β,hc,hb,hb',hl⟩ :=
      win (A n) (hA n) φ hφ n _ (by positivity : 0 < ((n:ℝ)+1)⁻¹) h
    exact hn n (of_band_mass inv hc hb hb' hl)
  choose Y hfin hm hd using chooseBad
  have hz : Tendsto (fun n => TestSum φ n (Y n)) atTop (nhds 0) := by
    apply squeeze_zero (fun n => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (fun n => (hd n).le)
    exact (tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ) ≤ n+1 by simp)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨σ,X,hσ,hX,hy⟩ := hex Y hfin hz
  exact ⟨σ,Y ∘ σ,X,hσ,hX,hy,fun n => hm (σ n)⟩

end PlaneGap
