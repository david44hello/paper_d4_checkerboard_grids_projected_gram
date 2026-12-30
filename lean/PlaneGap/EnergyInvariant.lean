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
namespace PlaneGap.EnergyInvariant

open MeasureTheory Filter
open scoped ENNReal Topology

/-- A fixed change in radius leaves the density unchanged even when the
denominator is the volume of the original ball. -/
private theorem shifted_density {X : Counts} (hX : HalfDensity X) (c : ℝ) :
    Tendsto (fun R => (count X 0 (R + c) : ℝ) / (volume (window R)).toReal)
      atTop (𝓝 (1 / 2)) := by
  have hs : Tendsto (fun R : ℝ => R + c) atTop atTop := (map_add_atTop_eq c).le
  have hr : Tendsto (fun R : ℝ => (R + c) / R) atTop (𝓝 1) := by
    have hc : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_id.const_div_atTop c
    have h := hc.const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [add_div, div_self hR.ne']
  have h := (hX.2.comp hs).mul (hr.pow (Module.finrank ℝ E))
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs.eventually (eventually_gt_atTop 0)]
    with R hR hRc
  have hp : 0 < (R + c) / R := div_pos hRc hR
  have hv := volume.addHaar_closedBall_mul_of_pos (0 : E) hp R
  rw [div_mul_cancel₀ _ hR.ne'] at hv
  simp only [Function.comp_apply, window, hv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hp.le _)]
  rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]

private theorem population_ratio {X : Counts} (hX : HalfDensity X) (c : ℝ) :
    Tendsto (fun R => (count X 0 (R - c) : ℝ≥0∞) / count X 0 (R + c))
      atTop (𝓝 1) := by
  have hplus := shifted_density hX c
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have h := (shifted_density hX (-c)).div hplus hh.ne'
  rw [div_self hh.ne'] at h
  have he := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_one] at he
  refine he.congr' ?_
  filter_upwards [hplus.eventually (lt_mem_nhds hh)] with R hR
  obtain ⟨hN, hV⟩ := div_ne_zero_iff.mp (ne_of_gt hR)
  have hpos : 0 < (count X 0 (R + c) : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) hN.symm
  rw [Pi.div_apply, div_div_div_cancel_right₀ hV, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, sub_eq_add_neg]

private theorem count_summable {X : Counts} (hX : LocallyFiniteCounts X) (p : E) (R : ℝ) :
    Summable (fun x => if dist x p ≤ R then X x else 0) := by
  refine summable_of_hasFiniteSupport ((hX (R + dist p 0)).subset ?_)
  intro x hx
  change (if dist x p ≤ R then X x else 0) ≠ 0 at hx
  split_ifs at hx with h
  · refine ⟨hx, ?_⟩
    rw [← dist_zero_right]
    exact (dist_triangle x p 0).trans (add_le_add_left h _)
  · exact (hx rfl).elim

private theorem count_mono {X : Counts} (hX : LocallyFiniteCounts X)
    {p q : E} {R S : ℝ} (h : ∀ x, dist x p ≤ R → dist x q ≤ S) :
    count X p R ≤ count X q S := by
  refine Summable.tsum_le_tsum ?_ (count_summable hX p R) (count_summable hX q S)
  intro x
  by_cases hx : dist x p ≤ R
  · simp only [ite_eq_left hx, ite_eq_left (h x hx), le_refl]
  · simp [hx]

/-- Ordered pair sum per occurrence in a ball with arbitrary center. -/
private def average (X : Counts) (t : ℝ) (p : E) (R : ℝ) : ℝ≥0∞ :=
  (∑' z : E × E, if dist z.1 p ≤ R ∧ dist z.2 p ≤ R then
    (pairs X z.1 z.2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t * dist z.1 z.2 ^ 2)) else 0)
    / (count X p R : ℝ≥0∞)

private theorem average_le {X : Counts} (t : ℝ) {p q : E} {R S : ℝ} {a b : ℕ}
    (h : ∀ x, dist x p ≤ R → dist x q ≤ S)
    (ha : a ≤ count X p R) (hb : count X q S ≤ b) :
    average X t p R * ((a : ℝ≥0∞) / b) ≤ average X t q S := by
  unfold average
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div ?_ (Nat.cast_le.mpr hb)
  refine (ENNReal.mul_le_of_le_div (ENNReal.div_le_div_left (Nat.cast_le.mpr ha) _)).trans ?_
  apply tsum_le_tsum
  intro z
  dsimp only
  by_cases hz : dist z.1 p ≤ R ∧ dist z.2 p ≤ R
  · rw [ite_eq_left hz, ite_eq_left (And.intro (h _ hz.1) (h _ hz.2))]
  · rw [ite_eq_right hz]
    exact zero_le

/-- Multiplication by a factor tending to one gives a one-sided comparison
of lower limits, including when the lower limits are infinite. -/
private theorem compare_liminf {u v q : ℝ → ℝ≥0∞}
    (hq : Tendsto q atTop (𝓝 1)) (h : ∀ R, u R * q R ≤ v R) :
    liminf u atTop ≤ liminf v atTop := by
  calc
    liminf u atTop = liminf u atTop * liminf q atTop := by rw [hq.liminf_eq, mul_one]
    _ ≤ liminf (u * q) atTop := ENNReal.le_liminf_mul
    _ ≤ liminf v atTop := liminf_le_liminf (.of_forall h)

private theorem move_center {X : Counts} (hX : HalfDensity X) (t : ℝ) (p : E) :
    liminf (average X t 0) atTop = liminf (average X t p) atTop := by
  let c := dist p 0
  have inner (R : ℝ) (x : E) (hx : dist x 0 ≤ R - c) : dist x p ≤ R := by
    refine (dist_triangle x 0 p).trans ?_
    rw [dist_comm 0 p]
    exact le_sub_iff_add_le.mp hx
  have outer (R : ℝ) (x : E) (hx : dist x p ≤ R) : dist x 0 ≤ R + c :=
    (dist_triangle x p 0).trans (add_le_add_left hx _)
  have hq := population_ratio hX c
  apply le_antisymm
  · calc
      _ = liminf (average X t 0 ∘ (fun R => R - c)) atTop := by
        rw [liminf_comp, map_sub_atTop_eq]
      _ ≤ _ := compare_liminf hq fun R =>
        average_le t (inner R) le_rfl (count_mono hX.1 (outer R))
  · calc
      _ ≤ liminf (average X t 0 ∘ (fun R => R + c)) atTop :=
        compare_liminf hq fun R =>
          average_le t (outer R) (count_mono hX.1 (inner R)) le_rfl
      _ = _ := by rw [liminf_comp, map_add_atTop_eq]

private theorem average_isometry {X : Counts} (f : E ≃ᵢ E)
    (hf : ∀ x, X (f x) = checker x) (t R : ℝ) :
    average X t (f 0) R = average checker t 0 R := by
  unfold average count
  rw [← (f.toEquiv.prodCongr f.toEquiv).tsum_eq, ← f.toEquiv.tsum_eq]
  simp only [Equiv.prodCongr_apply, IsometryEquiv.coe_toEquiv, Prod.map_fst, Prod.map_snd,
    f.dist_eq, pairs, f.injective.eq_iff, hf]

private theorem energy_eq (X : Counts) (t : ℝ) :
    energy X t = liminf (average X t 0) atTop := by
  unfold energy average
  simp only [dist_zero_right]

/-- A checker configuration has the same lower limiting energy in every
isometric placement. -/
theorem energy_isometry : ∀ X, HalfDensity X → IsChecker X → ∀ t : ℝ, 0 < t →
    energy X t = energy checker t := by
  rintro X hX ⟨f, hf⟩ t _
  rw [energy_eq, energy_eq, move_center hX t (f 0), funext (average_isometry f hf t)]

end PlaneGap.EnergyInvariant
