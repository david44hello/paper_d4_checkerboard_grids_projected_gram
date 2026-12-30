-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.PoissonSummation
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Poisson
open MeasureTheory Filter Asymptotics
open scoped FourierTransform ContDiff SchwartzMap Real RealInnerProductSpace

/-!
We apply one-dimensional Poisson summation twice to prove the twisted
formula on the integer plane. Averaging the twists over the finite cyclic
quotient then gives the full dual sum before any restriction on the test.
-/

/-- Fourth-order decay dominates a product of two summable weights. -/
private theorem summable_samples (f : 𝓢(Space 2, ℂ)) :
    Summable fun z : ℤ × ℤ => f !₂[(z.1 : ℝ), (z.2 : ℝ)] := by
  let w (i : ℤ) := 1 / (1 + |(i : ℝ)|) ^ 2
  have hw : Summable w := by
    have H : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
      simpa only [Real.rpow_two, sq_abs] using
        (Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two
    apply Summable.of_nat_of_neg <;> simpa [w, add_comm] using H
  have hw₀ : 0 ≤ w := fun i => by dsimp [w]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ 4 * ‖f x‖ ≤ C := by
    have H := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0))
      (k := 4) (n := 0) le_rfl le_rfl f
    simp only [norm_iteratedFDeriv_zero] at H
    exact ⟨_, H⟩
  apply Summable.of_norm_bounded ((hw.mul_of_nonneg hw hw₀ hw₀).mul_left C)
  intro z
  let x : Space 2 := !₂[(z.1 : ℝ), (z.2 : ℝ)]
  have h₀ : |(z.1 : ℝ)| ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have h₁ : |(z.2 : ℝ)| ≤ ‖x‖ := PiLp.norm_apply_le x 1
  change ‖f x‖ ≤ C * (w z.1 * w z.2)
  rw [show w z.1 * w z.2 = 1 / ((1 + |(z.1 : ℝ)|)^2 * (1 + |(z.2 : ℝ)|)^2)
        by unfold w; rw [div_mul_div_comm, one_mul], ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (hC x)
  rw [show (1 + ‖x‖)^4 = (1 + ‖x‖)^2 * (1 + ‖x‖)^2 by ring]
  gcongr

private theorem slice (φ : Space 2 → ℂ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => φ !₂[x, y]) ∧
    HasCompactSupport (fun y : ℝ => φ !₂[x, y]) := by
  constructor
  · apply hs.comp
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
  · refine HasCompactSupport.intro
      ((show IsCompact (tsupport φ) from hc).image
        (show Continuous (fun v : Space 2 => v 1) by fun_prop)) ?_
    intro y hy
    exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨!₂[x, y], h, rfl⟩

/-- At fixed second frequency the partial transform is continuous and
compactly supported in the first coordinate. -/
private theorem partial_regular (φ : Space 2 → ℂ) (hc : Continuous φ)
    (hk : HasCompactSupport φ) (l : ℝ) :
    Continuous (fun x : ℝ => 𝓕 (fun y : ℝ => φ !₂[x, y]) l) ∧
    HasCompactSupport (fun x : ℝ => 𝓕 (fun y : ℝ => φ !₂[x, y]) l) := by
  have hK : IsCompact (tsupport φ) := hk
  simp_rw [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]
  constructor
  · apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support
      (hK.image (show Continuous (fun v : Space 2 => v 1) by fun_prop))
    · apply Continuous.continuousOn
      simp only [Function.uncurry_def, Real.fourierChar_apply]
      have hvec : Continuous (fun z : ℝ × ℝ => (!₂[z.1, z.2] : Space 2)) := by
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        apply continuous_pi
        intro i
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd
      exact Continuous.mul (by fun_prop) (hc.comp hvec)
    · intro x y _ hy
      have hz : φ !₂[x, y] = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hy ⟨!₂[x, y], h, rfl⟩
      simp [hz]
  · refine HasCompactSupport.intro
      (hK.image (show Continuous (fun v : Space 2 => v 0) by fun_prop)) ?_
    intro x hx
    have hz (y : ℝ) : φ !₂[x, y] = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨!₂[x, y], h, rfl⟩
    simp [hz]

/-- Use the volume-preserving identification with the product before Fubini. -/
private theorem iterated_fourier (φ : Space 2 → ℂ) (hc : Continuous φ)
    (hk : HasCompactSupport φ) (k l : ℝ) :
    𝓕 (fun x : ℝ => 𝓕 (fun y : ℝ => φ !₂[x, y]) l) k = 𝓕 φ !₂[k, l] := by
  let g (v : Space 2) := (𝐞 (-⟪v, !₂[k, l]⟫) : ℂ) * φ v
  have hg : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hk.mul_left
    simp only [g, Real.fourierChar_apply]
    fun_prop
  have hp : MeasurePreserving (fun z : ℝ × ℝ => (!₂[z.1, z.2] : Space 2)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have he : MeasurableEmbedding (fun z : ℝ × ℝ => (!₂[z.1, z.2] : Space 2)) :=
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.comp
      MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)
  rw [Real.fourier_eq φ]
  simp only [Circle.smul_def, smul_eq_mul]
  change _ = ∫ v, g v
  refine Eq.trans ?_ ((integral_prod _ (hp.integrable_comp_of_integrable hg)).symm.trans
    (hp.integral_comp he g))
  simp only [Function.comp_apply, Real.fourier_real_eq, Circle.smul_def, smul_eq_mul,
    ← integral_const_mul]
  congr 1
  funext x
  congr 1
  funext y
  have hxy : ⟪(!₂[x, y] : Space 2), !₂[k, l]⟫ = x * k + y * l := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  simp only [g, hxy, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

private theorem phase_real (k : ℤ) (x : ℝ) :
    (𝐞 ((k : ℝ) * x) : ℂ) = AddCircle.fourier k (x : UnitAddCircle) := by
  rw [Real.fourierChar_apply, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- Only finitely many translated vertical slices meet the compact support.
This lets us add their one-dimensional Poisson formulas. -/
private theorem slice_poisson (φ : Space 2 → ℂ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x y : ℝ) :
    (∑' l : ℤ, (∑' a : ℤ, 𝓕 (fun t : ℝ => φ !₂[x + a, t]) l) *
      AddCircle.fourier l (y : UnitAddCircle)) =
    ∑' a : ℤ, ∑' b : ℤ, φ !₂[x + a, y + b] := by
  classical
  let f (a : ℤ) (t : ℝ) := φ !₂[x + a, t]
  let p (a l : ℤ) := 𝓕 (f a) l * AddCircle.fourier l (y : UnitAddCircle)
  have hP (a : ℤ) : HasSum (p a) (∑' b : ℤ, f a (y + b)) := by
    obtain ⟨h₁, h₂⟩ := slice φ hs hc (x + a)
    let F := h₂.toSchwartzMap h₁
    have hS : Summable (fun l : ℤ => (𝓕 F) l) :=
      summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
        (((𝓕 F).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
    have hSp : Summable (p a) := by
      apply Summable.of_norm_bounded hS.norm
      intro l
      change ‖(𝓕 F) l * (AddCircle.toCircle (l • (y : UnitAddCircle)) : ℂ)‖ ≤ ‖(𝓕 F) l‖
      rw [norm_mul, Circle.norm_coe, mul_one]
    exact hSp.hasSum_iff.mpr (F.tsum_eq_tsum_fourier y).symm
  have hfin := tendsto_cofinite_cocompact_iff.mp Int.tendsto_coe_cofinite _
    ((show IsCompact (tsupport φ) from hc).image
      (show Continuous (fun v : Space 2 => v 0 - x) by fun_prop))
  have hz (a : ℤ) (ha : a ∉ hfin.toFinset) (t : ℝ) : f a t = 0 := by
    apply image_eq_zero_of_notMem_tsupport (f := φ)
    intro hv
    exact ha (hfin.mem_toFinset.mpr ⟨!₂[x + a, t], hv, by
      change x + a - x = (a : ℝ)
      ring⟩)
  refine Eq.trans ?_ ((hasSum_sum (s := hfin.toFinset) fun a _ => hP a).tsum_eq.trans ?_)
  · apply tsum_congr
    intro l
    rw [← tsum_mul_right]
    apply tsum_eq_sum
    intro a ha
    change 𝓕 (f a) l * _ = _
    have hfa : f a = 0 := funext (hz a ha)
    simp [hfa, Real.fourier_real_eq]
  · symm
    apply tsum_eq_sum
    intro a ha
    change (∑' b : ℤ, f a (y + b)) = 0
    simp [hz a ha]

/-- Twisted Poisson summation on the integer plane. We sum in the first
frequency for each fixed second frequency, then use the vertical slices. -/
private theorem twisted_poisson (φ : Space 2 → ℂ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x y : ℝ) :
    HasSum (fun z : ℤ × ℤ => (𝓕 φ) !₂[(z.1 : ℝ), (z.2 : ℝ)] *
      (𝐞 ((z.1 : ℝ) * x + (z.2 : ℝ) * y) : ℂ))
      (∑' a : ℤ, ∑' b : ℤ, φ !₂[x + a, y + b]) := by
  rw [← slice_poisson φ hs hc x y]
  have hF : Summable (fun z : ℤ × ℤ => (𝓕 φ) !₂[(z.1 : ℝ), (z.2 : ℝ)]) :=
    summable_samples (𝓕 (hc.toSchwartzMap hs))
  have ht : Summable (fun z : ℤ × ℤ => (𝓕 φ) !₂[(z.1 : ℝ), (z.2 : ℝ)] *
      (𝐞 ((z.1 : ℝ) * x + (z.2 : ℝ) * y) : ℂ)) := by
    apply Summable.of_norm_bounded hF.norm
    intro z
    simp only [norm_mul, Circle.norm_coe, mul_one, le_refl]
  refine ht.hasSum_iff.mpr ?_
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq _]
  refine ht.prod_symm.tsum_prod.trans ?_
  apply tsum_congr
  intro l
  let g (u : ℝ) := 𝓕 (fun t : ℝ => φ !₂[u, t]) l
  have hgl (k : ℝ) : 𝓕 g k = 𝓕 φ !₂[k, (l : ℝ)] := iterated_fourier φ hs.continuous hc k l
  have hgs : Summable fun k : ℤ => 𝓕 g k := by
    simp_rw [hgl]
    exact hF.prod_symm.prod_factor l
  obtain ⟨hgc, hgk⟩ := partial_regular φ hs.continuous hc l
  have hg : g =O[cocompact ℝ] (fun t => |t| ^ (-(2 : ℝ))) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hgk
    exact hgk.isBigO.trans (isBigO_zero _ _)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hgc one_lt_two hg hgs x
  change _ = (∑' a : ℤ, g (x + a)) * _
  rw [hP, ← tsum_mul_right]
  apply tsum_congr
  intro k
  simp only [Prod.swap_prod_mk, iterated_fourier φ hs.continuous hc,
    AddChar.map_add_eq_mul, Circle.coe_mul, phase_real, mul_assoc]

private theorem char_eq_one (u : ℝ) :
    (𝐞 u : ℂ) = 1 ↔ ∃ k : ℤ, u = k := by
  rw [Circle.coe_eq_one, Real.fourierChar_apply', Circle.exp_eq_one]
  refine exists_congr fun k => ?_
  rw [mul_comm (2 * π), mul_left_inj' (by positivity : 2 * π ≠ 0)]

/-- The n characters with shifts (j/n, -mj/n) sum to n on the lattice
generated by (n,0) and (m,1), and to zero off it. -/
private theorem orthogonality (m : ℤ) (n : ℕ) (hn : 0 < n) (z : ℤ × ℤ) :
    (∑ j ∈ Finset.range n, (𝐞 ((z.1 : ℝ) * (j / (n : ℝ)) +
      (z.2 : ℝ) * (-(m : ℝ) * j / n)) : ℂ)) =
    if (z.1 - m*z.2) % (n : ℤ) = 0 then (n : ℂ) else 0 := by
  let d := z.1 - m * z.2
  let u := (d : ℝ) / n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have he (j : ℕ) : (𝐞 ((z.1 : ℝ) * (j / (n : ℝ)) +
      (z.2 : ℝ) * (-(m : ℝ) * j / n)) : ℂ) = (𝐞 u : ℂ) ^ j := by
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 2
    unfold u d
    push_cast
    ring
  have hroot : (𝐞 u : ℂ) ^ n = 1 := by
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, char_eq_one]
    exact ⟨d, mul_div_cancel₀ _ hn'⟩
  have hone : (𝐞 u : ℂ) = 1 ↔ d % (n : ℤ) = 0 := by
    rw [char_eq_one, ← Int.dvd_iff_emod_eq_zero]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h : (d : ℝ) = (n : ℝ) * k := (div_eq_iff hn').mp hk |>.trans (mul_comm _ _)
      exact_mod_cast h
    · rintro ⟨k, hk⟩
      exact ⟨k, (div_eq_iff hn').mpr (by rw [mul_comm]; exact_mod_cast hk)⟩
  simp_rw [he]
  split
  · rename_i hz
    simp [hone.mpr hz]
  · rename_i hz
    rw [geom_sum_eq (mt hone.mp hz), hroot, sub_self, zero_div]

/-- Fourier expansion of the congruence indicator selects the n translates of
the integer lattice forming the dual. -/
private theorem congruence_poisson (m : ℤ) (n : ℕ) (hn : 0 < n)
    (φ : Space 2 → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasSum (fun z : ℤ × ℤ => (if (z.1 - m*z.2) % (n : ℤ) = 0 then (1 : ℂ) else 0) *
      (𝓕 φ) !₂[(z.1 : ℝ), (z.2 : ℝ)])
      ((∑ j ∈ Finset.range n, ∑' a : ℤ, ∑' b : ℤ,
        φ !₂[(j : ℝ)/n + a, -(m : ℝ)*j/n + b]) / (n : ℂ)) := by
  have hsum := hasSum_sum (s := Finset.range n)
    (fun j _ => twisted_poisson φ hs hc (j / (n : ℝ)) (-(m : ℝ)*j/n))
  refine (hsum.div_const (n : ℂ)).congr_fun ?_
  intro z
  rw [← Finset.mul_sum, orthogonality m n hn z]
  split
  · rw [one_mul, mul_div_cancel_right₀ _ (by positivity)]
  · rw [zero_mul, mul_zero, zero_div]

/-- On the prescribed test support only the origin contributes. The choice
of representatives 0 ≤ j < n counts that point exactly once. -/
theorem planar : PlanarPoissonInput := by
  intro m n hn U hU φ hφ
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have origin (j : ℕ) (hj : j ∈ Finset.range n) (a b : ℤ)
      (hne : φ !₂[(j : ℝ)/n + a, -(m : ℝ)*j/n + b] ≠ 0) :
      j = 0 ∧ a = 0 ∧ b = 0 := by
    have hv := hφ.2.2 (subset_tsupport φ hne)
    have hd := hU (j : ℤ) a b
    push_cast at hd
    obtain ⟨hx, hy⟩ := hd hv
    have hjn : (j : ℝ) = -(a : ℝ) * n :=
      (div_eq_iff hn').mp (eq_neg_of_add_eq_zero_left hx)
    have hdvd : (n : ℤ) ∣ (j : ℤ) := by
      refine ⟨-a, ?_⟩
      rw [mul_comm]
      exact_mod_cast hjn
    have hj₀ : j = 0 :=
      Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast hdvd) (Finset.mem_range.mp hj)
    subst j
    simp at hx hy
    exact ⟨rfl, hx, hy⟩
  rw [(congruence_poisson m n hn φ hφ.1 hφ.2.1).tsum_eq]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [tsum_eq_single (0 : ℤ)]
    · rw [tsum_eq_single (0 : ℤ)]
      · simp only [Nat.cast_zero, Int.cast_zero, zero_div, mul_zero, add_zero]
        congr 1
        ext i
        fin_cases i <;> rfl
      · intro b hb
        exact by_contra fun h => hb (origin 0 (Finset.mem_range.mpr hn) 0 b h).2.2
    · intro a ha
      have hz (b : ℤ) : φ !₂[((0 : ℕ) : ℝ)/n + a, -(m : ℝ)*((0 : ℕ) : ℝ)/n + b] = 0 :=
        by_contra fun h => ha (origin 0 (Finset.mem_range.mpr hn) a b h).2.1
      simp only [hz, tsum_zero]
  · intro j hj hj₀
    have hz (a b : ℤ) : φ !₂[(j : ℝ)/n + a, -(m : ℝ)*j/n + b] = 0 :=
      by_contra fun h => hj₀ (origin j hj a b h).1
    simp only [hz, tsum_zero]

end PlaneGap.Poisson
