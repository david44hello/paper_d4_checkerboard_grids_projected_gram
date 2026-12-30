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

/-!
# The exponential tail in the broad Gaussian comparison

We take κ = c / 8. Bounding 1 + S by 2S leaves an exponential with rate
c / 2, for which the linear lower bound on the reciprocal suffices.
-/

@[expose] public section
noncomputable section
namespace PlaneGap.Tail

/-- A uniform small scale for the error bound, including any prescribed cutoff. -/
theorem shrink (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (T₀ : ℝ) :
    ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      let T := Real.pi ^ 2 / t
      let S := Real.exp (κ * T)
      T₀ ≤ T ∧ C / T + C * (1 + S) ^ 4 * Real.exp (-c * T) < 1 := by
  let M := max T₀ (max (4 * C) (128 * C / c))
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < 4 * C)
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨c / 8, Real.pi ^ 2 / M, by positivity, by positivity, ?_⟩
  intro t ht ht₀
  let T := Real.pi ^ 2 / t
  let S := Real.exp (c / 8 * T)
  have hMT : M ≤ T := (le_div_iff₀ ht).mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp ht₀)
  have hT : 0 < T := hM.trans_le hMT
  obtain ⟨h₀, hmax⟩ := max_le_iff.mp hMT
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hmax
  have hfirst : C / T ≤ 1 / 4 := (div_le_iff₀ hT).mpr (by linarith only [h₁])
  have hlarge : 64 * C ≤ Real.exp (c * T / 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [(div_le_iff₀ hc).mp h₂]
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hpow : (1 + S) ^ 4 ≤ (2 * S) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hS]) _
  have hexp : S ^ 4 * Real.exp (-c * T) = (Real.exp (c * T / 2))⁻¹ := by
    unfold S
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  refine ⟨h₀, ?_⟩
  calc
    C / T + C * (1 + S) ^ 4 * Real.exp (-c * T)
        ≤ 1 / 4 + C * (2 * S) ^ 4 * Real.exp (-c * T) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hC.le) (Real.exp_pos _).le)
    _ = 1 / 4 + (16 * C) / Real.exp (c * T / 2) := by
      rw [div_eq_mul_inv (16 * C), ← hexp]
      ring
    _ ≤ 1 / 4 + 1 / 4 := add_le_add le_rfl
      ((div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [hlarge]))
    _ < 1 := by norm_num

/-- Normalize the two alternatives in the periodic estimates with one constant independent of T and S.
In the recurrence case L is the improvement, with L = 0 allowed for a periodic
union bound without a seam error. In the bounded-cell case Z is the mean discrepancy. -/
theorem path_bounds (c c₂ c₃ C' C'' : ℝ) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hC' : 0 < C') :
    ∃ C : ℝ, 0 < C ∧ ∀ T S : ℝ, 0 < T → 1 ≤ S →
      ((∃ b L : ℝ, 0 < b ∧ L ≤ C' * b ∧
          c₂ * b ≤ L / T + C'' * (1 + S) ^ 4 * Real.exp (-c * T) * b) ∨
        (∃ b Z : ℝ, b ≤ 1 / c₂ ∧ c₃ / S ≤ Z ∧ Z ≤ C' * Real.exp (-c * T) * b)) →
      1 ≤ C / T + C * (1 + S) ^ 4 * Real.exp (-c * T) := by
  let K := max C' (max C'' (C' / c₃))
  have h₁ : C' ≤ K := le_max_left _ _
  have h₂ : C'' ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : C' / c₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 0 < K := hC'.trans_le h₁
  refine ⟨K / c₂, by positivity, ?_⟩
  intro T S hT hS h
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hbound : c₂ ≤ K / T + K * (1 + S) ^ 4 * Real.exp (-c * T) := by
    rcases h with ⟨b, L, hb, hL, hu⟩ | ⟨b, Z, hb, hlo, hhi⟩
    · apply le_of_mul_le_mul_right _ hb
      rw [add_mul, div_mul_eq_mul_div]
      refine hu.trans (add_le_add ?_ ?_)
      · exact div_le_div_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_right h₁ hb.le)) hT.le
      · gcongr
    · have hZ := hlo.trans (hhi.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
      rw [mul_one_div] at hZ
      have hcell : c₂ ≤ C' / c₃ * S * Real.exp (-c * T) := by
        apply le_of_mul_le_mul_left _ hc₃
        calc
          c₃ * c₂ ≤ C' * Real.exp (-c * T) * S := (div_le_div_iff₀ hS₀ hc₂).mp hZ
          _ = c₃ * (C' / c₃ * S * Real.exp (-c * T)) := by field_simp
      have hpow : S ≤ (1 + S) ^ 4 :=
        (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith only [hS]) (by decide))
      refine hcell.trans (le_add_of_nonneg_of_le (by positivity) ?_)
      gcongr
  calc
    1 ≤ (K / T + K * (1 + S) ^ 4 * Real.exp (-c * T)) / c₂ := (one_le_div hc₂).mpr hbound
    _ = K / c₂ / T + K / c₂ * (1 + S) ^ 4 * Real.exp (-c * T) := by ring

/-- The comparison needs the estimate only for strict improvement or periodic equality
away from the checkerboard. No rigidity for nonperiodic equality is needed. -/
theorem broad_of_cases {A : Event} {r c C T₀ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ X, HalfDensity X → ∀ t S : ℝ, 0 < t → T₀ ≤ Real.pi ^ 2 / t → 1 ≤ S →
      (Recurrent (A X) r S ∨ ((A X).Nonempty ∧ ∃ n, PeriodCell X n ∧ (n : ℝ) ≤ S)) →
      (energy X t < energy checker t ∨
        ((∃ n, PeriodCell X n) ∧ energy X t = energy checker t ∧ ¬ IsChecker X)) →
      1 ≤ C / (Real.pi ^ 2 / t) + C * (1 + S) ^ 4 * Real.exp (-c * (Real.pi ^ 2 / t))) :
    BroadBound A r := by
  obtain ⟨κ, t₀, hκ, ht₀, small⟩ := shrink c C hc hC T₀
  refine ⟨κ, t₀, hκ, ht₀, ?_⟩
  intro X hX t ht htt
  dsimp only
  rw [mul_div_assoc]
  intro hrec
  obtain ⟨hT, htail⟩ := small t ht htt
  have hS : 1 ≤ Real.exp (κ * (Real.pi ^ 2 / t)) := Real.one_le_exp (by positivity)
  have bad := h X hX t _ ht hT hS hrec
  refine ⟨le_of_not_gt (fun hlt => htail.not_ge (bad (.inl hlt))), ?_⟩
  intro hper heq
  by_contra hn
  exact htail.not_ge (bad (.inr ⟨hper, heq, hn⟩))

end PlaneGap.Tail
