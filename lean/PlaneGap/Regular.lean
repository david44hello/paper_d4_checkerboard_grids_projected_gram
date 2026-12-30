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
namespace PlaneGap.Regular

open Filter PlaneGap.Uniform

/-- Moving both endpoints by at most δ increases a squared distance by at
most 12δ when the initial distance is at most two and δ is at most one. -/
private theorem sq_move {a b x y : E} {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (ha : dist a x ≤ δ) (hb : dist b y ≤ δ) (hxy : dist x y ≤ 2) :
    dist a b ^ 2 ≤ dist x y ^ 2 + 12 * δ := by
  rw [dist_comm b y] at hb
  have hd : dist a b - dist x y ≤ 2 * δ := by
    linarith only [ha, hb, dist_triangle a x b, dist_triangle x y b]
  have hs : dist a b + dist x y ≤ 6 := by linarith only [hd, hxy, h1]
  have hp := mul_le_mul hd hs (add_nonneg dist_nonneg dist_nonneg)
    (by positivity : 0 ≤ 2 * δ)
  nlinarith only [hp]

private theorem eventually_regular {Y : ℕ → Counts} {X : Counts}
    (conv : LocalConvergence Y X) (shell : Shell) (hc : IsChecker X)
    (r : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, RegularBall (Y n) 0 r e := by
  let δ := min (1 / 2 : ℝ) (e / 12)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hh : δ ≤ 1 / 2 := min_le_left _ _
  have h1 : δ ≤ 1 := by linarith only [hh]
  have htol : 12 * δ ≤ e := by linarith only [show δ ≤ e / 12 from min_le_right _ _]
  have unique {a b z : E} (ha : X a ≠ 0) (hb : X b ≠ 0)
      (haz : dist a z ≤ δ) (hbz : dist b z ≤ δ) : a = b := by
    by_contra hne
    have hsep := (shell X hc b hb).2.1 a ha hne
    have hab : dist a b ≤ 1 := by
      rw [dist_comm b z] at hbz
      linarith only [dist_triangle a z b, haz, hbz, hh]
    nlinarith only [hsep, hab, dist_nonneg (x := a) (y := b)]
  filter_upwards [conv (r + 3) δ hδ] with n hn
  obtain ⟨f, g, hf, hg⟩ := hn
  -- Simplicity in the limit forces every reverse match to have label zero.
  have match_back (z : E) (i : ℕ) (hi : i < Y n z) (hz : ‖z‖ ≤ r + 3) :
      ∃ a : E, X a ≠ 0 ∧ dist a z ≤ δ ∧ f (a, 0) = (z, i) := by
    obtain ⟨hcount, hd, hinv⟩ := hg (z, i) hi hz
    have ha : X (g (z, i)).1 ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hcount)
    rw [(shell X hc _ ha).1] at hcount
    have hzero : (g (z, i)).2 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hcount)
    have heq : ((g (z, i)).1, 0) = g (z, i) := Prod.ext rfl hzero.symm
    exact ⟨_, ha, hd, (congrArg f heq).trans hinv⟩
  intro x hx hxr
  rw [dist_zero_right] at hxr
  have hxL : ‖x‖ ≤ r + 3 := by linarith only [hxr]
  obtain ⟨a, ha, hax, hfa⟩ := match_back x 0 (Nat.pos_of_ne_zero hx) hxL
  obtain ⟨_, hsep, u, hu, hsites⟩ := shell X hc a ha
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨b, hb, hbx, hfb⟩ := match_back x 1 (by omega) hxL
    rw [unique hb ha hbx hax, hfa] at hfb
    simp at hfb
  · intro z hz hzx
    by_cases hnear : dist z x ≤ 2
    · have hzL : ‖z‖ ≤ r + 3 := by
        linarith only [norm_le_norm_add_const_of_dist_le hnear, hxr]
      obtain ⟨b, hb, hbz, hfb⟩ := match_back z 0 (Nat.pos_of_ne_zero hz) hzL
      have hba : b ≠ a := by
        intro heq
        rw [heq, hfa] at hfb
        exact hzx (congrArg Prod.fst hfb.symm)
      linarith only [hsep b hb hba, sq_move hδ h1 hbz hax hnear, htol]
    · nlinarith only [lt_of_not_ge hnear, he]
  · -- All shell sites fit inside the enlarged window.
    let v (i : Fin 24) := (f (u i, 0)).1
    have near (i : Fin 24) : dist (u i) a ≤ 2 := by nlinarith only [(hsites i).2]
    have forward (i : Fin 24) : Y n (v i) ≠ 0 ∧ dist (u i) (v i) ≤ δ := by
      have hiL : ‖u i‖ ≤ r + 3 := by
        linarith only [norm_le_norm_add_const_of_dist_le (near i),
          norm_le_norm_add_const_of_dist_le hax, hxr, h1]
      obtain ⟨hi, hd, _⟩ := hf (u i, 0) (Nat.pos_of_ne_zero (hsites i).1) hiL
      exact ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hi), (dist_comm _ _).trans_le hd⟩
    refine ⟨v, ?_, ?_⟩
    · intro i j hij
      apply hu
      exact unique (hsites i).1 (hsites j).1 (hij ▸ (forward i).2) (forward j).2
    · intro i
      refine ⟨(forward i).1, ?_, ?_⟩
      · intro hix
        have heq := unique (hsites i).1 ha (hix ▸ (forward i).2) hax
        have hd := (hsites i).2
        rw [heq, dist_self] at hd
        norm_num at hd
      · have hd := sq_move hδ h1 ((dist_comm _ _).trans_le (forward i).2)
          ((dist_comm _ _).trans_le hax) (near i)
        linarith only [hd, (hsites i).2, htol]

private theorem uncenter {Y : Counts} {p : E} {r e : ℝ}
    (h : RegularBall (fun x => Y (x + p)) 0 r e) : RegularBall Y p r e := by
  intro x hx hxr
  obtain ⟨hm, hs, f, hf, hn⟩ := h (x - p) (by simpa only [sub_add_cancel] using hx)
    (by rwa [dist_zero_right, ← dist_eq_norm])
  simp only [sub_add_cancel] at hm
  refine ⟨hm, ?_, fun i => f i + p, fun i j hij => hf (add_right_cancel hij), ?_⟩
  · intro z hz hzx
    have hd := hs (z - p) (by simpa only [sub_add_cancel] using hz)
      (fun heq => hzx (by simpa only [sub_add_cancel] using congrArg (· + p) heq))
    rwa [dist_sub_right] at hd
  · intro i
    obtain ⟨hi, hne, hd⟩ := hn i
    refine ⟨hi, fun heq => hne (eq_sub_iff_add_eq.mpr heq), ?_⟩
    rwa [← sub_add_cancel x p, dist_add_right]

theorem compact (h : OneBall) (limit : CompactnessInput) (shell : Shell) :
    GapCompactInput := by
  obtain ⟨r, e, _, he, rigid⟩ := h
  obtain ⟨R, hR, cover, subseq⟩ := limit
  refine ⟨R, hR, cover, ?_⟩
  intro Y p hY
  obtain ⟨σ, X, hσ, hX, approach, conv⟩ := subseq Y p hY
  refine ⟨σ, X, hσ, hX, approach, ?_⟩
  intro hc
  filter_upwards [eventually_regular conv shell hc r he] with n hn
  exact rigid (Y (σ n)) (p (σ n)) (hY (σ n)) (uncenter hn)

end PlaneGap.Regular
