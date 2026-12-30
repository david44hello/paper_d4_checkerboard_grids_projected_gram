-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

/-!
# Translates of the two plane tests

Part I §2. All coordinates are real lifts. The integer shifts in `Hit` allow
arbitrary representatives of the point and of the four nonzero centers.
The real-lift theorem is `prime_pow_hit`. The torus conclusion is `spectral_shift`.
-/

@[expose] public section

noncomputable section

namespace PlaneGap.Translate

def W1 (x y : ℝ) : Prop := x ^ 2 + y ^ 2 ≤ 2 / 25

def W2 (x y : ℝ) : Prop :=
  x ^ 2 + y ^ 2 ≤ 17 / 200 ∧ 9 * x ^ 2 + 15 * y ^ 2 ≤ 1

def IsTest (W : ℝ → ℝ → Prop) : Prop := W = W1 ∨ W = W2

def Integral (x : ℝ) : Prop := ∃ k : ℤ, x = k

def Small (x : ℝ) : Prop := Integral (3 * x) ∨ Integral (4 * x)

def Placed (x : ℝ) : Prop := ∃ k : ℤ, 16 / 45 ≤ x - k ∧ x - k ≤ 4 / 9

/-- Excludes coincidence with a fifth-grid point. -/
def Away (x y : ℝ) : Prop := ¬ (Integral (5 * x) ∧ Integral (5 * y))

def Hit (W : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ ∃ a b : ℤ,
    (x - (j : ℝ) / 5 - a ≠ 0 ∨ y - 2 * (j : ℝ) / 5 - b ≠ 0) ∧
    W (x - (j : ℝ) / 5 - a) (y - 2 * (j : ℝ) / 5 - b)

private def Cover (W : ℝ → ℝ → Prop) (x y : ℝ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ ∃ a b : ℤ,
    W (x - (j : ℝ) / 5 - a) (y - 2 * (j : ℝ) / 5 - b)

variable {W : ℝ → ℝ → Prop} {x y : ℝ}

private theorem Cover.hit (h : Cover W x y) (hne : Away x y) : Hit W x y := by
  obtain ⟨j, hj, hj', a, b, hw⟩ := h
  refine ⟨j, hj, hj', a, b, ?_, hw⟩
  by_contra! hzero
  apply hne
  exact ⟨⟨j + 5 * a, by push_cast; linarith⟩, ⟨2 * j + 5 * b, by push_cast; linarith⟩⟩

private theorem Cover.shift {a b : ℤ} (h : Cover W (x - a) (y - b)) : Cover W x y := by
  obtain ⟨j, hj, hj', c, d, hw⟩ := h
  refine ⟨j, hj, hj', a + c, b + d, ?_⟩
  push_cast
  convert hw using 1 <;> ring

private theorem Cover.neg (ht : IsTest W) (h : Cover W (-x) (-y)) : Cover W x y := by
  obtain ⟨j, hj, hj', a, b, hw⟩ := h
  refine ⟨5 - j, by omega, by omega, -1 - a, -2 - b, ?_⟩
  have hn : ∀ s t, W s t → W (-s) (-t) := by
    rcases ht with rfl | rfl <;> simp [W1, W2]
  rw [Nat.cast_sub (by omega : j ≤ 5)]
  push_cast
  convert hn _ _ hw using 1 <;> ring

private theorem box_W1 {r s : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ s)
    (h : r ^ 2 + s ^ 2 ≤ 2 / 25) : W1 x y := by
  apply le_trans _ h
  exact add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _)))
    (sq_le_sq.mpr (hy.trans (le_abs_self _)))

private theorem box_W2 {r s : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ s)
    (h : r ^ 2 + s ^ 2 ≤ 17 / 200) (h' : 9 * r ^ 2 + 15 * s ^ 2 ≤ 1) : W2 x y := by
  have hx' := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have hy' := sq_le_sq.mpr (hy.trans (le_abs_self _))
  exact ⟨(add_le_add hx' hy').trans h,
    (add_le_add (mul_le_mul_of_nonneg_left hx' (by norm_num : (0 : ℝ) ≤ 9))
      (mul_le_mul_of_nonneg_left hy' (by norm_num : (0 : ℝ) ≤ 15))).trans h'⟩

private theorem shift_interval (y l : ℝ) : ∃ b : ℤ, l ≤ y - b ∧ y - b ≤ l + 1 := by
  exact ⟨⌊y - l⌋, by linarith [Int.floor_le (y - l)],
    by linarith [Int.lt_floor_add_one (y - l)]⟩

/-- The three horizontal strips cover a full period, with endpoints
`(-46,6,34,54)/100` for the disk and `(-45,5,35,55)/100` for the second test. -/
private theorem cover_first (ht : IsTest W) (hx : Placed x) (y : ℝ) : Cover W x y := by
  obtain ⟨a, ha, ha'⟩ := hx
  have h₂ : |x - 2 / 5 - (a : ℝ)| ≤ 45 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |x - 3 / 5 - (a : ℝ)| ≤ 245 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ : |x - 1 / 5 - (a : ℝ)| ≤ 245 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases ht with rfl | rfl
  · obtain ⟨b, hb, hb'⟩ := shift_interval y (-46 / 100)
    by_cases h : y - b ≤ 6 / 100
    · refine ⟨2, by decide, by decide, a, b - 1, ?_⟩
      push_cast
      exact box_W1 h₂ (s := 26 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
    by_cases k : y - b ≤ 34 / 100
    · refine ⟨3, by decide, by decide, a, b - 1, ?_⟩
      push_cast
      exact box_W1 h₃ (s := 14 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
    refine ⟨1, by decide, by decide, a, b, ?_⟩
    push_cast
    exact box_W1 h₁ (s := 14 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
  · obtain ⟨b, hb, hb'⟩ := shift_interval y (-45 / 100)
    by_cases h : y - b ≤ 5 / 100
    · refine ⟨2, by decide, by decide, a, b - 1, ?_⟩
      push_cast
      exact box_W2 h₂ (s := 25 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by norm_num) (by norm_num)
    by_cases k : y - b ≤ 35 / 100
    · refine ⟨3, by decide, by decide, a, b - 1, ?_⟩
      push_cast
      exact box_W2 h₃ (s := 15 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by norm_num) (by norm_num)
    refine ⟨1, by decide, by decide, a, b, ?_⟩
    push_cast
    exact box_W2 h₁ (s := 15 / 100) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by norm_num) (by norm_num)

/-- First coordinate placed, with no restriction on the second coordinate
apart from avoiding the fifth grid as a pair. -/
theorem first_hit (ht : IsTest W) (hx : Placed x) (hne : Away x y) : Hit W x y :=
  (cover_first ht hx y).hit hne

/-! ### Small coordinates and the vertical placement -/

private def Short (z : ℝ) : Prop :=
  z = 0 ∨ 1 / 4 ≤ |z| ∧ |z| ≤ 1 / 3 ∨ |z| = 1 / 2

private def Band (z : ℝ) : Prop :=
  z = 0 ∨ 1 / 4 ≤ |z| ∧ |z| ≤ 4 / 9 ∨ |z| = 1 / 2

private theorem short_three {z : ℝ} (hl : -1 / 2 ≤ z) (hr : z ≤ 1 / 2)
    {m : ℤ} (hm : 3 * z = m) : Short z := by
  have ml : (-1 : ℤ) ≤ m := by
    have : (-2 : ℝ) < m := by linarith
    exact Int.add_one_le_of_lt (by exact_mod_cast this : (-2 : ℤ) < m)
  have mr : m ≤ 1 := by
    have : (m : ℝ) < 2 := by linarith
    have : m < 2 := by exact_mod_cast this
    omega
  interval_cases m <;> norm_num at hm
  · rw [show z = -1 / 3 by linarith]
    norm_num [Short]
  · exact Or.inl (by linarith)
  · rw [show z = 1 / 3 by linarith]
    norm_num [Short]

private theorem short_four {z : ℝ} (hl : -1 / 2 ≤ z) (hr : z ≤ 1 / 2)
    {m : ℤ} (hm : 4 * z = m) : Short z := by
  have ml : (-2 : ℤ) ≤ m := by exact_mod_cast (show (-2 : ℝ) ≤ m by linarith)
  have mr : m ≤ 2 := by exact_mod_cast (show (m : ℝ) ≤ 2 by linarith)
  interval_cases m <;> norm_num at hm
  · rw [show z = -1 / 2 by linarith]
    norm_num [Short]
  · rw [show z = -1 / 4 by linarith]
    norm_num [Short]
  · exact Or.inl (by linarith)
  · rw [show z = 1 / 4 by linarith]
    norm_num [Short]
  · rw [show z = 1 / 2 by linarith]
    norm_num [Short]

private theorem small_rep (hx : Small x) : ∃ a : ℤ, Short (x - a) := by
  obtain ⟨a, ha, ha'⟩ := shift_interval x (-1 / 2)
  refine ⟨a, ?_⟩
  rcases hx with ⟨m, hm⟩ | ⟨m, hm⟩
  · apply short_three ha (by linarith) (m := m - 3 * a)
    push_cast
    linarith
  · apply short_four ha (by linarith) (m := m - 4 * a)
    push_cast
    linarith

private theorem box_a (ht : IsTest W) (hx : |x| ≤ 1 / 5) (hy : |y| ≤ 3 / 20) : W x y := by
  rcases ht with rfl | rfl
  · exact box_W1 hx hy (by norm_num)
  · exact box_W2 hx hy (by norm_num) (by norm_num)

private theorem box_b (ht : IsTest W) (hx : |x| ≤ 3 / 20) (hy : |y| ≤ 1 / 5) : W x y := by
  rcases ht with rfl | rfl
  · exact box_W1 hx hy (by norm_num)
  · exact box_W2 hx hy (by norm_num) (by norm_num)

private theorem box_c (ht : IsTest W) (hx : |x| ≤ 1 / 10) (hy : |y| ≤ 245 / 1000) : W x y := by
  rcases ht with rfl | rfl
  · exact box_W1 hx hy (by norm_num)
  · exact box_W2 hx hy (by norm_num) (by norm_num)

/-- For the middle range of first coordinates we split the negative
semiaxis at -2/5, using a wrapped copy of the first center below it. -/
private theorem cover_nonneg (ht : IsTest W) (hx : Short x) (hp : 0 ≤ x)
    (hy : Band y) (h0 : ¬ (x = 0 ∧ y = 0))
    (hs : ¬ (|x| = 1 / 2 ∧ |y| = 1 / 2)) : Cover W x y := by
  have hyb : |y| ≤ 1 / 2 := by
    rcases hy with rfl | ⟨_, h⟩ | h
    · norm_num
    · linarith
    · exact h.le
  obtain ⟨yl, yr⟩ := abs_le.mp hyb
  have hyq (hn : y ≠ 0) : 1 / 4 ≤ |y| := by
    rcases hy with h | ⟨h, _⟩ | h
    · exact (hn h).elim
    · exact h
    · linarith
  unfold Short at hx
  rw [abs_of_nonneg hp] at hx hs
  rcases hx with rfl | ⟨xl, xr⟩ | rfl
  · have hq := hyq (fun h => h0 ⟨rfl, h⟩)
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hq
      refine ⟨1, by decide, by decide, 0, 0, ?_⟩
      push_cast
      exact box_a ht (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos h] at hq
      refine ⟨4, by decide, by decide, -1, -2, ?_⟩
      push_cast
      exact box_a ht (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · by_cases h : y ≤ -2 / 5
    · refine ⟨1, by decide, by decide, 0, -1, ?_⟩
      push_cast
      apply box_b ht <;> rw [abs_le] <;> constructor <;> linarith
    by_cases k : y ≤ 0
    · refine ⟨2, by decide, by decide, 0, -1, ?_⟩
      push_cast
      apply box_b ht <;> rw [abs_le] <;> constructor <;> linarith
    have hq := hyq (lt_of_not_ge k).ne'
    rw [abs_of_pos (lt_of_not_ge k)] at hq
    refine ⟨1, by decide, by decide, 0, 0, ?_⟩
    push_cast
    apply box_a ht <;> rw [abs_le] <;> constructor <;> linarith
  · have hq : |y| ≤ 4 / 9 := by
      rcases hy with rfl | ⟨_, h⟩ | h
      · norm_num
      · exact h
      · exact (hs ⟨rfl, h⟩).elim
    obtain ⟨yl', yr'⟩ := abs_le.mp hq
    rcases le_total y 0 with h | h
    · refine ⟨2, by decide, by decide, 0, -1, ?_⟩
      push_cast
      exact box_c ht (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · refine ⟨3, by decide, by decide, 0, -1, ?_⟩
      push_cast
      exact box_c ht (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem cover_band (ht : IsTest W) (hx : Short x) (hy : Band y)
    (h0 : ¬ (x = 0 ∧ y = 0)) (hs : ¬ (|x| = 1 / 2 ∧ |y| = 1 / 2)) :
    Cover W x y := by
  rcases le_total 0 x with hp | hp
  · exact cover_nonneg ht hx hp hy h0 hs
  · apply Cover.neg ht
    apply cover_nonneg ht _ (neg_nonneg.mpr hp)
    · simpa [Band] using hy
    · simpa using h0
    · simpa only [abs_neg] using hs
    · simpa [Short] using hx

/-- First coordinate of order at most four, second coordinate placed. -/
theorem second_hit (ht : IsTest W) (hx : Small x) (hy : Placed y) (hne : Away x y) :
    Hit W x y := by
  obtain ⟨a, ha⟩ := small_rep hx
  obtain ⟨b, hb, hb'⟩ := hy
  have hy' : 1 / 4 ≤ |y - (b : ℝ)| ∧ |y - (b : ℝ)| ≤ 4 / 9 := by
    rw [abs_of_pos (by linarith : 0 < y - (b : ℝ))]
    exact ⟨by linarith, hb'⟩
  refine Cover.hit (Cover.shift (a := a) (b := b) ?_) hne
  apply cover_band ht ha (Or.inr (Or.inl hy'))
  · rintro ⟨_, h⟩
    linarith
  · rintro ⟨_, h⟩
    linarith

private theorem integral_half {a : ℤ} (h : |x - (a : ℝ)| = 1 / 2) :
    Integral (x - 1 / 2) := by
  rcases le_total 0 (x - (a : ℝ)) with hp | hp
  · rw [abs_of_nonneg hp] at h
    exact ⟨a, by linarith⟩
  · rw [abs_of_nonpos hp] at h
    exact ⟨a - 1, by push_cast; linarith⟩

private theorem cover_small (ht : IsTest W) (hx : Small x) (hy : Small y)
    (h0 : ¬ (Integral x ∧ Integral y))
    (hs : ¬ (Integral (x - 1 / 2) ∧ Integral (y - 1 / 2))) : Cover W x y := by
  obtain ⟨a, ha⟩ := small_rep hx
  obtain ⟨b, hb⟩ := small_rep hy
  have hy' : Band (y - b) := by
    rcases hb with h | ⟨h, k⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, by linarith⟩)
    · exact Or.inr (Or.inr h)
  refine Cover.shift (a := a) (b := b) (cover_band ht ha hy' ?_ ?_)
  · exact fun ⟨h, k⟩ => h0 ⟨⟨a, sub_eq_zero.mp h⟩, ⟨b, sub_eq_zero.mp k⟩⟩
  · exact fun ⟨h, k⟩ => hs ⟨integral_half h, integral_half k⟩

/-! ### Orders and placement arithmetic -/

private theorem integral_iff {z : ℝ} : Integral z ↔ (z : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [Integral, zsmul_eq_mul, mul_one, eq_comm]

private theorem integral_sub_iff {z w : ℝ} :
    Integral (z - w) ↔ (z : UnitAddCircle) = (w : UnitAddCircle) := by
  rw [integral_iff, AddCircle.coe_sub, sub_eq_zero]

private theorem order_dvd_iff {z : ℝ} {m : ℕ} :
    addOrderOf (z : UnitAddCircle) ∣ m ↔ Integral (m * z) := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, integral_iff, ← AddCircle.coe_nsmul, nsmul_eq_mul]

private theorem integral_coprime {m n : ℕ} (h : m.Coprime n)
    (hm : Integral (m * x)) (hn : Integral (n * x)) : Integral x := by
  have hd := Nat.dvd_gcd (order_dvd_iff.mpr hm) (order_dvd_iff.mpr hn)
  rw [h.gcd_eq_one, order_dvd_iff] at hd
  simpa using hd

private theorem Small.integral (h : Small x) (hx : Integral (5 * x)) : Integral x := by
  rcases h with h | h
  · exact integral_coprime (m := 3) (n := 5) (by decide) (by simpa) (by simpa)
  · exact integral_coprime (m := 4) (n := 5) (by decide) (by simpa) (by simpa)

private theorem Small.mul (h : Small x) (u : ℕ) : Small (u * x) := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    exact ⟨u * k, by push_cast; rw [← hk]; ring⟩
  · right
    exact ⟨u * k, by push_cast; rw [← hk]; ring⟩

/-- Both small orders. The statement even allows different small primes. -/
theorem small_hit (ht : IsTest W) (hx : Small x) (hy : Small y)
    (h0 : ¬ (Integral x ∧ Integral y))
    (hs : ¬ (Integral (x - 1 / 2) ∧ Integral (y - 1 / 2))) : Hit W x y :=
  (cover_small ht hx hy h0 hs).hit fun h => h0 ⟨hx.integral h.1, hy.integral h.2⟩

private theorem coprime_mod {n u v : ℕ} (h : u ≡ v [MOD n]) (hv : v.Coprime n) :
    u.Coprime n := h.gcd_eq.trans hv.gcd_eq_one

private theorem frac_smul (n a : ℕ) :
    (((a : ℝ) / n : ℝ) : UnitAddCircle) = a • (((1 : ℝ) / n : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- Every primitive numerator can be attained by a unit on the coordinate order. -/
theorem unit_to_fraction {z : UnitAddCircle} {m c : ℕ}
    (hz : addOrderOf z = m) (hm : 0 < m) (hc : c.Coprime m) :
    ∃ u : ℕ, u.Coprime m ∧ u • z = (((c : ℝ) / m : ℝ) : UnitAddCircle) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  obtain ⟨a, _, ha, he⟩ := (AddCircle.addOrderOf_eq_pos_iff hm).mp hz
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_of_coprime c ha hm.ne'
  have hc' : u * a ≡ c [MOD m] := by rw [mul_comm]; exact hu
  refine ⟨u, (Nat.coprime_mul_iff_left.mp (coprime_mod hc' hc)).1, ?_⟩
  rw [mul_one, frac_smul] at he
  rw [← he, frac_smul, ← mul_smul, nsmul_eq_nsmul_iff_modEq, AddCircle.addOrderOf_period_div hm]
  exact hc'

private theorem short_list {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hl : 5 ≤ p ^ e) (hu : p ^ e < 23) :
    p ^ e = 7 ∨ p ^ e = 8 ∨ p ^ e = 9 ∨ p ^ e = 11 ∨
    p ^ e = 13 ∨ p ^ e = 16 ∨ p ^ e = 17 ∨ p ^ e = 19 := by
  rcases e with _ | _ | e
  · norm_num at hl
  · rw [pow_one] at hl hu ⊢
    interval_cases p <;> norm_num at hp <;> norm_num at hp5 <;> norm_num
  have hsq := Nat.pow_le_pow_right hp.pos (show 2 ≤ e + 1 + 1 by omega)
  have hp' : p ≤ 4 := by nlinarith
  have he : e ≤ 2 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right hp.pos (show 5 ≤ e + 1 + 1 by omega)
    have hl' := Nat.pow_le_pow_left hp.two_le 5
    omega
  have h23 : p = 2 ∨ p = 3 := by
    have := hp.two_le
    interval_cases p <;> norm_num at hp <;> norm_num
  rcases h23 with rfl | rfl <;> interval_cases e <;> norm_num at hl <;> norm_num at hu <;> norm_num

/-- The numerator table below 23, and the consecutive-integers argument above.
The bounds are written with integer coefficients. -/
theorem placement_numerator {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hm : 5 ≤ p ^ e) :
    ∃ c : ℕ, c.Coprime (p ^ e) ∧ 16 * p ^ e ≤ 45 * c ∧ 9 * c ≤ 4 * p ^ e := by
  by_cases hs : p ^ e < 23
  · generalize h : p ^ e = m
    have hlist := short_list hp hp5 hm hs
    rw [h] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨8, by decide⟩
  let c := (16 * p ^ e + 44) / 45
  by_cases hd : p ∣ c
  · have hn : ¬p ∣ c + 1 := fun h => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hd).mpr h))
    exact ⟨c + 1, hp.coprime_pow_of_not_dvd hn, by unfold c; omega, by unfold c; omega⟩
  · exact ⟨c, hp.coprime_pow_of_not_dvd hd, by unfold c; omega, by unfold c; omega⟩

/-- A coordinate killed by the joint prime power either has order at most four
or can be placed by a multiplier coprime to the entire joint prime power. -/
theorem small_or_place {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hx : Integral ((p ^ e : ℕ) * x)) :
    Small x ∨ ∃ u : ℕ, u.Coprime (p ^ e) ∧ Placed (u * x) := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (order_dvd_iff.mpr hx)
  have hpos := pow_pos hp.pos k
  by_cases hs : p ^ k ≤ 4
  · left
    have hd : p ^ k ∣ 3 ∨ p ^ k ∣ 4 := by
      generalize p ^ k = m at hpos hs ⊢
      interval_cases m <;> decide
    rw [← hk, order_dvd_iff, order_dvd_iff] at hd
    simpa [Small] using hd
  right
  obtain ⟨c, hc, hcl, hcu⟩ := placement_numerator hp hp5 (show 5 ≤ p ^ k by omega)
  obtain ⟨u, hu, he⟩ := unit_to_fraction hk hpos hc
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => hs (by simp [h])
  refine ⟨u, ((Nat.coprime_pow_right_iff hkpos u p).mp hu).pow_right e, ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at he
  obtain ⟨a, ha⟩ := integral_sub_iff.mpr he
  refine ⟨a, ?_⟩
  rw [show (u : ℝ) * x - a = (c : ℝ) / (p ^ k : ℕ) by linarith]
  have hpos' : 0 < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpos
  have hl : 16 * ((p ^ k : ℕ) : ℝ) ≤ 45 * c := by exact_mod_cast hcl
  have hr : 9 * (c : ℝ) ≤ 4 * ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hcu
  exact ⟨(le_div_iff₀ hpos').mpr (by linarith), (div_le_iff₀ hpos').mpr (by linarith)⟩

private theorem away_mul {m u : ℕ} (hm : Nat.Coprime 5 m) (hu : u.Coprime m)
    (hx : Integral (m * x)) (hy : Integral (m * y)) (h0 : ¬ (Integral x ∧ Integral y)) :
    Away (u * x) (u * y) := by
  have hc : Nat.Coprime (5 * u) m := Nat.coprime_mul_iff_left.mpr ⟨hm, hu⟩
  rintro ⟨a, b⟩
  apply h0
  exact ⟨integral_coprime hc (by simpa [mul_assoc] using a) hx,
    integral_coprime hc (by simpa [mul_assoc] using b) hy⟩

/-- Part I §2 on real lifts. No assumption of exact joint order is needed. -/
theorem prime_pow_hit (ht : IsTest W) {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hx : Integral ((p ^ e : ℕ) * x)) (hy : Integral ((p ^ e : ℕ) * y))
    (h0 : ¬ (Integral x ∧ Integral y))
    (hs : ¬ (Integral (x - 1 / 2) ∧ Integral (y - 1 / 2))) :
    ∃ u : ℕ, u.Coprime (p ^ e) ∧ Hit W (u * x) (u * y) := by
  have hc : Nat.Coprime 5 (p ^ e) :=
    ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr hp5).symm.pow_right e
  rcases small_or_place hp hp5 hx with sx | ⟨u, hu, h⟩
  · rcases small_or_place hp hp5 hy with sy | ⟨u, hu, h⟩
    · exact ⟨1, Nat.coprime_one_left _, by simpa using small_hit ht sx sy h0 hs⟩
    · exact ⟨u, hu, second_hit ht (sx.mul u) h (away_mul hc hu hx hy h0)⟩
  · exact ⟨u, hu, first_hit ht h (away_mul hc hu hx hy h0)⟩

/-! ### From the geometric hit to the spectral exclusion -/

/-- The two primitive multipliers may be chosen independently. The moduli
only have to annihilate the two summands. -/
theorem orbit_crt {S : Set Torus} (ho : Orbit S) {t h : Torus} (hmem : t + h ∈ S)
    {m n a u : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (ht : m • t = 0) (hh : n • h = 0) (ha : a.Coprime m) (hu : u.Coprime n) :
    a • t + u • h ∈ S := by
  obtain ⟨r, hrt, hrh⟩ := Nat.chineseRemainder hc a u
  have hr : r.Coprime (m * n) :=
    Nat.coprime_mul_iff_right.mpr ⟨coprime_mod hrt ha, coprime_mod hrh hu⟩
  have hkill : (m * n) • (t + h) = 0 := by
    have hmt : (m * n) • t = 0 := by rw [mul_comm, mul_smul, ht, smul_zero]
    rw [smul_add, hmt, mul_smul, hh, smul_zero, zero_add]
  have hrt' : r • t = a • t :=
    nsmul_eq_nsmul_iff_modEq.mpr (hrt.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht))
  have hrh' : r • h = u • h :=
    nsmul_eq_nsmul_iff_modEq.mpr (hrh.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hh))
  have hmem' := ho _ hmem _ (mul_pos hm hn) hkill r hr
  rwa [smul_add, hrt', hrh'] at hmem'

private theorem line_centers {t : Torus} (ht : Line 1 t) (hne : t ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 4) :
    ∃ a : ℕ, a.Coprime 5 ∧
      a • t.1 = -(((j : ℝ) / 5 : ℝ) : UnitAddCircle) ∧
      a • t.2 = -((2 * (j : ℝ) / 5 : ℝ) : UnitAddCircle) := by
  have ht2 : t.2 = t.1 + t.1 := by simpa only [mul_one, two_zsmul] using ht.2
  have hne' : t.1 ≠ 0 := fun hz => hne (Prod.ext hz (by rw [ht2, hz, zero_add]; rfl))
  have horder : addOrderOf (-t.1) = 5 := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [addOrderOf_neg]
    exact addOrderOf_eq_prime ht.1 hne'
  have hjc : j.Coprime 5 := by interval_cases j <;> decide
  obtain ⟨a, ha, he⟩ := unit_to_fraction horder (by decide) hjc
  rw [smul_neg, Nat.cast_ofNat] at he
  have he' := neg_eq_iff_eq_neg.mp he
  refine ⟨a, ha, he', ?_⟩
  rw [ht2, smul_add, he', ← neg_add, ← AddCircle.coe_add,
    show (j : ℝ) / 5 + j / 5 = 2 * j / 5 by ring]

private theorem coe_displacement (x d : ℝ) (u : ℕ) (k : ℤ) :
    (((u : ℝ) * x - d - k : ℝ) : UnitAddCircle) =
      -(d : UnitAddCircle) + u • (x : UnitAddCircle) := by
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := integral_iff.mp ⟨k, rfl⟩
  rw [AddCircle.coe_sub, AddCircle.coe_sub, hk, sub_zero, ← nsmul_eq_mul,
    AddCircle.coe_nsmul, sub_eq_add_neg, add_comm]

private theorem isTest_W (b : Bool) :
    IsTest (fun x y : ℝ => !₂[x, y] ∈ PlaneGap.W b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem spectral_shift_plus {S : Set Torus} {b : Bool} (ho : Orbit S) (hh : Hole b S)
    {t h : Torus} (ht : Line 1 t) (hne : t ≠ 0) {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hprim : PrimaryAt p h) (hh0 : h ≠ 0) (hmem : t + h ∈ S) : h = star := by
  by_contra hs
  obtain ⟨e, he⟩ := hprim
  have h5 : (5 : ℕ) • t = 0 := by
    refine Prod.ext ht.1 ?_
    change (5 : ℕ) • t.2 = 0
    rw [ht.2, smul_comm, ht.1, smul_zero]
  have hc : Nat.Coprime 5 (p ^ e) :=
    ((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr hp5).symm.pow_right e
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective h.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective h.2
  have hxy : ((x : UnitAddCircle), (y : UnitAddCircle)) = h := Prod.ext hx hy
  have hx' : Integral ((p ^ e : ℕ) * x) := by
    rw [← order_dvd_iff, addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    exact congrArg Prod.fst he
  have hy' : Integral ((p ^ e : ℕ) * y) := by
    rw [← order_dvd_iff, addOrderOf_dvd_iff_nsmul_eq_zero, hy]
    exact congrArg Prod.snd he
  have h0 : ¬ (Integral x ∧ Integral y) := by
    rintro ⟨ax, ay⟩
    exact hh0 (hxy.symm.trans (Prod.ext (integral_iff.mp ax) (integral_iff.mp ay)))
  have hstar : ¬ (Integral (x - 1 / 2) ∧ Integral (y - 1 / 2)) := by
    rintro ⟨ax, ay⟩
    exact hs (hxy.symm.trans (Prod.ext (integral_sub_iff.mp ax) (integral_sub_iff.mp ay)))
  obtain ⟨u, hu, j, hj, hj', k, l, hnonzero, hw⟩ :=
    prime_pow_hit (isTest_W b) hp hp5 hx' hy' h0 hstar
  obtain ⟨a, ha, ha₁, ha₂⟩ := line_centers ht hne hj hj'
  have hspectral := orbit_crt ho hmem (by decide) (pow_pos hp.pos e) hc h5 he ha hu
  have hz := hh _ _ (by
    rw [coe_displacement, coe_displacement, ← ha₁, ← ha₂, hx, hy]
    exact hspectral) hw
  exact hnonzero.elim (fun hn => hn hz.1) (fun hn => hn hz.2)

/-- Reflection carries the other line to the first and preserves each test. -/
private def reflectY : Torus →+ Torus where
  toFun t := (t.1, -t.2)
  map_zero' := by simp
  map_add' s t := by simp [add_comm]

private theorem reflectY_twice (t : Torus) : reflectY (reflectY t) = t := by
  change (t.1, - -t.2) = t
  rw [neg_neg]

private theorem reflectY_ne {t : Torus} (ht : t ≠ 0) : reflectY t ≠ 0 := by
  intro h
  apply ht
  rw [← reflectY_twice t, h, map_zero]

private theorem reflectY_star : reflectY star = star := by
  refine Prod.ext rfl ?_
  change -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_neg, ← integral_sub_iff]
  exact ⟨-1, by norm_num⟩

private theorem reflectY_orbit {S : Set Torus} (ho : Orbit S) : Orbit (reflectY ⁻¹' S) := by
  intro t ht n hn he a ha
  change reflectY (a • t) ∈ S
  rw [map_nsmul]
  apply ho (reflectY t) ht n hn _ a ha
  rw [← map_nsmul, he, map_zero]

private theorem reflectY_hole {S : Set Torus} {b : Bool} (hh : Hole b S) :
    Hole b (reflectY ⁻¹' S) := by
  intro x y hmem hw
  have hw' : !₂[x, -y] ∈ PlaneGap.W b := by
    cases b
    · change W1 x y at hw
      change W1 x (-y)
      simpa [W1] using hw
    · change W2 x y at hw
      change W2 x (-y)
      simpa [W2] using hw
  have hmem' : ((x : UnitAddCircle), ((-y : ℝ) : UnitAddCircle)) ∈ S := hmem
  simpa using hh x (-y) hmem' hw'

/-- Part I §2, equation (1). For either orientation and either test, a
nontrivial primary shift by a prime other than five must be the double half. -/
theorem spectral_shift {S : Set Torus} {b : Bool} (ho : Orbit S) (hh : Hole b S)
    {t h : Torus} (ht : Lines t) (hne : t ≠ 0) {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hprim : PrimaryAt p h) (hh0 : h ≠ 0) (hmem : t + h ∈ S) : h = star := by
  rcases ht with ht | ht
  · exact spectral_shift_plus ho hh ht hne hp hp5 hprim hh0 hmem
  have ht' : Line 1 (reflectY t) := by
    refine ⟨ht.1, ?_⟩
    change -t.2 = (2 * (1 : ℤ)) • t.1
    rw [ht.2, mul_neg_one, neg_smul, neg_neg, mul_one]
  have hprim' : PrimaryAt p (reflectY h) := by
    obtain ⟨k, hk⟩ := hprim
    exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  have hmem' : reflectY t + reflectY h ∈ reflectY ⁻¹' S := by
    change reflectY (reflectY t + reflectY h) ∈ S
    rwa [map_add, reflectY_twice, reflectY_twice]
  have hs := spectral_shift_plus (reflectY_orbit ho) (reflectY_hole hh) ht'
    (reflectY_ne hne) hp hp5 hprim' (reflectY_ne hh0) hmem'
  rw [← reflectY_twice h, hs, reflectY_star]

end PlaneGap.Translate
