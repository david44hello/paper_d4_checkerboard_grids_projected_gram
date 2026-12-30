-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

/-!
# The parity quotient and sharpness (III §2)

The common period `n` may be larger than the order of the image under `T`.
All multipliers are units modulo this original period.
-/

@[expose] public section

noncomputable section

namespace PlaneGap.Quotient

/-- First closed test set. -/
def W1 (x y : ℝ) : Prop := x ^ 2 + y ^ 2 ≤ 2 / 25

/-- Second closed test set. -/
def W2 (x y : ℝ) : Prop :=
  x ^ 2 + y ^ 2 ≤ 17 / 200 ∧ 9 * x ^ 2 + 15 * y ^ 2 ≤ 1

def half : UnitAddCircle := ↑(1 / 2 : ℝ)

/-- The two coordinates of the quotient map on the torus. -/
def T (x y : UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (x + 2 • y, 2 • x - y)

def invX (x y : ℝ) : ℝ := (x + 2 * y) / 5
def invY (x y : ℝ) : ℝ := (2 * x - y) / 5

/-- A real lift of the image gives a preimage on the torus. -/
theorem T_inv (x y : ℝ) :
    T (invX x y) (invY x y) = ((x : UnitAddCircle), (y : UnitAddCircle)) := by
  unfold T
  rw [two_nsmul, two_nsmul, ← AddCircle.coe_add, ← AddCircle.coe_add,
    ← AddCircle.coe_add, ← AddCircle.coe_sub]
  congr 2 <;> unfold invX invY <;> ring

/-- A unit modulo the common period takes a coordinate of order `m` to `1/m`. -/
theorem unit_to_reciprocal {n m : ℕ} {u : UnitAddCircle}
    (hn : 0 < n) (hu : n • u = 0) (hm : addOrderOf u = m) :
    ∃ a : ℕ, a.Coprime n ∧ a • u = ↑(1 / (m : ℝ) : ℝ) := by
  have hd : m ∣ n := hm ▸ addOrderOf_dvd_of_nsmul_eq_zero hu
  have hmpos := Nat.pos_of_dvd_of_pos hd hn
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hmpos.ne'⟩
  obtain ⟨k, _, hk, hku⟩ := (AddCircle.addOrderOf_eq_pos_iff hmpos).mp hm
  have he : ZMod.toAddCircle (k : ZMod m) = u := by
    simpa only [ZMod.toAddCircle_natCast, mul_one] using hku
  let c := ZMod.unitOfCoprime k (show k.Coprime m from hk)
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective hd c⁻¹
  refine ⟨(b : ZMod n).val, ZMod.val_coe_unit_coprime b, ?_⟩
  have hb' : ((b : ZMod n).val : ZMod m) * (k : ZMod m) = 1 := by
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hd, hb]
    exact c.inv_val
  rw [← he, ← map_nsmul, nsmul_eq_mul, hb']
  simpa only [Nat.cast_one] using (ZMod.toAddCircle_natCast (N := m) 1)

/-- The small-coordinate step includes the unit lift to the original period. -/
theorem small_coordinate {n : ℕ} {u : UnitAddCircle} (hn : 0 < n)
    (hu : n • u = 0) (hm : 4 ≤ addOrderOf u) :
    ∃ a : ℕ, a.Coprime n ∧ ∃ x : ℝ, (x : UnitAddCircle) = a • u ∧ |x| ≤ 1 / 4 := by
  obtain ⟨a, ha, he⟩ := unit_to_reciprocal hn hu rfl
  refine ⟨a, ha, _, he.symm, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)

theorem centered_lift (u : UnitAddCircle) :
    ∃ x : ℝ, (x : UnitAddCircle) = u ∧ |x| ≤ 1 / 2 := by
  let x := AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u
  refine ⟨x.val, AddCircle.coe_equivIco, abs_le.mpr ⟨x.property.1, ?_⟩⟩
  linarith [x.property.2]

private theorem unit_zero {n a : ℕ} {u : UnitAddCircle}
    (hu : n • u = 0) (ha : a.Coprime n) (he : a • u = 0) : u = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes ha (addOrderOf_dvd_of_nsmul_eq_zero he)
      (addOrderOf_dvd_of_nsmul_eq_zero hu))

private theorem neg_half : ((-(1 / 2) : ℝ) : UnitAddCircle) = half := by
  unfold half
  rw [← AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))]
  norm_num

private theorem coord_cases {n : ℕ} {u : UnitAddCircle} (hn : 0 < n) (hu : n • u = 0) :
    (∃ a : ℕ, a.Coprime n ∧ ∃ x : ℝ, (x : UnitAddCircle) = a • u ∧ |x| ≤ 1 / 4) ∨
    u = half ∨ u = ↑(1 / 3 : ℝ) ∨ u = ↑(-(1 / 3) : ℝ) := by
  have hp := Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero hu) hn
  rcases lt_or_ge (addOrderOf u) 4 with h | h
  · have hor : addOrderOf u = 1 ∨ addOrderOf u = 2 ∨ addOrderOf u = 3 := by omega
    rcases hor with h1 | h2 | h3
    · rw [AddMonoid.addOrderOf_eq_one_iff.mp h1]
      exact .inl ⟨1, Nat.coprime_one_left _, 0, by simp, by norm_num⟩
    · obtain ⟨k, hk, hg, he⟩ :=
        (AddCircle.addOrderOf_eq_pos_iff (by decide : 0 < 2)).mp h2
      right
      left
      interval_cases k <;> norm_num at he hg
      exact he.symm
    · obtain ⟨k, hk, hg, he⟩ :=
        (AddCircle.addOrderOf_eq_pos_iff (by decide : 0 < 3)).mp h3
      right
      right
      interval_cases k <;> norm_num at he hg
      · exact .inl he.symm
      · right
        rw [← AddCircle.coe_add_period (1 : ℝ) (-(1 / 3))]
        norm_num
        exact he.symm
  · exact .inl (small_coordinate hn hu h)

theorem inv_sq (x y : ℝ) :
    invX x y ^ 2 + invY x y ^ 2 = (x ^ 2 + y ^ 2) / 5 := by
  unfold invX invY
  ring

theorem common_disk {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1 / 15) :
    W1 x y ∧ W2 x y := by
  exact ⟨by unfold W1; linarith, by linarith, by linarith [sq_nonneg x]⟩

private theorem common_of_small {x y : ℝ}
    (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (h : |x| ≤ 1 / 4 ∨ |y| ≤ 1 / 4) :
    W1 (invX x y) (invY x y) ∧ W2 (invX x y) (invY x y) := by
  apply common_disk
  rw [inv_sq]
  rcases h with h | h
  · nlinarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2,
      sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2]
  · nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2,
      sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]

/-- Mixed orders with the half chosen to match the sign of the third. -/
theorem mixed_half_third :
    W1 (invX (1/2) (1/3)) (invY (1/2) (1/3)) ∧
    W2 (invX (1/2) (1/3)) (invY (1/2) (1/3)) := by
  norm_num [W1, W2, invX, invY]

theorem mixed_third_half :
    W1 (invX (1/3) (1/2)) (invY (1/3) (1/2)) ∧
    W2 (invX (1/3) (1/2)) (invY (1/3) (1/2)) := by
  norm_num [W1, W2, invX, invY]

private theorem common_neg {x y : ℝ}
    (h : W1 (invX x y) (invY x y) ∧ W2 (invX x y) (invY x y)) :
    W1 (invX (-x) (-y)) (invY (-x) (-y)) ∧ W2 (invX (-x) (-y)) (invY (-x) (-y)) := by
  rw [show invX (-x) (-y) = -invX x y by unfold invX; ring,
    show invY (-x) (-y) = -invY x y by unfold invY; ring]
  simpa only [W1, W2, neg_sq] using h

/-- The signs of two thirds need not agree. -/
theorem both_thirds {x y : ℝ} (hx : |x| = 1 / 3) (hy : |y| = 1 / 3) :
    W1 (invX x y) (invY x y) ∧ W2 (invX x y) (invY x y) := by
  apply common_disk
  rw [inv_sq, ← sq_abs x, ← sq_abs y, hx, hy]
  norm_num

/-- Unless both coordinates are halves, a primitive multiple has a centered
lift whose inverse by `T / 5` lies in *both* test sets. This includes the origin. -/
theorem exists_short_lift {n : ℕ} {u v : UnitAddCircle}
    (hn : 0 < n) (hu : n • u = 0) (hv : n • v = 0) (hh : ¬ (u = half ∧ v = half)) :
    ∃ a : ℕ, a.Coprime n ∧ ∃ x y : ℝ,
      (x : UnitAddCircle) = a • u ∧ (y : UnitAddCircle) = a • v ∧
      |x| ≤ 1 / 2 ∧ |y| ≤ 1 / 2 ∧
      W1 (invX x y) (invY x y) ∧ W2 (invX x y) (invY x y) := by
  rcases coord_cases hn hu with ⟨a, ha, x, hx, hxs⟩ | h₁
  · obtain ⟨y, hy, hys⟩ := centered_lift (a • v)
    have hx' : |x| ≤ 1 / 2 := by linarith
    exact ⟨a, ha, x, y, hx, hy, hx', hys, common_of_small hx' hys (.inl hxs)⟩
  rcases coord_cases hn hv with ⟨a, ha, y, hy, hys⟩ | h₂
  · obtain ⟨x, hx, hxs⟩ := centered_lift (a • u)
    have hy' : |y| ≤ 1 / 2 := by linarith
    exact ⟨a, ha, x, y, hx, hy, hxs, hy', common_of_small hxs hy' (.inr hys)⟩
  refine ⟨1, Nat.coprime_one_left _, ?_⟩
  simp only [one_smul]
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
  · exact (hh ⟨rfl, rfl⟩).elim
  · exact ⟨1/2, 1/3, rfl, rfl, by norm_num, by norm_num, mixed_half_third⟩
  · exact ⟨-(1/2), -(1/3), neg_half, rfl, by norm_num, by norm_num, common_neg mixed_half_third⟩
  · exact ⟨1/3, 1/2, rfl, rfl, by norm_num, by norm_num, mixed_third_half⟩
  · exact ⟨1/3, 1/3, rfl, rfl, by norm_num, by norm_num, both_thirds (by norm_num) (by norm_num)⟩
  · exact ⟨1/3, -(1/3), rfl, rfl, by norm_num, by norm_num, both_thirds (by norm_num) (by norm_num)⟩
  · exact ⟨-(1/3), -(1/2), rfl, neg_half, by norm_num, by norm_num, common_neg mixed_third_half⟩
  · exact ⟨-(1/3), 1/3, rfl, rfl, by norm_num, by norm_num, both_thirds (by norm_num) (by norm_num)⟩
  · exact ⟨-(1/3), -(1/3), rfl, rfl, by norm_num, by norm_num, both_thirds (by norm_num) (by norm_num)⟩

/-- For every unit on the original period and every real lift of its image,
the preimage under `T / 5` is zero on the torus or outside the closed window. -/
def LiftGap (W : ℝ → ℝ → Prop) (n : ℕ) (u v : UnitAddCircle) : Prop :=
  ∀ a : ℕ, a.Coprime n → ∀ x y : ℝ,
    (x : UnitAddCircle) = a • u → (y : UnitAddCircle) = a • v →
    ((invX x y : UnitAddCircle) = 0 ∧ (invY x y : UnitAddCircle) = 0) ∨
      ¬ W (invX x y) (invY x y)

/-- Geometric exclusion in the parity quotient. Only centered lifts are needed. -/
theorem parity_quotient_centered {n : ℕ} {u v : UnitAddCircle}
    (hn : 0 < n) (hu : n • u = 0) (hv : n • v = 0)
    (gap : ∀ a : ℕ, a.Coprime n → ∀ x y : ℝ,
      (x : UnitAddCircle) = a • u → (y : UnitAddCircle) = a • v →
      |x| ≤ 1 / 2 → |y| ≤ 1 / 2 →
      W1 (invX x y) (invY x y) → W2 (invX x y) (invY x y) →
      (invX x y : UnitAddCircle) = 0 ∧ (invY x y : UnitAddCircle) = 0) :
    (u = 0 ∧ v = 0) ∨ (u = half ∧ v = half) := by
  by_cases hh : u = half ∧ v = half
  · exact .inr hh
  obtain ⟨a, ha, x, y, hx, hy, hxs, hys, hw₁, hw₂⟩ := exists_short_lift hn hu hv hh
  obtain ⟨hx₀, hy₀⟩ := gap a ha x y hx hy hxs hys hw₁ hw₂
  have hT := T_inv x y
  rw [hx₀, hy₀, hx, hy] at hT
  have hz : a • u = 0 ∧ a • v = 0 := by simpa [T] using hT.symm
  exact .inl ⟨unit_zero hu ha hz.1, unit_zero hv ha hz.2⟩

/-- III §2 for either of the two closed test sets. -/
theorem parity_quotient {n : ℕ} {u v : UnitAddCircle}
    (hn : 0 < n) (hu : n • u = 0) (hv : n • v = 0)
    (gap : LiftGap W1 n u v ∨ LiftGap W2 n u v) :
    (u = 0 ∧ v = 0) ∨ (u = half ∧ v = half) := by
  apply parity_quotient_centered hn hu hv
  intro a ha x y hx hy _ _ hw₁ hw₂
  rcases gap with h | h
  · exact (h a ha x y hx hy).resolve_right (not_not.mpr hw₁)
  · exact (h a ha x y hx hy).resolve_right (not_not.mpr hw₂)

section Sharpness

/-- A point of the reciprocal subgroup in tenths has squared numerator at
least eight unless it is zero. The bound on `x + y` rules out the corners. -/
theorem endpoint_integer {x y : ℤ} (hc : (4 * x + y) % 10 = 0)
    (hs : x ^ 2 + y ^ 2 < 8) : x = 0 ∧ y = 0 := by
  have hx : -3 < x ∧ x < 3 :=
    abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg y]) (by norm_num)
  have hy : -3 < y ∧ y < 3 :=
    abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg x]) (by norm_num)
  have hxy : -4 < x + y ∧ x + y < 4 :=
    abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg (x - y)]) (by norm_num)
  have hb : -10 < 4 * x + y ∧ 4 * x + y < 10 := by omega
  have hz : 4 * x + y = 0 := by
    generalize 4 * x + y = z at hc hb ⊢
    omega
  omega

/-- No choice of integer shifts of a multiple of `(1,-4)/10` can give a
nonzero point in the open disk. -/
theorem endpoint_shift (j m n : ℤ) {x y : ℝ}
    (hx : x = (j : ℝ) / 10 + m) (hy : y = -4 * (j : ℝ) / 10 + n)
    (hs : x ^ 2 + y ^ 2 < 2 / 25) : x = 0 ∧ y = 0 := by
  have ha : ((j + 10 * m : ℤ) : ℝ) = 10 * x := by rw [hx]; push_cast; ring
  have hb : ((-4 * j + 10 * n : ℤ) : ℝ) = 10 * y := by rw [hy]; push_cast; ring
  have h : (j + 10 * m) ^ 2 + (-4 * j + 10 * n) ^ 2 < 8 := by
    have h' : ((j + 10 * m : ℤ) : ℝ) ^ 2 + ((-4 * j + 10 * n : ℤ) : ℝ) ^ 2 < 8 := by
      rw [ha, hb]
      nlinarith
    exact_mod_cast h'
  obtain ⟨ha₀, hb₀⟩ := endpoint_integer (by omega) h
  rw [ha₀, Int.cast_zero] at ha
  rw [hb₀, Int.cast_zero] at hb
  constructor <;> linarith

theorem endpoint_lift (j m n : ℤ)
    (hs : ((j : ℝ) / 10 + m) ^ 2 + (-4 * (j : ℝ) / 10 + n) ^ 2 < 2 / 25) :
    (j : ℝ) / 10 + m = 0 ∧ -4 * (j : ℝ) / 10 + n = 0 :=
  endpoint_shift j m n rfl rfl hs

theorem endpoint_disk (j m n : ℤ)
    (h : !₂[(j : ℝ) / 10 + m, -4 * (j : ℝ) / 10 + n] ∈ Disk (2 / 25)) :
    (j : ℝ) / 10 + m = 0 ∧ -4 * (j : ℝ) / 10 + n = 0 :=
  endpoint_lift j m n h.1

/-- Squared torus distance of the `j`-th multiple of the dual generator. -/
def endpointSq (j : ℕ) : ℝ :=
  ‖(((j : ℝ) / 10 : ℝ) : UnitAddCircle)‖ ^ 2 +
  ‖(((-4 * (j : ℝ)) / 10 : ℝ) : UnitAddCircle)‖ ^ 2

private theorem norm_tenth (m : ℕ) :
    ‖(((m : ℝ) / 10 : ℝ) : UnitAddCircle)‖ =
      (↑(min (m % 10) (10 - m % 10)) : ℝ) / 10 := by
  simpa only [mul_one, one_mul, Nat.cast_ofNat] using
    (AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := m) (n := 10))

private theorem endpointSq_eq (j : ℕ) :
    endpointSq j = ((↑(min (j % 10) (10 - j % 10)) : ℝ) / 10) ^ 2 +
      ((↑(min (4 * j % 10) (10 - 4 * j % 10)) : ℝ) / 10) ^ 2 := by
  have he : -4 * (j : ℝ) / 10 = -(((4 * j : ℕ) : ℝ) / 10) := by push_cast; ring
  rw [endpointSq, he, AddCircle.coe_neg, norm_neg, norm_tenth, norm_tenth]

/-- In particular the second multiple is on the boundary. -/
theorem endpoint_distances :
    endpointSq 1 = 17 / 100 ∧ endpointSq 2 = 2 / 25 ∧ endpointSq 3 = 13 / 100 ∧
    endpointSq 4 = 8 / 25 ∧ endpointSq 5 = 1 / 4 := by
  norm_num [endpointSq_eq, min_def]

/-- Equivalent lift criterion with the integer shifts left implicit. -/
theorem endpoint_torus (j : ℤ) {x y : ℝ}
    (hx : (x : UnitAddCircle) = ↑((j : ℝ) / 10 : ℝ))
    (hy : (y : UnitAddCircle) = ↑(-4 * (j : ℝ) / 10 : ℝ))
    (hs : x ^ 2 + y ^ 2 < 2 / 25) : x = 0 ∧ y = 0 := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  rw [zsmul_eq_mul, mul_one] at hm hn
  exact endpoint_shift j m n (by linarith) (by linarith) hs

theorem endpoint_binary : Binary endpoint := by
  intro k l
  unfold endpoint
  split <;> simp

theorem endpoint_sum (l : ℤ) : ∑ k ∈ Finset.range 10, endpoint k l = 1 := by
  rw [Finset.sum_eq_single ((4 * l) % 10).toNat]
  · exact ite_eq_left (by omega)
  · intro k hk hne
    rw [Finset.mem_range] at hk
    exact ite_eq_right (by omega)
  · simp only [Finset.mem_range]
    omega

theorem endpoint_mean :
    (∑ l ∈ Finset.range 10, ∑ k ∈ Finset.range 10, endpoint k l) / 100 = 1 / 10 := by
  norm_num [endpoint_sum]

/-- The two occupied sites differ by `(2,-2)`, forbidden in either orientation. -/
theorem endpoint_not_classified : ¬ Classified endpoint := by
  rintro ⟨ε, r, hε, h⟩
  have hocc (k l : ℤ) (hk : endpoint k l = 1) : (3*k + ε*l - r) % 10 = 0 := by
    by_contra hn
    rw [h k l, ite_eq_right hn] at hk
    exact zero_ne_one hk
  have h₀ := hocc 0 0 (by norm_num [endpoint])
  have h₂ := hocc 2 (-2) (by norm_num [endpoint])
  rcases hε with rfl | rfl <;> omega

end Sharpness

section Spectral

/-- Reflect the second coordinate for the negative orientation, then apply `T`. -/
def quotientMap (ε : ℤ) : Torus →+ Torus where
  toFun t := T t.1 (ε • t.2)
  map_zero' := by simp [T]
  map_add' p q := by
    simp only [T, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> abel

theorem T_eq_zero_iff (x y : UnitAddCircle) :
    T x y = 0 ↔ (5 : ℕ) • x = 0 ∧ y = 2 • x := by
  change (x + 2 • y, 2 • x - y) = ((0 : UnitAddCircle), (0 : UnitAddCircle)) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]
  have h : x + 2 • (2 • x) = 5 • x := by abel
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by rw [← h, hb, ha], hb.symm⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨h.trans ha, rfl⟩

theorem quotientMap_eq_zero_iff {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (t : Torus) :
    quotientMap ε t = 0 ↔ Line ε t := by
  change T t.1 (ε • t.2) = 0 ↔ _
  rw [T_eq_zero_iff]
  rcases hε with rfl | rfl <;> simp [Line, neg_eq_iff_eq_neg, ofNat_zsmul]

theorem quotientMap_star {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : quotientMap ε star = star := by
  have h : -half = half := by simpa only [half, AddCircle.coe_neg] using neg_half
  have hd : 2 • half = 0 := by
    rw [two_nsmul]
    simpa only [h] using neg_add_cancel half
  change T half (ε • half) = (half, half)
  rcases hε with rfl | rfl <;> simp [T, h, hd]

theorem quotientMap_inv {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (x y : ℝ) :
    quotientMap ε (↑(invX x y), ↑((ε : ℝ) * invY x y)) =
      ((x : UnitAddCircle), (y : UnitAddCircle)) := by
  change T (invX x y) (ε • (((ε : ℝ) * invY x y : ℝ) : UnitAddCircle)) = _
  rcases hε with rfl | rfl <;> simp [T_inv]

private theorem mem_window {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (b : Bool) {x y : ℝ}
    (h₁ : W1 x y) (h₂ : W2 x y) : !₂[x, (ε : ℝ) * y] ∈ W b := by
  rcases hε with rfl | rfl <;> cases b <;> simp [W] <;> first | exact h₁ | exact h₂

/-- Invariance by the line puts every lift of the quotient image back in `S`. -/
theorem lift_mem {S : Set Torus} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hinv : ∀ t ∈ S, ∀ u, Line ε u → t + u ∈ S)
    {t : Torus} (ht : t ∈ S) {x y : ℝ}
    (he : ((x : UnitAddCircle), (y : UnitAddCircle)) = quotientMap ε t) :
    ((invX x y : UnitAddCircle), (((ε : ℝ) * invY x y : ℝ) : UnitAddCircle)) ∈ S := by
  let z : Torus := (↑(invX x y), ↑((ε : ℝ) * invY x y))
  have hline : Line ε (z - t) := by
    rw [← quotientMap_eq_zero_iff hε, map_sub, sub_eq_zero]
    exact (quotientMap_inv hε x y).trans he
  simpa only [add_sub_cancel] using hinv t ht (z - t) hline

/-- III §2 on the spectrum, for either orientation and either closed test set. -/
theorem spectral_parity {S : Set Torus} {b : Bool} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ho : Orbit S) (hh : Hole b S) (hinv : ∀ t ∈ S, ∀ u, Line ε u → t + u ∈ S)
    {t : Torus} (ht : t ∈ S) (htor : ∃ n : ℕ, 0 < n ∧ n • t = 0) :
    Line ε t ∨ Line ε (t - star) := by
  obtain ⟨n, hn, hnt⟩ := htor
  have hnq : n • quotientMap ε t = 0 := by rw [← map_nsmul, hnt, map_zero]
  have hu : n • (quotientMap ε t).1 = 0 := congrArg Prod.fst hnq
  have hv : n • (quotientMap ε t).2 = 0 := congrArg Prod.snd hnq
  rw [← quotientMap_eq_zero_iff hε, ← quotientMap_eq_zero_iff hε, map_sub,
    quotientMap_star hε, sub_eq_zero, Prod.ext_iff, Prod.ext_iff]
  apply parity_quotient_centered hn hu hv
  intro a ha x y hx hy _ _ hw₁ hw₂
  have he : ((x : UnitAddCircle), (y : UnitAddCircle)) = quotientMap ε (a • t) := by
    rw [map_nsmul, hx, hy]
    rfl
  have hz := lift_mem hε hinv (ho t ht n hn hnt a ha) he
  have hxy := hh _ _ hz (mem_window hε b hw₁ hw₂)
  have hy₀ : invY x y = 0 := by
    rcases hε with rfl | rfl <;> simpa using hxy.2
  rw [hxy.1, hy₀, AddCircle.coe_zero]
  exact ⟨rfl, rfl⟩

end Spectral

end PlaneGap.Quotient
