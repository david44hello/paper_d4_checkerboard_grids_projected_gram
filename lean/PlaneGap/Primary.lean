-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

/-!
# The five-primary restriction (I §1)

We work with real lifts, subtracting arbitrary integers from either coordinate.
The period in the hypotheses need not be the exact order.
-/

@[expose] public section

noncomputable section

namespace PlaneGap.Primary

/-- The closed disk of squared radius 1/15 and the four diagonal test points. -/
def SmallTest (u v : ℝ) : Prop :=
  u ^ 2 + v ^ 2 ≤ 1 / 15 ∨ (|u| = 1 / 5 ∧ |v| = 1 / 5)

/-- Only the origin may meet the test set under multiplication by units at five. -/
def Avoids (x y : ℝ) : Prop :=
  ∀ n : ℤ, ¬ 5 ∣ n → ∀ i j : ℤ,
    SmallTest (n * x - i) (n * y - j) → n * x - i = 0 ∧ n * y - j = 0

variable {x y : ℝ}

theorem Avoids.swap (h : Avoids x y) : Avoids y x := by
  intro n hn i j ht
  apply And.symm
  apply h n hn j i
  simpa only [SmallTest, add_comm, and_comm] using ht

private theorem primeFive : Prime (5 : ℤ) := by norm_num

private theorem Avoids.mul_shift (h : Avoids x y) {n : ℤ} (hn : ¬ 5 ∣ n) (i j : ℤ) :
    Avoids (n * x - i) (n * y - j) := by
  intro k hk a b
  have hkn : ¬ 5 ∣ k * n := fun hd => (primeFive.dvd_or_dvd hd).elim hk hn
  have hx : (k : ℝ) * (n * x - i) - a = ((k * n : ℤ) : ℝ) * x - (k * i + a : ℤ) := by
    push_cast
    ring
  have hy : (k : ℝ) * (n * y - j) - b = ((k * n : ℤ) : ℝ) * y - (k * j + b : ℤ) := by
    push_cast
    ring
  rw [hx, hy]
  exact h (k * n) hkn (k * i + a) (k * j + b)

private theorem Avoids.neg_right (h : Avoids x y) : Avoids x (-y) := by
  intro n hn i j
  have hy : (n : ℝ) * (-y) - j = -((n : ℝ) * y - ((-j : ℤ) : ℝ)) := by
    push_cast
    ring
  rw [hy]
  simpa only [SmallTest, neg_sq, abs_neg, neg_eq_zero] using h n hn i (-j)

private theorem Avoids.center (h : Avoids x y) :
    Avoids x |y - round y| := by
  have ht : Avoids x (y - round y) := by
    simpa using h.mul_shift (n := 1) (by decide) 0 (round y)
  rcases le_total 0 (y - round y) with hp | hn
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn]
    exact ht.neg_right

private theorem disk_of_bounds {u v : ℝ} (a b : ℝ) (hs : a ^ 2 + b ^ 2 ≤ 1 / 15)
    (hu : -a ≤ u ∧ u ≤ a) (hv : -b ≤ v ∧ v ≤ b) : u ^ 2 + v ^ 2 ≤ 1 / 15 :=
  (add_le_add (sq_le_sq' hu.1 hu.2) (sq_le_sq' hv.1 hv.2)).trans hs

/- A full-order first coordinate at 1/m with m ≥ 25 is impossible,
   without any order hypothesis on the second coordinate. -/
private theorem no_small_coordinate (h : Avoids x y) (hx : 0 < x) (hx' : x ≤ 1 / 25) :
    False := by
  let t := |y - round y|
  have ht : 0 ≤ t := abs_nonneg _
  have ht' : t ≤ 1 / 2 := abs_sub_round y
  have outside (n j : ℤ) (hn : ¬ 5 ∣ n) (hp : 0 < n) :
      ¬ ((n : ℝ) * x) ^ 2 + ((n : ℝ) * t - j) ^ 2 ≤ 1 / 15 := by
    intro hin
    have htest : SmallTest ((n : ℝ) * x - (0 : ℤ)) (n * t - j) :=
      Or.inl (by simpa using hin)
    have hz := (h.center n hn 0 j htest).1
    simp only [Int.cast_zero, sub_zero] at hz
    exact (mul_pos (Int.cast_pos.mpr hp) hx).ne' hz
  have h₁ := outside 1 0 (by decide) (by decide)
  have h₂ := outside 2 1 (by decide) (by decide)
  have h₃ := outside 3 1 (by decide) (by decide)
  have h₄ := outside 4 1 (by decide) (by decide)
  norm_num only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, one_mul, sub_zero] at h₁ h₂ h₃ h₄
  have lo : 1 / 4 < t := by
    by_contra! htlo
    apply h₁
    apply disk_of_bounds (1 / 25) (1 / 4) (by norm_num) <;> constructor <;> linarith
  have hi : t < 2 / 5 := by
    by_contra! hthi
    apply h₂
    apply disk_of_bounds (2 / 25) (1 / 5) (by norm_num) <;> constructor <;> linarith
  rcases le_total t (3 / 10) with hleft | hright
  · apply h₄
    apply disk_of_bounds (4 / 25) (1 / 5) (by norm_num) <;> constructor <;> linarith
  · apply h₃
    apply disk_of_bounds (3 / 25) (1 / 5) (by norm_num) <;> constructor <;> linarith

/- Bézout puts a coordinate of exact order 5^(e+1) at 1/5^(e+1).
   Retain the congruence for transporting the order-five calculation back. -/
private theorem normalize {e : ℕ} {a : ℤ} (h : Avoids x y)
    (hx : (5 : ℝ) ^ (e + 1) * x = a) (ha : ¬ 5 ∣ a) :
    ∃ n : ℤ, n * a ≡ 1 [ZMOD 5] ∧ Avoids (1 / 5 ^ (e + 1)) (n * y) := by
  have hc : IsCoprime a ((5 : ℤ) ^ (e + 1)) :=
    (primeFive.coprime_iff_not_dvd.mpr ha).symm.pow_right
  obtain ⟨n, k, he⟩ := hc
  have hna : n * a ≡ 1 [ZMOD 5] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨k * 5 ^ e, ?_⟩
    rw [pow_succ] at he
    linear_combination -he
  have hn : ¬ 5 ∣ n := by
    intro hd
    have hbad := hna.symm.trans (dvd_mul_of_dvd_left hd a).modEq_zero_int
    exact (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 5]) hbad
  have hnx : (n : ℝ) * x - ((-k : ℤ) : ℝ) = 1 / 5 ^ (e + 1) := by
    apply (eq_div_iff (by positivity : (5 : ℝ) ^ (e + 1) ≠ 0)).mpr
    rw [Int.cast_neg]
    have he' : (n : ℝ) * a + k * 5 ^ (e + 1) = 1 := by exact_mod_cast he
    linear_combination he' + (n : ℝ) * hx
  refine ⟨n, hna, ?_⟩
  have h' := h.mul_shift hn (-k) 0
  rwa [hnx, Int.cast_zero, sub_zero] at h'

/-- A single coordinate with a five-power period already has period five. -/
theorem Avoids.five_integral (h : Avoids x y) {e : ℕ}
    (hx : ∃ a : ℤ, (5 : ℝ) ^ e * x = a) : ∃ a : ℤ, 5 * x = a := by
  induction e with
  | zero =>
    obtain ⟨a, hxa⟩ := hx
    simp only [pow_zero, one_mul] at hxa
    exact ⟨5 * a, by simp [hxa]⟩
  | succ e ih =>
    cases e with
    | zero => simpa using hx
    | succ e =>
      obtain ⟨a, hxa⟩ := hx
      by_cases ha : 5 ∣ a
      · obtain ⟨b, rfl⟩ := ha
        apply ih
        refine ⟨b, ?_⟩
        rw [pow_succ] at hxa
        push_cast at hxa
        linarith only [hxa]
      · obtain ⟨_, _, h'⟩ := normalize h hxa ha
        exfalso
        apply no_small_coordinate h' (by positivity)
        apply one_div_le_one_div_of_le (by norm_num)
        calc
          (25 : ℝ) = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ (e + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/- With the first coordinate at 1/5, residues 0, 1, -1 in the second
   coordinate hit the disk or a diagonal point. -/
private theorem normalized_fifth {b : ℤ} (h : Avoids (1 / 5) y) (hy : 5 * y = b) :
    b ≡ 2 [ZMOD 5] ∨ b ≡ -2 [ZMOD 5] := by
  let j := (b + 2) / 5
  have hbad : ¬ SmallTest (1 / 5) (y - j) := by
    intro ht
    have hz := (h 1 (by decide) 0 j (by simpa using ht)).1
    norm_num at hz
  have hyj : y - j = ((b - 5 * j : ℤ) : ℝ) / 5 := by
    push_cast
    linarith only [hy]
  have hc : b - 5 * j = 2 ∨ b - 5 * j = -2 ∨ b - 5 * j = 0 ∨
      b - 5 * j = 1 ∨ b - 5 * j = -1 := by
    dsimp [j]
    omega
  rcases hc with hr | hr | hr | hr | hr
  · exact Or.inl (Int.modEq_iff_add_fac.mpr ⟨j, by omega⟩).symm
  · exact Or.inr (Int.modEq_iff_add_fac.mpr ⟨j, by omega⟩).symm
  all_goals
    exfalso
    apply hbad
    rw [hyj, hr]
    norm_num [SmallTest]

private theorem fifth_grid_unit {a b : ℤ} (h : Avoids x y)
    (hx : 5 * x = a) (hy : 5 * y = b) (ha : ¬ 5 ∣ a) :
    b ≡ 2 * a [ZMOD 5] ∨ b ≡ -2 * a [ZMOD 5] := by
  obtain ⟨n, hna, h'⟩ := normalize (e := 0) h (by simpa using hx) ha
  have hny : 5 * ((n : ℝ) * y) = ((n * b : ℤ) : ℝ) := by
    push_cast
    rw [mul_left_comm, hy]
  have undo (c : ℤ) (hc : n * b ≡ c [ZMOD 5]) : b ≡ c * a [ZMOD 5] := by
    calc
      b = 1 * b := by ring
      _ ≡ n * a * b [ZMOD 5] := hna.symm.mul_right _
      _ = n * b * a := by ring
      _ ≡ c * a [ZMOD 5] := hc.mul_right _
  exact (normalized_fifth (by simpa using h') hny).imp (undo 2) (undo (-2))

/-- At period five the only surviving directions are the two slopes ±2. -/
theorem fifth_grid {a b : ℤ} (hx : 5 * x = a) (hy : 5 * y = b) (h : Avoids x y) :
    b ≡ 2 * a [ZMOD 5] ∨ b ≡ -2 * a [ZMOD 5] := by
  by_cases ha : 5 ∣ a
  · by_cases hb : 5 ∣ b
    · exact Or.inl (hb.modEq_zero_int.trans (dvd_mul_of_dvd_right ha 2).zero_modEq_int)
    · have hs := fifth_grid_unit h.swap hy hx hb
      simp only [Int.modEq_iff_dvd] at hs ⊢
      omega
  · exact fifth_grid_unit h hx hy ha

/-- The five-primary restriction, including the case of period one. -/
theorem five_primary {e : ℕ} (hx : ∃ a : ℤ, (5 : ℝ) ^ e * x = a)
    (hy : ∃ b : ℤ, (5 : ℝ) ^ e * y = b) (h : Avoids x y) :
    ∃ a b : ℤ, 5 * x = a ∧ 5 * y = b ∧ (b ≡ 2 * a [ZMOD 5] ∨ b ≡ -2 * a [ZMOD 5]) := by
  obtain ⟨a, hxa⟩ := h.five_integral hx
  obtain ⟨b, hyb⟩ := h.swap.five_integral hy
  exact ⟨a, b, hxa, hyb, fifth_grid hxa hyb h⟩

/-- Variant with an explicit natural-number period. -/
theorem five_primary_of_period {m e : ℕ} (hm : m = 5 ^ e)
    (hx : ∃ a : ℤ, (m : ℝ) * x = a) (hy : ∃ b : ℤ, (m : ℝ) * y = b) (h : Avoids x y) :
    ∃ a b : ℤ, 5 * x = a ∧ 5 * y = b ∧ (b ≡ 2 * a [ZMOD 5] ∨ b ≡ -2 * a [ZMOD 5]) := by
  subst m
  push_cast at hx hy
  exact five_primary hx hy h

/-! ### Passing between the real lifts and the spectrum -/

theorem SmallTest.mem_W {b : Bool} (h : SmallTest x y) : !₂[x, y] ∈ W b := by
  have hboth : x ^ 2 + y ^ 2 ≤ 2 / 25 ∧ 9 * x ^ 2 + 15 * y ^ 2 ≤ 1 := by
    rcases h with hd | ⟨hx, hy⟩
    · constructor <;> linarith [sq_nonneg x]
    · rw [← sq_abs x, ← sq_abs y, hx, hy]
      norm_num
  cases b
  · exact hboth.1
  · refine ⟨?_, hboth.2⟩
    change x ^ 2 + y ^ 2 ≤ 17 / 200
    linarith [hboth.1]

/- Orbit uses natural multipliers. Reduce an integer modulo the given period. -/
private theorem orbit_int {S : Set Torus} (ho : Orbit S) {t : Torus} (ht : t ∈ S)
    {m : ℕ} (hm : 0 < m) (hmt : m • t = 0) {n : ℤ} (hn : IsCoprime n (m : ℤ)) :
    n • t ∈ S := by
  let a := (n % (m : ℤ)).toNat
  have he : (a : ℤ) + m * (n / m) = n := by
    dsimp only [a]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.emod_add_mul_ediv _ _
  have ha : a.Coprime m := by
    rw [← he] at hn
    exact hn.of_add_mul_left_left.natCoprime
  rw [← he, add_smul, mul_comm (m : ℤ), mul_smul, natCast_zsmul, natCast_zsmul,
    hmt, smul_zero, add_zero]
  exact ho t ht m hm hmt a ha

private theorem coe_zero_iff_integer (u : ℝ) :
    (u : UnitAddCircle) = 0 ↔ ∃ a : ℤ, u = a := by
  rw [AddCircle.coe_eq_zero_iff]
  exact exists_congr fun a => by rw [zsmul_eq_mul, mul_one, eq_comm]

private theorem period_iff {m : ℕ} :
    m • (x : UnitAddCircle) = 0 ↔ ∃ a : ℤ, (m : ℝ) * x = a := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, coe_zero_iff_integer]

private theorem coe_mul_shift (n i : ℤ) (u : ℝ) :
    ((n * u - i : ℝ) : UnitAddCircle) = n • (u : UnitAddCircle) := by
  rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul,
    (coe_zero_iff_integer _).mpr ⟨i, rfl⟩, sub_zero]

private theorem avoids_of_orbit {S : Set Torus} {b : Bool} (ho : Orbit S) (hh : Hole b S)
    (ht : ((x : UnitAddCircle), (y : UnitAddCircle)) ∈ S) {e : ℕ}
    (hp : (5 : ℕ) ^ e • ((x : UnitAddCircle), (y : UnitAddCircle)) = 0) :
    Avoids x y := by
  intro n hn i j hu
  have hc : IsCoprime n (((5 : ℕ) ^ e : ℕ) : ℤ) := by
    push_cast
    exact (primeFive.coprime_iff_not_dvd.mpr hn).symm.pow_right
  refine hh _ _ ?_ hu.mem_W
  rw [coe_mul_shift, coe_mul_shift]
  exact orbit_int ho ht (by positivity) hp hc

private theorem coe_slope {a d c : ℤ} (hx : 5 * x = a) (hy : 5 * y = d)
    (hc : d ≡ c * a [ZMOD 5]) : (y : UnitAddCircle) = c • (x : UnitAddCircle) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hc.symm
  have hk' : (d : ℝ) = c * a + 5 * k := by exact_mod_cast hk
  rw [← hy, ← hx] at hk'
  rw [← sub_eq_zero, ← AddCircle.coe_zsmul, ← AddCircle.coe_sub, coe_zero_iff_integer,
    zsmul_eq_mul]
  exact ⟨k, by linarith only [hk']⟩

/-- Every five-primary spectral point lies on one of the two fifth-grid lines. -/
theorem spectral_primary {S : Set Torus} {b : Bool} (ho : Orbit S) (hh : Hole b S)
    {t : Torus} (ht : t ∈ S) (hp : PrimaryAt 5 t) : Lines t := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨u, v⟩ := t
  obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico u
  obtain ⟨y, _, rfl⟩ := AddCircle.eq_coe_Ico v
  have hx : (5 : ℕ) ^ e • (x : UnitAddCircle) = 0 := congrArg Prod.fst he
  have hy : (5 : ℕ) ^ e • (y : UnitAddCircle) = 0 := congrArg Prod.snd he
  obtain ⟨a, d, ha, hd, hdir⟩ := five_primary_of_period (e := e) rfl
    (period_iff.mp hx) (period_iff.mp hy) (avoids_of_orbit ho hh ht he)
  have h5 : (5 : ℕ) • (x : UnitAddCircle) = 0 :=
    period_iff.mpr ⟨a, by simpa using ha⟩
  rcases hdir with hpos | hneg
  · exact Or.inl ⟨h5, by simpa using coe_slope ha hd hpos⟩
  · exact Or.inr ⟨h5, by simpa using coe_slope ha hd hneg⟩

private theorem line_finite (ε : ℤ) : {t : Torus | Line ε t}.Finite := by
  have hf : {z : UnitAddCircle | (5 : ℕ) • z = 0}.Finite :=
    AddCircle.finite_torsion (1 : ℝ) (by decide)
  refine (hf.image (fun z => (z, (2 * ε) • z))).subset ?_
  intro t ht
  exact ⟨t.1, ht.1, Prod.ext rfl ht.2.symm⟩

/-- Both lines are images of the finite five-torsion subgroup of the circle. -/
theorem lines_finite : {t : Torus | Lines t}.Finite :=
  (line_finite 1).union (line_finite (-1))

end PlaneGap.Primary
