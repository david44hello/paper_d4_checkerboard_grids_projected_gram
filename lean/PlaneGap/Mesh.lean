-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

@[expose] public section
noncomputable section
namespace PlaneGap.Mesh

theorem half_bound (z : UnitAddCircle) : ‖z‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period 1 (x := z) one_ne_zero

private theorem norm_small {x : ℝ} (hx : |x| ≤ 1/2) :
    ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hx)

private theorem representative (z : UnitAddCircle) :
    ∃ x : ℝ, (x : UnitAddCircle) = z ∧ ‖z‖ ≤ x ∧ x ≤ 1 - ‖z‖ := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
  refine ⟨x, rfl, ?_⟩
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min, Int.fract_eq_self.mpr hx]
  exact ⟨min_le_left _ _, le_sub_comm.mpr (min_le_right _ _)⟩

-- In the open middle fifth, the only tenth root is the half.
private theorem tenth {z : UnitAddCircle} (hz : 2/5 < ‖z‖) (h : 10 • z = 0) :
    z = ↑(1/2 : ℝ) := by
  obtain ⟨x, hx, h₁, h₂⟩ := representative z
  rw [← hx, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  norm_num [zsmul_eq_mul, nsmul_eq_mul] at hk
  have h4 : (4 : ℤ) < k := by exact_mod_cast (show (4 : ℝ) < k by linarith)
  have h6 : k < (6 : ℤ) := by exact_mod_cast (show (k : ℝ) < 6 by linarith)
  have hk5 : k = 5 := by omega
  rw [hk5] at hk
  norm_num at hk
  rw [← hx, show x = 1/2 by linarith]

private theorem shift_bound {z w : UnitAddCircle} (hz : 2/5 < ‖z‖) (hw : 1/5 ≤ ‖w‖) :
    ‖z - w‖ ≤ 2/5 := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := representative z
  obtain ⟨y, hy, hy₁, hy₂⟩ := representative w
  have h : |x - y| ≤ 2/5 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← hx, ← hy, ← AddCircle.coe_sub, norm_small (h.trans (by norm_num))]
  exact h

-- Up to a half turn, multiplying a centered representative scales its norm exactly.
private theorem norm_multiple (z : UnitAddCircle) (k : ℕ) (hk : (k : ℝ) * ‖z‖ ≤ 1/2) :
    ‖k • z‖ = (k : ℝ) * ‖z‖ := by
  let x := AddCircle.equivIco (1 : ℝ) (-(1/2)) z
  have hx : (x.val : UnitAddCircle) = z := AddCircle.coe_equivIco
  have hs : |x.val| ≤ 1/2 :=
    abs_le.mpr ⟨x.property.1, x.property.2.le.trans (by norm_num)⟩
  rw [← hx, norm_small hs] at hk
  have h : |(k : ℝ) * x.val| ≤ 1/2 := by rwa [abs_mul, Nat.abs_cast]
  rw [← hx, ← AddCircle.coe_nsmul, nsmul_eq_mul, norm_small h, norm_small hs,
    abs_mul, Nat.abs_cast]

private theorem large_multiple {z : UnitAddCircle} (hz : z ≠ 0) :
    ∃ k : ℕ, 1/5 ≤ ‖k • z‖ := by
  by_cases h : 1/5 ≤ ‖z‖
  · exact ⟨1, by simpa using h⟩
  have hpos := norm_pos_iff.mpr hz
  let k := ⌈(1/5) / ‖z‖⌉₊
  have hlo : 1/5 ≤ (k : ℝ) * ‖z‖ := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hhi : (k : ℝ) * ‖z‖ < 1/5 + ‖z‖ := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (1/5) / ‖z‖ by positivity)
    have hm := mul_lt_mul_of_pos_right hc hpos
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hm
  exact ⟨k, by rwa [norm_multiple z k (by linarith)]⟩

-- The opposite shifts have multipliers summing to 2 modulo p.
-- Both are odd, so even at p = 2 at least one is a unit.
private theorem unit_shift {p m : ℕ} (hp : p.Prime) (hm : 10 ∣ m)
    {w : UnitAddCircle} (hw : w ≠ 0) (hpw : p • w = 0) :
    ∃ j : ℕ, (1 + j * m).Coprime (p * m) ∧ 1/5 ≤ ‖j • w‖ := by
  obtain ⟨k, hk⟩ := large_multiple hw
  have unit (j : ℕ) (hj : ¬p ∣ 1 + j * m) : (1 + j * m).Coprime (p * m) :=
    (hp.coprime_iff_not_dvd.mpr hj).symm.mul_right (by simp)
  by_cases hd : p ∣ 1 + k * m
  · let l := p.pred * k
    have hl : l + k = p * k := by
      unfold l
      rw [← Nat.succ_mul, Nat.succ_pred_eq_of_pos hp.pos]
    have hnd : ¬p ∣ 1 + l * m := by
      intro hd'
      have hs := dvd_add hd' hd
      rw [show 1 + l * m + (1 + k * m) = 2 + p * (k * m) by
        rw [← mul_assoc, ← hl, add_mul]
        omega] at hs
      have hp2 := (Nat.dvd_add_left (dvd_mul_right p (k * m))).mp hs
      have hpm := hp2.trans ((show 2 ∣ 10 by norm_num).trans hm)
      exact hp.not_dvd_one ((Nat.dvd_add_left (hpm.mul_left k)).mp hd)
    have hneg : l • w = -(k • w) := by
      rw [eq_neg_iff_add_eq_zero, ← add_nsmul, hl, mul_nsmul, hpw, smul_zero]
    exact ⟨l, unit l hnd, by rwa [hneg, norm_neg]⟩
  · exact ⟨k, unit k hd, hk⟩

/-- A unit congruent to one modulo ten moves any torsion phase other than a half
within two fifths of zero, while remaining a unit for the full modulus. -/
theorem lift : ∀ (z : UnitAddCircle) (n : ℕ), 0 < n → 10 ∣ n → n • z = 0 →
    z ≠ ↑(1/2 : ℝ) → ∃ a : ℕ, a.Coprime n ∧ a % 10 = 1 ∧ ‖a • z‖ ≤ 2/5 := by
  intro z n hn h10 hz hhalf
  by_cases hs : ‖z‖ ≤ 2/5
  · exact ⟨1, by simp, rfl, by simpa using hs⟩
  have hbig := lt_of_not_ge hs
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases heq : 10 = n
    · subst n
      exact (hhalf (tenth hbig hz)).elim
    obtain ⟨p, hp, hpn, hm⟩ := Nat.exists_prime_and_dvd_and_dvd_div h10 heq
    let m := n / p
    have hpm : p * m = n := Nat.mul_div_cancel' hpn
    rw [← hpm]
    by_cases hw : m • z = 0
    · -- Descend and, if necessary, add one period to restore coprimality at p.
      obtain ⟨a, ha, ha10, haz⟩ := ih m (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos) hm hw
      by_cases hpa : p ∣ a
      · have hpa' : ¬p ∣ a + m := by
          intro h
          have hpm' := (Nat.dvd_add_right hpa).mp h
          exact hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd hpa hpm' : p ∣ 1)
        refine ⟨a + m, (hp.coprime_iff_not_dvd.mpr hpa').symm.mul_right
          (Nat.coprime_add_self_left.mpr ha), ?_, ?_⟩
        · rw [Nat.add_mod, ha10, Nat.mod_eq_zero_of_dvd hm]
        · rwa [add_nsmul, hw, add_zero]
      · exact ⟨a, (hp.coprime_iff_not_dvd.mpr hpa).symm.mul_right ha, ha10, haz⟩
    · have hpw : p • (m • z) = 0 := by rw [← mul_nsmul', hpm, hz]
      obtain ⟨j, hj, hjw⟩ := unit_shift hp hm hw hpw
      refine ⟨1 + j * m, hj, ?_, ?_⟩
      · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hm.mul_left j)]
      · rw [add_nsmul, one_nsmul, mul_nsmul', ← sub_neg_eq_add]
        exact shift_bound hbig (by rwa [norm_neg])

end PlaneGap.Mesh
