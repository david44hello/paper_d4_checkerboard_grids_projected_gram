-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Definitions

/-!
# Positivity and empty residue classes (III §1)

The bump is pulled back along multiplication by five. On the spectrum this
selects exactly the fifth-grid points, and its Fourier sum has a strictly
positive central weight.
-/

@[expose] public section
noncomputable section
namespace PlaneGap.Positive

private theorem bump_neighborhood {g : Plane}
    (hclosed : IsClosed (spectrum g ∩ {x | ¬ Fifth x})) :
    ∃ U : Set Torus, IsOpen U ∧ 0 ∈ U ∧
      ∀ x ∈ spectrum g, ¬ Fifth x → (5 : ℕ) • x ∉ U := by
  let A := spectrum g ∩ {x | ¬ Fifth x}
  let d : Torus → Torus := fun x => (5 : ℕ) • x
  have hd : Continuous d := continuous_id.const_smul (5 : ℕ)
  have hK : IsClosed (d '' A) := (hclosed.isCompact.image hd).isClosed
  refine ⟨(d '' A)ᶜ, hK.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx.2 he
  · intro x hx hnf hu
    exact hu ⟨x, ⟨hx, hnf⟩, rfl⟩

private theorem pairing_eq_proj {g : Plane} (P : Pairing g) (s : Finset Torus)
    (hs : ∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t)
    {f : Torus → ℂ} (hf0 : f 0 = 1)
    (hoff : ∀ x ∈ spectrum g, ¬ Fifth x → f ((5 : ℕ) • x) = 0) (k l : ℤ) :
    P.L (fun x => χ k l x * f ((5 : ℕ) • x)) = proj s P.mass k l := by
  classical
  calc
    _ = P.L (∑ t ∈ s, χ k l t • atom t) := by
      apply P.restrict
      intro x hx
      rw [Finset.sum_apply]
      by_cases hf : Fifth x
      · have hxs := (hs x).mpr ⟨hx, hf⟩
        change (5 : ℕ) • x = 0 at hf
        simp [hf, hf0, atom, mul_ite, hxs]
      · have hxs : x ∉ s := fun h => hf ((hs x).mp h).2
        simp [hoff x hx hf, atom, mul_ite, hxs]
    _ = _ := by
      rw [map_sum]
      unfold proj Pairing.mass
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]

private theorem binary_nonneg {g : Plane} (hg : Binary g) {r : ℝ} (hr : 0 ≤ r) (k l : ℤ) :
    0 ≤ ((r : ℂ) * g k l).re := by
  rcases hg k l with h | h <;> simp [h, hr]

/-- The fifth-grid projection is nonnegative and vanishes only at empty sites. -/
theorem positive (g : Plane) (hg : Binary g) (P : Pairing g) (hB : BumpFormula P)
    (s : Finset Torus) (hs : ∀ t, t ∈ s ↔ t ∈ spectrum g ∧ Fifth t)
    (hclosed : IsClosed (spectrum g ∩ {x | ¬ Fifth x})) :
    ∀ k l : ℤ, 0 ≤ (proj s P.mass k l).re ∧ (proj s P.mass k l = 0 → g k l = 0) := by
  obtain ⟨U, ho, h0, haway⟩ := bump_neighborhood hclosed
  obtain ⟨f, J, hf0, hf, hJ0, hJ, hsum⟩ := hB U ho h0
  intro k l
  have h := hsum 5 k l
  rw [pairing_eq_proj P s hs hf0 (fun x hx hn => hf _ (haway x hx hn)) k l] at h
  have hle := le_hasSum (Complex.hasSum_re h) (0, 0)
    (fun n _ => binary_nonneg hg (hJ n) _ _)
  simp only [mul_zero, add_zero] at hle
  refine ⟨(binary_nonneg hg hJ0.le k l).trans hle, fun hz => ?_⟩
  rcases hg k l with hkl | hkl
  · exact hkl
  · rw [hkl, mul_one, Complex.ofReal_re, hz, Complex.zero_re] at hle
    exact (hJ0.not_ge hle).elim

end PlaneGap.Positive
