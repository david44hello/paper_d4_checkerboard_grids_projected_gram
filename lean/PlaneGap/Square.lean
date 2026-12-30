-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic

@[expose] public section
namespace PlaneGap.Square

/-- Membership in the congruence class is membership in the translate
of the integer span of two orthogonal vectors with squared length ten. -/
theorem lattice (ε r : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (1 : ℤ) * 3 + (-3 * ε) * ε = 0 ∧
    (1 : ℤ)^2 + (-3 * ε)^2 = 10 ∧ (3 : ℤ)^2 + ε^2 = 10 ∧
    |(1 : ℤ) * ε - 3 * (-3 * ε)| = 10 ∧
    ∀ k l : ℤ, (3*k + ε*l - r) % 10 = 0 ↔
      ∃ u v : ℤ, k = u + 3*v ∧ l = ε*r - 3*ε*u + ε*v := by
  rcases hε with rfl | rfl
  · norm_num
    intro k l
    constructor
    · intro h
      refine ⟨k - 3 * ((3 * k + l - r) / 10),
        (3 * k + l - r) / 10, ?_, ?_⟩ <;> omega
    · rintro ⟨u, v, hk, hl⟩
      omega
  · norm_num
    intro k l
    constructor
    · intro h
      refine ⟨k - 3 * ((3 * k - l - r) / 10),
        (3 * k - l - r) / 10, ?_, ?_⟩ <;> omega
    · rintro ⟨u, v, hk, hl⟩
      omega
end PlaneGap.Square
