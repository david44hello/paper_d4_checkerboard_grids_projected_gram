-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.Discrepancy
public import PlaneGap.Tail
public import PlaneGap.EnergyInvariant

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

theorem fixed_detection {φ : ℕ → E → ℝ} {θ : ℝ} {B : Event}
    (h : WeightedCompact φ θ) (hd : Detects B) :
    ∃ n : ℕ, ∀ Y, Periodic Y → TestFailure θ B Y →
      ENNReal.ofReal ((n+1:ℝ)⁻¹) ≤ WeightedTests φ n Y := by
  by_contra! hn
  choose Y hp hf hsmall using hn
  obtain ⟨σ,X,_,hx,hy,hup,hgood⟩ := h Y hp hsmall
  have hcheck := hd.1 _ X hx hy (fun i => (hf (σ i)).1)
  obtain ⟨i,hg,hin⟩ := ((hgood hcheck).and (hd.2 _ _ hcheck hup)).exists
  rcases (hf (σ i)).2 with hbad | ⟨p,hp',hout⟩
  · exact hbad hg
  · exact hout (hin p hp')

theorem recurrence_transfer (recurrence : RecurrenceInput) : BroadInput := by
  obtain ⟨φ,θ,_,_,hc,hpath⟩ := recurrence
  intro A B r hr ha hb hm hd
  obtain ⟨n,hn⟩ := fixed_detection hc hd
  obtain ⟨c,c₂,c₃,C₁,C₂,T₀,hc,h₂,h₃,h₁,hcases⟩ := hpath A B r hr ha hb hm n hn
  obtain ⟨C,hC,htail⟩ := Tail.path_bounds c c₂ c₃ C₁ C₂ h₂ h₃ h₁
  apply Tail.broad_of_cases (T₀ := T₀) hc hC
  intro X hx t S ht hT hS hrec hbad
  apply htail _ S (by positivity) hS
  apply hcases X hx t S ht hT hS hrec
  · exact hbad.imp_right fun h => ⟨h.1,h.2.1⟩
  · intro hi
    rcases hbad with hlt | hper
    · exact hlt.ne (EnergyInvariant.energy_isometry X hx hi t ht)
    · exact hper.2.2 hi

end PlaneGap
