-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PlaneGap.FourierGrid
public import PlaneGap.Identification

@[expose] public section
noncomputable section
namespace PlaneGap
open MeasureTheory Filter Set
open scoped FourierTransform ENNReal RealInnerProductSpace ContDiff

open SliceGeometry

theorem derive_slices (coord : CoordinatesInput) (finite : AlphabetInput)
    (occ : OccupationInput) (restriction : RestrictionInput)
    (origin : ∀ (g : Plane) (z : ℂ), z ≠ 0 → (∀ k l, g k l = z) → (0 : Torus) ∈ spectrum g) :
    SliceInput := by
  intro X G h hs hp ε he
  obtain ⟨_,_,_,_,hbin,hfull⟩ := occ X G h hs
  have level := (restriction X G h hs).2 hp ε
  refine ⟨fun t ht _ => SliceGeometry.first hfull he ((level 1 t).mp ht),?_,?_⟩
  · intro hone i j
    obtain ⟨⟨I,hcov⟩,⟨P⟩⟩ := finite _ (mode_finite X G ε 1 hbin)
    exact single_star P (hcov.dense coord isClosed_singleton hone) i j
  · rintro ⟨z,hz,hconst⟩
    exact SliceGeometry.second hfull he ((level 2 0).mp (origin _ z hz hconst))

/-- Matching recovers the full coset in each plane. The orthonormal
change of coordinates identifies the checkerboard directly. -/
theorem classification (planar : ∀ g, Binary g → NearTest g → Classified g)
    (large : LargeInput) (ci : GridSetupInput) (slice : SliceInput) : FiveConclusion := by
  intro X G h
  rcases le_total 6 (G.w 3) with hs | hs
  · obtain ⟨hx,hw⟩ := large X G h hs
    exact ⟨hx,Or.inl hw⟩
  obtain ⟨b,hp⟩ := setup ci h hs
  have hclass (i j : ℤ) := planar _ (hp i j).1 (hp i j).2
  have hd := doubled_slice slice Mesh.lift Mesh.half_bound h b hclass
  obtain ⟨ha,hb,hc,hs'⟩ := Ellipse.doubled_cost_forces b.ha b.hab b.hbc b.hcs hs
    b.prod b.hc b.lo b.hi hd
  have hw : G.w = ![1,1,5,5] := by
    funext i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hs'
  obtain ⟨ε,hε,hne⟩ := HighMode.exists_coeff_ne_zero HighMode.primitive (hclass 0 0)
  obtain ⟨hcost,hpar,_⟩ := slice X G h hs (fun i j => (hclass i j).periodTen) ε hε
  have hv := hpar fun t ht ht' => forced_half Mesh.lift Mesh.half_bound b ht' (hcost t ht ht')
  obtain ⟨r,hf⟩ := Matching.align X G ε hε hclass rootTen HighMode.primitive hne hv
  exact ⟨Identification.identify X G h.2.1 h.2.2.2 hw ε r hε hf,Or.inr hw⟩

end PlaneGap
