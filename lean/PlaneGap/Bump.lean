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
public import PlaneGap.Trace
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section
noncomputable section
namespace PlaneGap.Bump
open MeasureTheory Filter Set Trace
open scoped FourierTransform RealInnerProductSpace ContDiff ComplexConjugate Topology

private theorem project_continuous : Continuous project := by
  unfold project
  fun_prop

private theorem chart {U : Set (Space 2)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ W ⊆ U, IsOpen W ∧ 0 ∈ W ∧ InjOn project W := by
  obtain ⟨A, hA, h0A, hi⟩ := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isLocallyInjective 0
  let W := U ∩ {x : Space 2 | x 0 ∈ A} ∩ {x : Space 2 | x 1 ∈ A}
  have hW : IsOpen W :=
    (hU.inter (hA.preimage (show Continuous (fun x : Space 2 => x 0) by fun_prop))).inter
      (hA.preimage (show Continuous (fun x : Space 2 => x 1) by fun_prop))
  refine ⟨W, fun _ hx => hx.1.1, hW, ⟨⟨h0, h0A⟩, h0A⟩, ?_⟩
  intro x hx y hy he
  ext i
  fin_cases i
  · exact hi hx.1.2 hy.1.2 (congrArg Prod.fst he)
  · exact hi hx.2 hy.2 (congrArg Prod.snd he)

/-- A single generic bump serves both for the cutoff and for the autocorrelation. -/
private theorem bump (hp : Periodization) {U : Set (Space 2)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ (φ : Space 2 → ℂ) (b : smooth), Test U φ ∧ φ 0 = 1 ∧ b.val 0 = 1 ∧
      (∀ t ∉ project '' U, b.val t = 0) ∧ coeff b.val (0, 0) ≠ 0 ∧
      ∀ n : ℤ × ℤ, coeff b.val n = 𝓕 φ !₂[(n.1 : ℝ), (n.2 : ℝ)] := by
  obtain ⟨W, hWU, hW, h0W, hi⟩ := chart hU h0
  obtain ⟨u, hs, hc, hd, hr, hu⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hW.mem_nhds h0W)
  let φ := Complex.ofRealCLM ∘ u
  have ht : Test W φ := ⟨Complex.ofRealCLM.contDiff.comp hd, hc.comp_left rfl,
    (tsupport_comp_subset rfl _).trans hs⟩
  have hφ : φ 0 = 1 := by simp [φ, hu]
  obtain ⟨b, hb, hz, hf⟩ := hp W hW hi φ ht
  refine ⟨φ, b, ⟨ht.1, ht.2.1, ht.2.2.trans hWU⟩, hφ, (hb 0 h0W).trans hφ,
    fun t ht' => hz t (fun h => ht' (image_mono hWU h)), ?_, hf⟩
  have hu' : 0 < ∫ x, u x :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
      (fun x => (hr (mem_range_self x)).1) (hu ▸ one_ne_zero : u 0 ≠ 0)
  have hvec : !₂[((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)] = (0 : Space 2) := by
    ext i
    fin_cases i <;> simp
  rw [hf, hvec, Real.fourier_eq]
  simpa [φ, integral_complex_ofReal] using hu'.ne'

/-- The punctured open gap cannot meet the lifted spectral support. -/
theorem spectrum_gap {g : Plane} {U : Set (Space 2)} (hU : IsOpen U) (hgap : PlaneGapOn g U)
    {x : Space 2} (hx : x ∈ U) (hs : project x ∈ spectrum g) : x = 0 := by
  by_contra hn
  obtain ⟨φ, ⟨hd, hc, ht⟩, hne⟩ :=
    hs (U \ {0}) (hU.sdiff isClosed_singleton) ⟨x, ⟨hx, hn⟩, rfl⟩
  apply hne
  rw [hgap φ ⟨hd, hc, fun y hy => (ht hy).1⟩,
    image_eq_zero_of_notMem_tsupport (fun h => (ht h).2 rfl), zero_div]

theorem IsTrace.onGap {g : Plane} {D} (hD : IsTrace g D) {U : Set (Space 2)}
    (hgap : PlaneGapOn g U) : OnGap U D := by
  intro φ ht b hb
  rw [hD, ← hgap φ ht]
  exact tsum_congr fun n => congrArg (g n.1 n.2 * ·) (hb n)

/-- Restriction to the spectrum turns the cutoff into the atom at the origin. -/
theorem cutoff (hp : Periodization) {g : Plane} {D} (hD : IsTrace g D)
    {U : Set (Space 2)} (hU : IsOpen U) (h0 : 0 ∈ U) (hgap : PlaneGapOn g U) :
    ∃ c : smooth, EqOn c.val (atom 0) (spectrum g) ∧ D c = 1/10 := by
  obtain ⟨φ, b, ht, hφ, hb, hz, _, hf⟩ := bump hp hU h0
  refine ⟨b, ?_, by rw [hD.onGap hgap φ ht b hf, hφ]⟩
  intro t hs
  by_cases he : 0 = t
  · subst t
    simpa [atom] using hb
  have ho : t ∉ project '' U := by
    rintro ⟨x, hx, rfl⟩
    exact he (by rw [spectrum_gap hU hgap hx hs]; rfl)
  simpa [atom, he] using hz t ho

private theorem smooth_continuous (b : smooth) : Continuous b.val := by
  have hq : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  apply (hq.prodMap hq).continuous_comp_iff.mp
  have hc : Continuous (fun p : ℝ × ℝ => !₂[p.1, p.2]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun p : ℝ × ℝ => ![p.1, p.2]) (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hb : Smooth b.val := b.property
  exact (ContDiff.continuous hb).comp hc

private theorem chi_split (k l : ℤ) (x : Torus) :
    χ k l x = AddCircle.fourier k x.1 * AddCircle.fourier l x.2 := by
  unfold χ phase
  rw [AddCircle.toCircle_add]
  rfl

private theorem chi_continuous (k l : ℤ) : Continuous (χ k l) := by
  simp_rw [show χ k l = fun x : Torus =>
    AddCircle.fourier k x.1 * AddCircle.fourier l x.2 from funext (chi_split k l)]
  fun_prop

private theorem chi_smooth (k l : ℤ) : Smooth (χ k l) := by
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun x : Space 2 => (x i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.mp contDiff_id i)
  unfold Smooth
  simp_rw [chi_split, AddCircle.fourier_coe_apply]
  fun_prop

private theorem coeff_mode (p n : ℤ × ℤ) :
    coeff (χ p.1 p.2) n = if n = p then 1 else 0 := by
  let F (i j : ℤ) := fun x : UnitAddCircle =>
    AddCircle.fourier (-i) x * AddCircle.fourier j x
  have h (i j : ℤ) : (∫ x, F i j x ∂AddCircle.haarAddCircle) = if i = j then 1 else 0 := by
    change AddCircle.fourierCoeff (T := 1) (AddCircle.fourier j) i = _
    rw [AddCircle.fourierCoeff_fourier, Pi.single_apply]
  have he : coeff (χ p.1 p.2) n =
      ∫ x : Torus, F n.1 p.1 x.1 * F n.2 p.2 x.2 ∂haar := by
    unfold coeff
    congr 1
    funext x
    rw [chi_split, chi_split, mul_mul_mul_comm]
  rw [he, integral_prod_mul, h, h]
  by_cases h₁ : n.1 = p.1 <;> simp [Prod.ext_iff, h₁]

private theorem weighted {g : Plane} (hg : Binary g) (p : ℤ × ℤ → ℤ × ℤ)
    (a : ℤ × ℤ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    Summable (fun n => g (p n).1 (p n).2 * a n) := by
  apply ha.of_norm_bounded
  intro n
  rcases hg (p n).1 (p n).2 with h | h <;> simp [h]

/-- The Fourier series formula defines the linear trace for any binary array. -/
theorem trace_exists (habs : Absolute) {g : Plane} (hg : Binary g) :
    ∃ D, IsTrace g D := by
  have hs (b : smooth) : Summable (fun n : ℤ × ℤ => g n.1 n.2 * coeff b.val n) :=
    weighted hg id _ (habs b)
  have hi (b : smooth) (n : ℤ × ℤ) :
      Integrable (fun x => χ (-n.1) (-n.2) x * b.val x) haar :=
    ((chi_continuous _ _).mul (smooth_continuous b)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine ⟨{ toFun := fun b => ∑' n : ℤ × ℤ, g n.1 n.2 * coeff b.val n
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro b c
    rw [← (hs b).tsum_add (hs c)]
    apply tsum_congr
    intro n
    simp only [Submodule.coe_add, coeff, Pi.add_apply, mul_add, integral_add (hi b n) (hi c n)]
  · intro z b
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, coeff]
    simp_rw [mul_left_comm _ z, integral_const_mul, mul_left_comm (g n.1 n.2) z]

theorem IsTrace.modes {g : Plane} {D} (hD : IsTrace g D) : Modes g D := by
  intro k l
  refine ⟨chi_smooth k l, ?_⟩
  rw [hD]
  simp [coeff_mode (k, l)]

/-- Integrate the series against a character and collect all terms of that frequency. -/
private theorem coeff_series (p : ℤ × ℤ → ℤ × ℤ) (a : ℤ × ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (b : smooth)
    (hb : ∀ x, HasSum (fun n => a n * χ (p n).1 (p n).2 x) (b.val x)) (m : ℤ × ℤ) :
    coeff b.val m = ∑' n : p ⁻¹' {m}, a n := by
  let F := fun n x => χ (-m.1) (-m.2) x * (a n * χ (p n).1 (p n).2 x)
  have hi (n) : Integrable (F n) haar :=
    ((chi_continuous _ _).mul (continuous_const.mul (chi_continuous _ _))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂haar) := by
    simpa [F, norm_mul, χ, phase] using ha
  calc
    coeff b.val m = ∫ x, ∑' n, F n x ∂haar := by
      exact integral_congr_ae <| Eventually.of_forall fun x =>
        ((hb x).mul_left (χ (-m.1) (-m.2) x)).tsum_eq.symm
    _ = ∑' n, ∫ x, F n x ∂haar := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' n : p ⁻¹' {m}, a n := by
      rw [tsum_subtype]
      apply tsum_congr
      intro n
      have he : (∫ x, F n x ∂haar) = a n * coeff (χ (p n).1 (p n).2) m := by
        simp_rw [F, mul_left_comm _ (a n), integral_const_mul, coeff]
      rw [he, coeff_mode]
      simp [Set.indicator, eq_comm]

/-- Absolute convergence permits arbitrary repetitions and regrouping of modes. -/
theorem IsTrace.evaluates {g : Plane} {D} (hD : IsTrace g D) (hg : Binary g) :
    Evaluates g D := by
  intro p a ha b hb
  have hs := (weighted hg p a ha).hasSum
  have he : D b = ∑' n, g (p n).1 (p n).2 * a n := by
    rw [hD, ← (hs.tsum_fiberwise p).tsum_eq]
    apply tsum_congr
    intro m
    rw [coeff_series p a ha b hb, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show p n.val = m from n.property]
  rw [he]
  simpa only [mul_comm] using hs

open UnitAddTorus in
private theorem correlation_smooth (b : smooth) : Smooth (correlation b.val) := by
  let S := {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) (0 + 1)}
  have hS : S ⊆ Icc (0 : Fin 2 → ℝ) (fun _ => 0 + 1) :=
    fun _ hy => ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩
  let F := fun (x : Space 2) (y : Fin 2 → ℝ) =>
    b.val (project x + project (WithLp.toLp 2 y)) * conj (b.val (project (WithLp.toLp 2 y)))
  have hb : ContDiff ℝ ∞ (fun x : Space 2 => b.val (project x)) := b.property
  have hy : ContDiff ℝ ∞ (fun z : Space 2 × (Fin 2 → ℝ) => WithLp.toLp 2 z.2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp contDiff_snd
  have hd : ContDiff ℝ ∞ F.uncurry :=
    (hb.comp (contDiff_fst.add hy)).mul (Complex.conjCLE.contDiff.comp (hb.comp hy))
  have he (x) : correlation b.val (project x) = ∫ y in S, F x y := by
    let G := fun t : Torus => b.val (project x + t) * conj (b.val t)
    exact ((measurePreserving_finTwoArrow AddCircle.haarAddCircle).integral_comp' G).symm.trans
      (UnitAddTorus.integral_preimage (fun t => G (t 0, t 1)) (0 : Fin 2 → ℝ))
  change ContDiff ℝ ∞ (fun x => correlation b.val (project x))
  simp_rw [he]
  exact ContDiff.parametric_integral isCompact_Icc hS
    (ne_of_lt (lt_of_le_of_lt (measure_mono hS) isCompact_Icc.measure_lt_top)) hd

open UnitAddTorus in
/-- Pair-coordinate form of Parseval on Mathlib's two-dimensional torus. -/
private theorem parseval {f g : Torus → ℂ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n => conj (coeff f n) * coeff g n) (∫ t, conj (f t) * g t ∂haar) := by
  let μ := Measure.pi fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun t => f (t 0, t 1), by fun_prop⟩
  let G : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun t => g (t 0, t 1), by fun_prop⟩
  have hc (b : Torus → ℂ) (n : Fin 2 → ℤ) :
      coeff b (n 0, n 1) = mFourierCoeff (fun t => b (t 0, t 1)) n := by
    unfold coeff mFourierCoeff
    rw [← (measurePreserving_finTwoArrow AddCircle.haarAddCircle).integral_comp']
    simp only [chi_split, mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply,
      smul_eq_mul]
    rfl
  have h := hasSum_prod_mFourierCoeff (F.toLp 2 μ ℂ) (G.toLp 2 μ ℂ)
  have he : (∫ t, conj (F.toLp 2 μ ℂ t) * G.toLp 2 μ ℂ t ∂μ) =
      ∫ t, conj (f t) * g t ∂haar := by
    rw [← (measurePreserving_finTwoArrow AddCircle.haarAddCircle).integral_comp']
    apply integral_congr_ae
    filter_upwards [F.coeFn_toLp (p := 2) (𝕜 := ℂ) μ,
      G.coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with t ht ht'
    rw [ht, ht']
    rfl
  rw [← he]
  apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
  refine h.congr_fun fun n => ?_
  change conj (coeff f (n 0, n 1)) * coeff g (n 0, n 1) = _
  rw [hc, hc]
  exact congrArg₂ (fun a b : ℂ => conj a * b) (mFourierCoeff_toLp F n).symm
    (mFourierCoeff_toLp G n).symm

private theorem coeff_translate (b : Torus → ℂ) (x : Torus) (n : ℤ × ℤ) :
    coeff (fun y => b (x + y)) n = χ n.1 n.2 x * coeff b n := by
  have he (y : Torus) : χ n.1 n.2 x * χ (-n.1) (-n.2) (x + y) = χ (-n.1) (-n.2) y := by
    unfold χ phase
    rw [← Circle.coe_mul, ← AddCircle.toCircle_add]
    simp only [Prod.fst_add, Prod.snd_add, smul_add, neg_smul]
    congr 2
    abel
  unfold coeff
  rw [← integral_add_left_eq_self (μ := haar) (fun t => χ (-n.1) (-n.2) t * b t) x,
    ← integral_const_mul]
  simp_rw [← mul_assoc, he]

/-- Parseval paired with a translate gives the autocorrelation series. -/
theorem autocorrelation : Autocorrelation := by
  intro b
  refine ⟨correlation_smooth b, fun x => ?_⟩
  have h := parseval (smooth_continuous b)
    ((smooth_continuous b).comp ((continuous_const (y := x)).add continuous_id))
  unfold correlation
  simp_rw [mul_comm (b.val (x + _))]
  refine h.congr_fun fun n => ?_
  change _ = conj (coeff b.val n) * coeff (fun y => b.val (x + y)) n
  rw [coeff_translate]
  ring

/-- If the bump is supported in W, the autocorrelation is supported in W - W. -/
private theorem localize (hp : Periodization) {V : Set Torus} (hV : IsOpen V) (h0 : 0 ∈ V) :
    ∃ b : smooth, coeff b.val (0, 0) ≠ 0 ∧ ∀ x ∉ V, correlation b.val x = 0 := by
  obtain ⟨A, B, hA, hA0, hB, hB0, hAB⟩ :=
    mem_nhds_prod_iff'.mp ((hV.preimage (continuous_fst.sub continuous_snd)).mem_nhds
      (show ((0 : Torus), (0 : Torus)) ∈ (fun p : Torus × Torus => p.1 - p.2) ⁻¹' V by
        simpa using h0))
  obtain ⟨_, b, _, _, _, hz, hb, _⟩ :=
    bump hp ((hA.inter hB).preimage project_continuous) (show project 0 ∈ A ∩ B from ⟨hA0, hB0⟩)
  have hm (t) (ht : b.val t ≠ 0) : t ∈ A ∩ B := by
    by_contra hn
    apply ht
    exact hz t (fun ⟨_, hu, he⟩ => hn (he ▸ show project _ ∈ A ∩ B from hu))
  refine ⟨b, hb, fun x hx => ?_⟩
  have hzero (y : Torus) : b.val (x + y) * conj (b.val y) = 0 := by
    by_cases h₁ : b.val (x + y) = 0
    · rw [h₁, zero_mul]
    by_cases h₂ : b.val y = 0
    · simp [h₂]
    have h : x + y - y ∈ V := hAB (show (x + y, y) ∈ A ×ˢ B from ⟨(hm _ h₁).1, (hm _ h₂).2⟩)
    exact (hx (by simpa using h)).elim
  simp [correlation, hzero]

/-- Normalize the square coefficients by their total mass, computed at zero. -/
theorem normalized (hp : Periodization) (hac : Autocorrelation)
    {V : Set Torus} (hV : IsOpen V) (h0 : 0 ∈ V) :
    ∃ (f : smooth) (J : ℤ × ℤ → ℝ), f.val 0 = 1 ∧ (∀ x ∉ V, f.val x = 0) ∧
      0 < J (0, 0) ∧ (∀ n, 0 ≤ J n) ∧ HasSum J 1 ∧
      ∀ x, HasSum (fun n : ℤ × ℤ => (J n : ℂ) * χ n.1 n.2 x) (f.val x) := by
  obtain ⟨b, hb, hs⟩ := localize hp hV h0
  obtain ⟨hc, he⟩ := hac b
  let w := fun n => ‖coeff b.val n‖ ^ 2
  have hw (n) : 0 ≤ w n := sq_nonneg _
  have hw0 : 0 < w (0, 0) := pow_pos (norm_pos_iff.mpr hb) 2
  have hser (x) : HasSum (fun n : ℤ × ℤ => (w n : ℂ) * χ n.1 n.2 x) (correlation b.val x) := by
    simpa only [w, Complex.ofReal_pow, Complex.mul_conj'] using he x
  have hz : HasSum (fun n => (w n : ℂ)) (correlation b.val 0) := by
    simpa [χ, phase] using hser 0
  have hsum : Summable w := Complex.summable_ofReal.mp hz.summable
  let M := ∑' n, w n
  have hM : 0 < M := hsum.tsum_pos hw (0, 0) hw0
  have hm : correlation b.val 0 = (M : ℂ) := by
    rw [← hz.tsum_eq, ← Complex.ofReal_tsum]
  let f : smooth := (M : ℂ)⁻¹ • (⟨correlation b.val, hc⟩ : smooth)
  let J := fun n => M⁻¹ * w n
  have hf (x) : f.val x = (M : ℂ)⁻¹ * correlation b.val x := rfl
  refine ⟨f, J, ?_, ?_, mul_pos (inv_pos.mpr hM) hw0,
    fun n => mul_nonneg (inv_pos.mpr hM).le (hw n), ?_, ?_⟩
  · rw [hf, hm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hM.ne')]
  · intro x hx
    rw [hf, hs x hx, mul_zero]
  · have ht : HasSum w M := hsum.hasSum
    exact (inv_mul_cancel₀ hM.ne' : M⁻¹ * M = 1) ▸ ht.mul_left M⁻¹
  · intro x
    rw [hf]
    simpa only [J, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc] using
      (hser x).mul_left (M : ℂ)⁻¹

private theorem pull_smooth (f : smooth) (m : ℕ) (k l : ℤ) :
    Smooth (fun x => χ k l x * f.val (m • x)) := by
  have hf : Smooth f.val := f.property
  have hd : ContDiff ℝ ∞ (fun x : Space 2 => m • x) := by
    simpa only [Nat.cast_smul_eq_nsmul, id_eq] using!
      (contDiff_id (𝕜 := ℝ) (n := ∞) (E := Space 2)).const_smul (m : ℝ)
  have hcomp : Smooth (fun x => f.val (m • x)) := by
    unfold Smooth at *
    exact hf.comp hd
  exact ContDiff.mul (𝕜 := ℝ) (n := ∞) (E := Space 2) (𝔸 := ℂ) (chi_smooth k l) hcomp

private theorem chi_pull (x : Torus) (k l i j : ℤ) (m : ℕ) :
    χ k l x * χ i j (m • x) = χ (k + m * i) (l + m * j) x := by
  rw [mul_comm (m : ℤ) i, mul_comm (m : ℤ) j]
  simp only [χ, phase, add_smul, mul_smul, natCast_zsmul, Prod.smul_fst, Prod.smul_snd]
  rw [add_add_add_comm (k • x.1) (i • m • x.1) (l • x.2) (j • m • x.2),
    AddCircle.toCircle_add (k • x.1 + l • x.2)]
  rfl

/-- Translate and dilate the frequencies, also allowing the constant pullback. -/
theorem Evaluates.pull {g : Plane} {D} (he : Evaluates g D)
    {f : smooth} {J : ℤ × ℤ → ℝ} (hJ : Summable J)
    (hf : ∀ x, HasSum (fun n : ℤ × ℤ => (J n : ℂ) * χ n.1 n.2 x) (f.val x))
    (m : ℕ) (k l : ℤ) :
    ∃ h : Smooth (fun x => χ k l x * f.val (m • x)),
      HasSum (fun n : ℤ × ℤ => (J n : ℂ) * g (k + m * n.1) (l + m * n.2))
        (D ⟨fun x => χ k l x * f.val (m • x), h⟩) := by
  let p := fun n : ℤ × ℤ => (k + m * n.1, l + m * n.2)
  refine ⟨pull_smooth f m k l, he p (fun n => (J n : ℂ)) (Complex.summable_ofReal.mpr hJ).norm _ ?_⟩
  intro x
  refine ((hf (m • x)).mul_left (χ k l x)).congr_fun fun n => ?_
  rw [mul_left_comm, chi_pull]

/-- The multiplier lemma supplies annihilation. The test identity gives the atom, and ordinary
Fourier analysis gives the positive summable kernel of §III.1. -/
theorem derive (h : Input) : Trace.SmoothInput := by
  intro g hg hcover U hU h0 hgap
  obtain ⟨D, hD⟩ := trace_exists h.absolute hg
  refine ⟨D, h.annihilation g hg hcover D hD, hD.modes, cutoff h.periodization hD hU h0 hgap, ?_⟩
  intro V hV hV0
  obtain ⟨f, J, hf, hs, hJ0, hJ, hsum, he⟩ := normalized h.periodization autocorrelation hV hV0
  exact ⟨f, J, hf, hs, hJ0, hJ, hsum.summable, (hD.evaluates hg).pull hsum.summable he⟩

end PlaneGap.Bump
