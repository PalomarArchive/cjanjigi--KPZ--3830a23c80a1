module

public import GaussianAnalysis.MultipleIntegral.IteratedItoAux
public import GaussianAnalysis.Exponential.CylindricalSobolevIntegral
public import GaussianAnalysis.Isonormal.JointRepresentative

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace GaussianAnalysis.MultipleIntegral

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

private noncomputable def extendSection (ν : Measure Y) {s : Set Y} (hs : MeasurableSet s)
    (v : Lp ℝ 2 (ν.restrict s)) : Lp ℝ 2 ν :=
  ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp v)).toLp _

private theorem continuous_extendSection (ν : Measure Y) {s : Set Y} (hs : MeasurableSet s) :
    Continuous (extendSection ν hs) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro v w
  rw [Lp.dist_def, Lp.dist_def]
  have hev := ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp v)).coeFn_toLp
  have hew := ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp w)).coeFn_toLp
  dsimp only [extendSection]
  rw [eLpNorm_congr_ae (hev.sub hew)]
  have he : s.indicator (⇑v - ⇑w) = s.indicator (⇑v) - s.indicator (⇑w) :=
    Set.indicator_sub s _ _
  rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hs]

private theorem measurable_sections (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (f : Lp ℝ 2 (μ.prod ν)) :
    ∃ u : X → Lp ℝ 2 ν, AEStronglyMeasurable u μ ∧
      ∀ᵐ x ∂μ, (u x : Y → ℝ) =ᵐ[ν] fun y => f (x, y) := by
  classical
  have hsections : ∀ᵐ x ∂μ, MemLp (fun y => f (x, y)) 2 ν := by
    filter_upwards [(Lp.memLp f).integrable_sq.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq
      ((Lp.stronglyMeasurable f).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hx
  let S := spanningSets ν
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_spanningSets ν n
  have hfinite (n : ℕ) : IsFiniteMeasure (ν.restrict (S n)) :=
    isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
  have hrestrict (n : ℕ) :=
    @GaussianSobolev.exists_measurable_L2_sections X Y ℝ _ _ _ (ν.restrict (S n))
      (hfinite n) μ _ (fun x y => f (x, y)) (Lp.stronglyMeasurable f).aestronglyMeasurable
      (hsections.mono fun _ h => h.mono_measure Measure.restrict_le_self)
  choose v hvm hve using hrestrict
  let u (x : X) : Lp ℝ 2 ν :=
    if hx : MemLp (fun y => f (x, y)) 2 ν then hx.toLp _ else 0
  have hu : ∀ᵐ x ∂μ, (u x : Y → ℝ) =ᵐ[ν] fun y => f (x, y) := by
    filter_upwards [hsections] with x hx
    simpa only [u, dite_eq_left hx] using hx.coeFn_toLp
  refine ⟨u, ?_, hu⟩
  -- Exhaust the section space by finite measure sets and pass to the L² limit.
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (continuous_extendSection ν (hS n)).comp_aestronglyMeasurable (hvm n))
  filter_upwards [hsections, ae_all_iff.mpr hve] with x hx hv
  let g (n : ℕ) := (S n).indicator (fun y => f (x, y))
  have hg (n : ℕ) : MemLp (g n) 2 ν := hx.indicator (hS n)
  have he (n : ℕ) : extendSection ν (hS n) (v n x) = (hg n).toLp (g n) := by
    apply Lp.ext
    have hv' := (ae_restrict_iff' (hS n)).mp (hv n)
    filter_upwards [((memLp_indicator_iff_restrict (hS n)).mpr (Lp.memLp (v n x))).coeFn_toLp,
      (hg n).coeFn_toLp, hv'] with y hy hy' hyv
    change ((extendSection ν (hS n)) (v n x) : Y → ℝ) y = _
    dsimp only [extendSection]
    rw [hy, hy']
    by_cases hyS : y ∈ S n
    · simp only [g, indicator_of_mem hyS, hyv hyS]
    · simp only [g, indicator_of_notMem hyS]
  simp only [he, u, dite_eq_left hx]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hg _ hx).mpr
  apply GaussianSobolev.tendsto_eLpNorm_two_of_eventually_zero _ (fun y => f (x, y))
    (fun n => (hg n).aestronglyMeasurable.sub hx.aestronglyMeasurable) hx
  · intro n
    apply ae_of_all
    intro y
    by_cases hy : y ∈ S n
    · simp only [Pi.sub_apply, g, indicator_of_mem hy, sub_self, norm_zero, norm_nonneg]
    · simp only [Pi.sub_apply, g, indicator_of_notMem hy, zero_sub, norm_neg, le_rfl]
  · apply ae_of_all
    intro y
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
      (show y ∈ ⋃ n, S n from (iUnion_spanningSets ν).symm ▸ Set.mem_univ y)
    filter_upwards [eventually_ge_atTop n] with m hm
    have hym : y ∈ S m := monotone_spanningSets ν hm hn
    simp only [Pi.sub_apply, g, indicator_of_mem hym, sub_self]

/-- A bounded map applied section by section to a product kernel has an L²
representative with the operator norm bound. This is the section estimate for
the ordered iteration in H, OCYchaos. -/
theorem exists_applyL2Sections
    (μ : Measure X) (ν : Measure Y) (P : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite P]
    (L : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P) (f : Lp ℝ 2 (μ.prod ν)) :
    ∃ g : Lp ℝ 2 (μ.prod P), ‖g‖ ≤ ‖L‖ * ‖f‖ ∧
      ∀ᵐ x ∂μ, ∃ v : Lp ℝ 2 ν,
        (fun y => f (x, y)) =ᵐ[ν] (v : Y → ℝ) ∧
        (fun ω => g (x, ω)) =ᵐ[P] (L v : Ω → ℝ) := by
  obtain ⟨u, hum, hue⟩ := measurable_sections μ ν f
  have hn := eLpNorm_joint_l2_representative μ ν u hum (fun z => f z)
    (Lp.stronglyMeasurable f) (hue.mono fun _ h => h.symm)
  have hu : MemLp u 2 μ := by
    change eLpNorm u 2 μ < ∞
    rw [← hn]
    exact (Lp.memLp f).eLpNorm_lt_top
  -- Apply the lower-order integral as a bounded operator to each section.
  obtain ⟨r, _, hr, hre, hrbound⟩ := exists_parameterized_l2_image_provider μ P L u hu
  let g := hr.toLp r
  have hnorm : ‖g‖ ≤ ‖L‖ * ‖f‖ := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top)
      hrbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg L), ← hn] at hh
    rwa [Lp.norm_toLp, Lp.norm_def f]
  refine ⟨g, hnorm, ?_⟩
  filter_upwards [hue, hre, Measure.ae_ae_of_ae_prod hr.coeFn_toLp] with x hx hxe hg
  exact ⟨u x, hx.symm, Filter.EventuallyEq.trans hg hxe⟩

/-- The section formulas determine the L² class by Fubini, as used in H, OCYchaos. -/
theorem applyL2Sections_unique
    (μ : Measure X) (ν : Measure Y) (P : Measure Ω) [SigmaFinite P]
    (L : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P) (f : Lp ℝ 2 (μ.prod ν))
    (g h : Lp ℝ 2 (μ.prod P))
    (hg : ∀ᵐ x ∂μ, ∃ v : Lp ℝ 2 ν,
        (fun y => f (x, y)) =ᵐ[ν] (v : Y → ℝ) ∧
        (fun ω => g (x, ω)) =ᵐ[P] (L v : Ω → ℝ))
    (hh : ∀ᵐ x ∂μ, ∃ v : Lp ℝ 2 ν,
        (fun y => f (x, y)) =ᵐ[ν] (v : Y → ℝ) ∧
        (fun ω => h (x, ω)) =ᵐ[P] (L v : Ω → ℝ)) : g = h := by
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable g).measurable (Lp.stronglyMeasurable h).measurable)).mpr
  filter_upwards [hg, hh] with x hx hy
  obtain ⟨v, hv, hgv⟩ := hx
  obtain ⟨w, hw, hhw⟩ := hy
  rw [show v = w from Lp.ext (hv.symm.trans hw)] at hgv
  exact hgv.trans hhw.symm

/-- Applying a bounded map to a kernel's sections gives a bounded map on the
product L² space. In the iteration of H, OCYchaos, the operator on a section
is the preceding Wiener integral and the parameter is the final noise coordinate. -/
noncomputable def applyL2Sections
    (μ : Measure X) (ν : Measure Y) (P : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite P]
    (L : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P) :
    Lp ℝ 2 (μ.prod ν) →L[ℝ] Lp ℝ 2 (μ.prod P) := by
  let g (f : Lp ℝ 2 (μ.prod ν)) := Classical.choose (exists_applyL2Sections μ ν P L f)
  have hg (f : Lp ℝ 2 (μ.prod ν)) := Classical.choose_spec (exists_applyL2Sections μ ν P L f)
  let U : Lp ℝ 2 (μ.prod ν) →ₗ[ℝ] Lp ℝ 2 (μ.prod P) :=
    { toFun := g
      map_add' := by
        intro f₁ f₂
        change g (f₁ + f₂) = g f₁ + g f₂
        apply applyL2Sections_unique μ ν P L (f₁ + f₂) _ _ (hg _).2
        filter_upwards [(hg f₁).2, (hg f₂).2,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add f₁ f₂),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add (g f₁) (g f₂))] with x h₁ h₂ hf hgx
        obtain ⟨v, hv, hgv⟩ := h₁
        obtain ⟨w, hw, hgw⟩ := h₂
        refine ⟨v + w, (Filter.EventuallyEq.trans hf (hv.add hw)).trans (Lp.coeFn_add v w).symm, ?_⟩
        rw [map_add]
        exact (Filter.EventuallyEq.trans hgx (hgv.add hgw)).trans (Lp.coeFn_add (L v) (L w)).symm
      map_smul' := by
        intro c f
        change g (c • f) = c • g f
        apply applyL2Sections_unique μ ν P L (c • f) _ _ (hg _).2
        filter_upwards [(hg f).2, Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f),
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c (g f))] with x hx hf hgx
        obtain ⟨v, hv, hgv⟩ := hx
        refine ⟨c • v, (Filter.EventuallyEq.trans hf (hv.const_smul c)).trans (Lp.coeFn_smul c v).symm, ?_⟩
        rw [map_smul]
        exact (Filter.EventuallyEq.trans hgx (hgv.const_smul c)).trans (Lp.coeFn_smul c (L v)).symm }
  exact U.mkContinuous ‖L‖ fun f => (hg f).1

/-- The section operator represents the preceding integral at almost every
terminal coordinate of the deterministic kernel, as used in H, OCYchaos. -/
theorem applyL2Sections_ae
    (μ : Measure X) (ν : Measure Y) (P : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite P]
    (L : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P) (f : Lp ℝ 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ∃ v : Lp ℝ 2 ν,
      (fun y => f (x, y)) =ᵐ[ν] (v : Y → ℝ) ∧
      (fun ω => applyL2Sections μ ν P L f (x, ω)) =ᵐ[P] (L v : Ω → ℝ) :=
  (Classical.choose_spec (exists_applyL2Sections μ ν P L f)).2

/-- The product of a last-coordinate indicator and a prefix indicator
gives a single step in the section operator for H, OCYchaos. -/
theorem applyL2Sections_indicator_prod
    (μ : Measure X) (ν : Measure Y) (P : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite P]
    (L : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 P)
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : (μ.prod ν) (A ×ˢ B) ≠ ∞) (hBf : ν B ≠ ∞) :
    let v := indicatorConstLp 2 hB hBf (1 : ℝ)
    (applyL2Sections μ ν P L
      (indicatorConstLp 2 (hA.prod hB) hf (1 : ℝ)) : X × Ω → ℝ) =ᵐ[μ.prod P]
      (A ×ˢ (Set.univ : Set Ω)).indicator (fun z => L v z.2) := by
  classical
  let v := indicatorConstLp 2 hB hBf (1 : ℝ)
  let f := indicatorConstLp 2 (hA.prod hB) hf (1 : ℝ)
  let g := applyL2Sections μ ν P L f
  change (g : X × Ω → ℝ) =ᵐ[μ.prod P]
    (A ×ˢ (Set.univ : Set Ω)).indicator (fun z => L v z.2)
  have heq : (A ×ˢ (Set.univ : Set Ω)).indicator (fun z => L v z.2) =
      fun z => if z.1 ∈ A then L v z.2 else 0 := by
    funext z
    simp only [indicator_apply, mem_prod, mem_univ, and_true]
  rw [heq]
  have hm : Measurable (fun z : X × Ω => if z.1 ∈ A then L v z.2 else 0) :=
    Measurable.ite (measurable_fst hA)
      ((Lp.stronglyMeasurable (L v)).measurable.comp measurable_snd) measurable_const
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable g).measurable hm)).mpr
  filter_upwards [applyL2Sections_ae μ ν P L f,
    Measure.ae_ae_of_ae_prod (indicatorConstLp_coeFn (p := 2)
      (hs := hA.prod hB) (hμs := hf) (c := (1 : ℝ)))] with x hx hF
  obtain ⟨u, hu, hgu⟩ := hx
  by_cases h : x ∈ A
  · have he : u = v := by
      apply Lp.ext
      filter_upwards [hu, hF, indicatorConstLp_coeFn (p := 2)
        (hs := hB) (hμs := hBf) (c := (1 : ℝ))] with y hy hfy hv
      change _ = (indicatorConstLp 2 hB hBf (1 : ℝ)) y
      rw [← hy, hfy, hv]
      simp only [indicator_apply, mem_prod, h, true_and]
    rw [he] at hgu
    filter_upwards [hgu] with ω hω
    change g (x, ω) = _ at hω
    rw [ite_eq_left h]
    exact hω
  · have he : u = 0 := by
      apply Lp.ext
      filter_upwards [hu, hF, Lp.coeFn_zero ℝ 2 ν] with y hy hfy h0
      rw [← hy, hfy, h0]
      simp only [indicator_apply, mem_prod, h, false_and, ite_false, Pi.zero_apply]
    rw [he, map_zero] at hgu
    exact hgu.trans ((Lp.coeFn_zero ℝ 2 P).trans (ae_of_all _ fun _ => (ite_eq_right h).symm))

/-- Separating the final coordinate is a measure-preserving change of
variables for the iterated integral in H, OCYchaos. -/
theorem measurePreserving_snoc {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] (k : ℕ) :
    MeasurePreserving (fun z : E × (Fin k → E) => Fin.snoc z.2 z.1)
      (ν.prod (Measure.pi fun _ : Fin k => ν)) (Measure.pi fun _ : Fin (k + 1) => ν) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) (Fin.last k)).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) (Fin.last k))
  convert h using 1
  funext z
  change Fin.snoc z.2 z.1 = @Fin.insertNth k (fun _ => E) (Fin.last k) z.1 z.2
  exact (Fin.insertNth_last' z.1 z.2).symm

end GaussianAnalysis.MultipleIntegral

end
