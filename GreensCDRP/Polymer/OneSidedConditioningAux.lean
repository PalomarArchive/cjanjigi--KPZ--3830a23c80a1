module

public import GreensCDRP.Polymer.Provider.P2PMarkovAux
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Polymer.M2MFiniteDimLaw
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Marginal
public import GreensCDRP.Polymer.SegmentCylinderFactorizationAux

/-! Cylinder and product-integral adapters for the one-sided conditioning
argument in the proof of `prop:KMG` (PLAN-KMG, C8). -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-- In the proof of `prop:KMG` (PLAN-KMG, C8), measurable finite-coordinate
laws make the cut-dependent path law a measurable probability kernel. -/
theorem measurable_path_law_of_cylinders {A : Type*} [MeasurableSpace A]
    {s t : ℝ} (R : A → PathLaw s t)
    (hcyl : ∀ (n : ℕ) (τ : Fin n → ↥(Icc s t))
      (B : Set (Fin n → ℝ)), MeasurableSet B →
      Measurable (fun a => (R a).toMeasure ((pathGrid τ) ⁻¹' B))) :
    Measurable (fun a => (R a).toMeasure) := by
  -- Finite coordinate cylinders generate the Borel path σ-algebra.
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (ContinuousMap.borel_eq_iSup_comap_eval.trans
      (iSup_comap_eq_generateFrom_finEval (fun r (X : Path s t) => X r)))
    (isPiSystem_finEval_preimages (fun r (X : Path s t) => X r))
  rintro E ⟨n, τ, B, hB, rfl⟩
  exact hcyl n τ B hB

/-- For `prop:KMG` (PLAN-KMG, C8), it suffices to verify measurability on
strictly ordered grids containing both endpoints: every cylinder projects
from such a grid. -/
theorem measurable_path_law_of_sorted_grids {A : Type*} [MeasurableSpace A]
    {s t : ℝ} (h : s < t) (R : A → PathLaw s t)
    (hgrid : ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ →
      (τ 0).1 = s → (τ (Fin.last (k + 1))).1 = t →
      ∀ B : Set (Fin (k + 2) → ℝ), MeasurableSet B →
        Measurable (fun a => (R a).toMeasure ((pathGrid τ) ⁻¹' B))) :
    Measurable (fun a => (R a).toMeasure) := by
  classical
  apply measurable_path_law_of_cylinders
  intro n τ B hB
  obtain ⟨k, σ, hσ, hs, ht, hcover⟩ :=
    exists_sorted_path_grid s t h (Finset.univ.image τ)
  have hex (i : Fin n) : ∃ j, σ j = τ i :=
    hcover _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose ι hι using hex
  let D : Set (Fin (k + 2) → ℝ) := (fun q => fun i => q (ι i)) ⁻¹' B
  have hD : MeasurableSet D := hB.preimage
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hpreimage : (pathGrid τ) ⁻¹' B = (pathGrid σ) ⁻¹' D := by
    ext X
    simp only [mem_preimage, D, pathGrid, hι]
    rfl
  rw [hpreimage]
  exact hgrid k σ hσ (congrArg Subtype.val hs) (congrArg Subtype.val ht) D hD

/-- The conditional expectation step in the proof of `prop:KMG`
(PLAN-KMG, C8) extends a cylinder identity to every bounded Borel path test.
Here `time` lists precisely the coordinates retained after the cut. -/
theorem condExp_path_test_of_cylinders {A J : Type*} [mA : MeasurableSpace A]
    {s t : ℝ} (Q : ProbabilityMeasure A) (R : ℝ → PathLaw s t)
    (hR : Measurable (fun w => (R w).toMeasure))
    (restrict : A → Path s t) (hrestrict : Measurable restrict)
    (cut : A → ℝ) (time : J → A → ℝ) (jcut : J) (hjcut : time jcut = cut)
    (htime : ∀ j, Measurable (time j))
    (hcyl : ∀ (n : ℕ) (τ : Fin n → ↥(Icc s t))
      (B : Set (Fin n → ℝ)), MeasurableSet B →
      ∀ (m : ℕ) (σ : Fin m → J) (D : Set (Fin m → ℝ)), MeasurableSet D →
      let E := (fun X => fun i => time (σ i) X) ⁻¹' D
      (∫ X in E, ((pathGrid τ) ⁻¹' B).indicator (fun _ => (1 : ℝ))
        (restrict X) ∂Q.toMeasure) =
      ∫ X in E, ((R (cut X)).toMeasure ((pathGrid τ) ⁻¹' B)).toReal ∂Q.toMeasure)
    (F : Path s t → ℝ) (hF : Measurable F)
    (hbounded : ∃ C : ℝ, ∀ X, |F X| ≤ C) :
    let m := ⨆ j, (borel ℝ).comap (time j)
    letI : MeasurableSpace A := mA
    let f := fun X => F (restrict X)
    let g := fun w => pathExpectation (R w) F
    Integrable f Q.toMeasure ∧ (∀ w, Integrable F (R w).toMeasure) ∧
      Measurable g ∧ Integrable (fun X => g (cut X)) Q.toMeasure ∧
      condExp m Q.toMeasure f =ᵐ[Q.toMeasure] fun X => g (cut X) := by
  classical
  dsimp only
  let m := ⨆ j, (borel ℝ).comap (time j)
  let : MeasurableSpace A := mA
  have hm : m ≤ mA := iSup_le fun j => (htime j).comap_le
  have hcut : @Measurable _ _ m (borel ℝ) cut := by
    rw [← hjcut]
    exact Measurable.of_comap_le (le_iSup (fun j => (borel ℝ).comap (time j)) jcut)
  let κ : Kernel ℝ (Path s t) := ⟨fun w => (R w).toMeasure, hR⟩
  let η : Kernel A (Path s t) := ⟨fun X => (R (cut X)).toMeasure,
    hR.comp (hcut.mono hm le_rfl)⟩
  let : IsMarkovKernel η := ⟨fun X => by
    change IsProbabilityMeasure (R (cut X)).toMeasure
    infer_instance⟩
  obtain ⟨C, hC⟩ := hbounded
  have hnorm : ∀ Y, ‖F Y‖ ≤ C := fun Y => (Real.norm_eq_abs _).trans_le (hC Y)
  -- Boundedness gives all integrability claims, including the prediction.
  have hFi (w : ℝ) : Integrable F (R w).toMeasure :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hnorm)
  have htest : Integrable (fun X => F (restrict X)) Q.toMeasure :=
    Integrable.of_bound (hF.comp hrestrict).aestronglyMeasurable C
      (Eventually.of_forall fun X => hnorm (restrict X))
  have hg : Measurable (fun w => pathExpectation (R w) F) :=
    hF.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
  have hpredm := hg.comp hcut
  have hpredi : Integrable (fun X => pathExpectation (R (cut X)) F) Q.toMeasure := by
    refine Integrable.of_bound (hpredm.mono hm le_rfl).aestronglyMeasurable C ?_
    exact Eventually.of_forall fun X => by
      simpa [pathExpectation] using norm_integral_le_of_norm_le_const
        (μ := (R (cut X)).toMeasure) (Eventually.of_forall hnorm)
  let S : Set (Set A) := {E | ∃ (n : ℕ) (σ : Fin n → J)
    (D : Set (Fin n → ℝ)), MeasurableSet D ∧
      E = (fun X => fun i => time (σ i) X) ⁻¹' D}
  have hgen : m = MeasurableSpace.generateFrom S := iSup_comap_eq_generateFrom_finEval time
  -- First extend the path cylinders while keeping a retained-coordinate cylinder fixed.
  have hbasic (E : Set A) (hE : E ∈ S) :
      (∫ X in E, F (restrict X) ∂Q.toMeasure) =
        ∫ X in E, pathExpectation (R (cut X)) F ∂Q.toMeasure := by
    obtain ⟨m, σ, D, hD, rfl⟩ := hE
    refine (integral_kernel_eq_of_finEval (Q.toMeasure.restrict _)
      η restrict hrestrict (fun r (Y : Path s t) => Y r)
      ContinuousMap.borel_eq_iSup_comap_eval ?_ F hF ⟨C, hC⟩).2.2.2
    rintro E ⟨n, τ, B, hB, rfl⟩
    have hE : MeasurableSet ((pathGrid τ) ⁻¹' B) := hB.preimage
      (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    have hind (w : ℝ) :
        Integrable (((pathGrid τ) ⁻¹' B).indicator (fun _ => (1 : ℝ)))
          (R w).toMeasure := (integrable_const (1 : ℝ)).indicator hE
    have hi : Integrable (fun X => ((pathGrid τ) ⁻¹' B).indicator
        (fun _ => (1 : ℝ)) (restrict X)) Q.toMeasure := by
      exact (integrable_const (1 : ℝ)).indicator (hE.preimage hrestrict)
    have hp : Integrable (fun X => ((R (cut X)).toMeasure
        ((pathGrid τ) ⁻¹' B)).toReal) Q.toMeasure := by
      refine Integrable.of_bound
        (((Measure.measurable_coe hE).comp η.measurable).ennreal_toReal.aestronglyMeasurable)
        1 (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_le_one
    have hprob (w : ℝ) : (∫ Y, ((pathGrid τ) ⁻¹' B).indicator
        (fun _ => (1 : ℝ)) Y ∂(R w).toMeasure) =
        ((R w).toMeasure ((pathGrid τ) ⁻¹' B)).toReal := integral_indicator_one hE
    refine ⟨fun X => hind (cut X), hi.integrableOn, ?_, ?_⟩
    · change Integrable (fun X => ∫ Y, ((pathGrid τ) ⁻¹' B).indicator
        (fun _ => (1 : ℝ)) Y ∂(R (cut X)).toMeasure) _
      simp_rw [hprob]
      exact hp.integrableOn
    · change (∫ X in _, ((pathGrid τ) ⁻¹' B).indicator (fun _ => (1 : ℝ))
        (restrict X) ∂Q.toMeasure) = ∫ X in _, ∫ Y,
        ((pathGrid τ) ⁻¹' B).indicator (fun _ => (1 : ℝ)) Y ∂(R (cut X)).toMeasure ∂Q.toMeasure
      simp_rw [hprob]
      exact hcyl n τ B hB m σ D hD
  -- Then extend the retained cylinders to the coordinate-generated σ-algebra.
  have huniv : (univ : Set A) ∈ S := ⟨0, Fin.elim0, univ, MeasurableSet.univ, rfl⟩
  have hall := setIntegral_eq_of_generateFrom hm hgen
    (isPiSystem_finEval_preimages time) htest hpredi hbasic
    (by simpa only [setIntegral_univ] using hbasic univ huniv)
  refine ⟨htest, hFi, hg, hpredi, ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm htest
    (fun E _ _ => hpredi.integrableOn) (fun E hE _ => (hall E hE).symm)
    hpredm.stronglyMeasurable.aestronglyMeasurable).symm

/-- The shorter partition cancels against the cut density in the proof of
`prop:KMG` (PLAN-KMG, C8). Positivity and finiteness prevent exceptional
extended-real division cases. -/
theorem one_sided_grid_density_cancel (a b d p : ℝ≥0∞)
    (hp : p ≠ 0) (hpf : p ≠ ∞) :
    a * b / d = (b * p / d) * (a / p) := by
  simp only [div_eq_mul_inv]
  calc
    a * b * d⁻¹ = (b * d⁻¹ * a) * (p * p⁻¹) := by
      rw [ENNReal.mul_inv_cancel hp hpf, mul_one]
      ac_rfl
    _ = _ := by ac_rfl

/-- In the proof of `prop:KMG` (PLAN-KMG, C8), a prefix or suffix fiber
can be integrated using the corresponding shorter product base measure.
The base measure may include the original boundary measure. -/
theorem lmarginal_cut_grid_fiber {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] (e : κ → ι) (he : Function.Injective e)
    (q : ι → ℝ) (f : (ι → ℝ) → ℝ≥0∞) (g : (κ → ℝ) → ℝ≥0∞)
    (hg : Measurable g)
    (hfiber : ∀ q', (∀ i ∉ Finset.univ.image e, q' i = q i) → f q' = g (q' ∘ e)) :
    lmarginal ν (Finset.univ.image e) f q = ∫⁻ a, g a ∂Measure.pi (fun i => ν (e i)) := by
  have hreplace : lmarginal ν (Finset.univ.image e) f q =
      lmarginal ν (Finset.univ.image e) (fun q' => g (q' ∘ e)) q := by
    unfold lmarginal
    apply lintegral_congr
    intro a
    apply hfiber
    intro i hi
    simp only [Function.updateFinset, hi, dite_false]
  simpa only [lmarginal_univ, Function.dcomp_def] using
    hreplace.trans (lmarginal_image he Finset.univ hg q)

/-- Separating the two endpoint coordinates in `eq:m2mpoly` leaves the
interior Lebesgue product used in the proof of `prop:KMG` (PLAN-KMG, C8). -/
theorem lintegral_one_sided_endpoint_pi {k : ℕ} (μ ζ : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ζ] (f : (Fin (k + 2) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ q, f q ∂Measure.pi (fun i : Fin (k + 2) =>
      Fin.cases μ (fun j : Fin (k + 1) =>
        Fin.lastCases ζ (fun _ : Fin k => volume) j) i)) =
      ∫⁻ y, ∫⁻ x, ∫⁻ w : Fin k → ℝ,
        f (Fin.cons y (Fin.snoc w x)) ∂volume ∂ζ ∂μ := by
  let ν : Fin (k + 1) → Measure ℝ :=
    fun j => Fin.lastCases ζ (fun _ : Fin k => volume) j
  have hν : ∀ j, SigmaFinite (ν j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [ν, Fin.lastCases_last] using (inferInstance : SigmaFinite ζ)
    · simpa only [ν, Fin.lastCases_castSucc] using
        (inferInstance : SigmaFinite (volume : Measure ℝ))
  let ρ : Fin (k + 2) → Measure ℝ := Fin.cases μ ν
  have hρ : ∀ i, SigmaFinite (ρ i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (inferInstance : SigmaFinite μ)
    · exact hν j
  have hfirst := (measurePreserving_piFinSuccAbove ρ 0).symm
  have hlast := (measurePreserving_piFinSuccAbove ν (Fin.last k)).symm
  have hcons : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (k + 2) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases measurable_fst (fun j => ?_) i
    simpa only [Fin.cons_succ, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd
  have hsnoc : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      (Fin.snoc p.2 p.1 : Fin (k + 1) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using
        (measurable_fst : Measurable (fun p : ℝ × (Fin k → ℝ) => p.1))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_snd
  -- Peel off the initial coordinate and then the terminal coordinate.
  change (∫⁻ q, f q ∂Measure.pi ρ) = _
  rw [hfirst.lintegral_map_equiv f]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero', Fin.zero_succAbove]
  change (∫⁻ p : ℝ × (Fin (k + 1) → ℝ), f (Fin.cons p.1 p.2)
    ∂μ.prod (Measure.pi ν)) = _
  have hfc : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => f (Fin.cons p.1 p.2)) :=
    hf.comp hcons
  rw [lintegral_prod _ hfc.aemeasurable]
  apply lintegral_congr
  intro y
  rw [hlast.lintegral_map_equiv (fun a => f (Fin.cons y a))]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_last', Fin.succAbove_last, ν, Fin.lastCases_last, Fin.lastCases_castSucc]
  change (∫⁻ p : ℝ × (Fin k → ℝ), f (Fin.cons y (Fin.snoc p.2 p.1))
    ∂ζ.prod (volume : Measure (Fin k → ℝ))) = _
  exact lintegral_prod _ (hf.comp (hcons.comp (measurable_const.prodMk hsnoc))).aemeasurable

/-- Testing the endpoint-inclusive density `eq:m2mpoly` is an ordinary
product integral of its Green factors, as used in `prop:KMG` (PLAN-KMG, C8).
This lemma uses only the supplied marginal on the displayed grid. -/
theorem m2m_grid_lintegral_local
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) [SigmaFinite μ] [SigmaFinite ζ]
    (hPair : (μ, ζ) ∈ icmm 4) (Q : PathLaw s t)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t)
    (hgrid : ∃ hdenPos hdenFinite hpartitionField hstep,
      Q.toMeasure.map (pathGrid τ) = m2mFiniteDimLaw z β s t h μ ζ hPair τ hτ hs ht
        hdenPos hdenFinite hpartitionField hstep)
    (H : (Fin (k + 2) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ X, H (pathGrid τ X) ∂Q.toMeasure) =
      ∫⁻ y, ∫⁻ x, ∫⁻ w : Fin k → ℝ,
        (ENNReal.ofReal (∏ i : Fin (k + 1), greenFunction z β (τ i.castSucc).1
          ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.castSucc)
          (τ i.succ).1 ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i.succ)
          (hτ Fin.castSucc_lt_succ)) / measureToMeasurePartitionFunction z β s t h μ ζ) *
          H (Fin.cons y (Fin.snoc w x)) ∂volume ∂ζ ∂μ := by
  obtain ⟨hd, hf, hp, hstep, hgrid⟩ := hgrid
  have hmeas : Measurable (fun q : Fin (k + 2) → ℝ =>
      ENNReal.ofReal (∏ i : Fin (k + 1), greenFunction z β (τ i.castSucc).1
        (q i.castSucc) (τ i.succ).1 (q i.succ) (hτ Fin.castSucc_lt_succ)) /
          measureToMeasurePartitionFunction z β s t h μ ζ) := by
    refine Measurable.div ?_ measurable_const
    exact (Finset.measurable_prod _ fun i _ =>
      measurable_segment_green z β _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)).ennreal_ofReal
  -- Apply the full marginal and then separate the endpoint base measures.
  have hpathgrid : Measurable (pathGrid τ) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  rw [← lintegral_map hH hpathgrid, hgrid]
  change (∫⁻ q, H q ∂(Measure.pi _).withDensity _) = _
  simp only [greenFunction, normalizedGreen] at hmeas ⊢
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeas hH]
  exact lintegral_one_sided_endpoint_pi μ ζ _ (hmeas.mul hH)

/-- For the prefix law in `prop:KMG` (PLAN-KMG, C8), its finite-dimensional
probabilities are measurable in the terminal pin. The only input about the
chosen laws is their displayed endpoint-inclusive marginal. -/
theorem measurable_m2m_grid_dirac_right
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (μ : Measure ℝ) [SigmaFinite μ] (R : ℝ → PathLaw s t)
    (hPair : ∀ w, (μ, Measure.dirac w) ∈ icmm 4)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t)
    (hgrid : ∀ w, ∃ hdenPos hdenFinite hpartitionField hstep,
      (R w).toMeasure.map (pathGrid τ) =
        m2mFiniteDimLaw z β s t h μ (Measure.dirac w) (hPair w) τ hτ hs ht
          hdenPos hdenFinite hpartitionField hstep)
    (B : Set (Fin (k + 2) → ℝ)) (hB : MeasurableSet B) :
    Measurable (fun w => (R w).toMeasure ((pathGrid τ) ⁻¹' B)) := by
  let D : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal
    (∏ i : Fin (k + 1), greenFunction z β (τ i.castSucc).1 (q i.castSucc)
      (τ i.succ).1 (q i.succ) (hτ Fin.castSucc_lt_succ))
  have hD : Measurable D := (Finset.measurable_prod _ fun i _ =>
    measurable_segment_green z β _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)).ennreal_ofReal
  have hden : Measurable (fun w => measureToMeasurePartitionFunction z β s t h μ (Measure.dirac w)) := by
    simp only [measureToMeasurePartitionFunction, lintegral_dirac]
    exact (measurable_segment_green z β s t h
      (fun p : ℝ × ℝ => p.2) (fun p => p.1) measurable_snd measurable_fst).ennreal_ofReal.lintegral_prod_right
  have hpad : Measurable (fun p : (ℝ × ℝ) × (Fin k → ℝ) =>
      (Fin.cons p.1.2 (Fin.snoc p.2 p.1.1) : Fin (k + 2) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases measurable_fst.snd (fun j => ?_) i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.cons_succ, Fin.snoc_last] using measurable_fst.fst
    · simpa only [Fin.cons_succ, Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_snd
  have hraw : Measurable (fun p : (ℝ × ℝ) × (Fin k → ℝ) =>
      (D (Fin.cons p.1.2 (Fin.snoc p.2 p.1.1)) /
        measureToMeasurePartitionFunction z β s t h μ (Measure.dirac p.1.1)) *
        B.indicator 1 (Fin.cons p.1.2 (Fin.snoc p.2 p.1.1))) :=
    ((hD.comp hpad).div (hden.comp measurable_fst.fst)).mul
      ((measurable_const.indicator hB).comp hpad)
  have hresult : Measurable (fun a => ∫⁻ y, ∫⁻ w : Fin k → ℝ,
      (D (Fin.cons y (Fin.snoc w a)) / measureToMeasurePartitionFunction z β s t h μ (Measure.dirac a)) *
        B.indicator 1 (Fin.cons y (Fin.snoc w a)) ∂volume ∂μ) := by
    apply Measurable.lintegral_prod_right
    exact hraw.lintegral_prod_right
  -- Integrate the terminal Dirac mass in the given full-grid density.
  have hvalue (a : ℝ) : (R a).toMeasure ((pathGrid τ) ⁻¹' B) =
      ∫⁻ y, ∫⁻ w : Fin k → ℝ,
        (D (Fin.cons y (Fin.snoc w a)) / measureToMeasurePartitionFunction z β s t h μ (Measure.dirac a)) *
          B.indicator 1 (Fin.cons y (Fin.snoc w a)) ∂volume ∂μ := by
    have hA : MeasurableSet ((pathGrid τ) ⁻¹' B) := hB.preimage
      (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    have hh := m2m_grid_lintegral_local z β s t h μ (Measure.dirac a) (hPair a)
      (R a) τ hτ hs ht (hgrid a) (B.indicator 1) (measurable_const.indicator hB)
    change (∫⁻ X, ((pathGrid τ) ⁻¹' B).indicator 1 X ∂(R a).toMeasure) = _ at hh
    rw [lintegral_indicator_one hA] at hh
    simpa only [D, lintegral_dirac] using hh
  simp_rw [hvalue]
  exact hresult

/-- For the suffix law in `prop:KMG` (PLAN-KMG, C8), its finite-dimensional
probabilities are measurable in the initial pin. The only input about the
chosen laws is their displayed endpoint-inclusive marginal. -/
theorem measurable_m2m_grid_dirac_left
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (ζ : Measure ℝ) [SigmaFinite ζ] (R : ℝ → PathLaw s t)
    (hPair : ∀ w, (Measure.dirac w, ζ) ∈ icmm 4)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t)
    (hgrid : ∀ w, ∃ hdenPos hdenFinite hpartitionField hstep,
      (R w).toMeasure.map (pathGrid τ) =
        m2mFiniteDimLaw z β s t h (Measure.dirac w) ζ (hPair w) τ hτ hs ht
          hdenPos hdenFinite hpartitionField hstep)
    (B : Set (Fin (k + 2) → ℝ)) (hB : MeasurableSet B) :
    Measurable (fun w => (R w).toMeasure ((pathGrid τ) ⁻¹' B)) := by
  let D : (Fin (k + 2) → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal
    (∏ i : Fin (k + 1), greenFunction z β (τ i.castSucc).1 (q i.castSucc)
      (τ i.succ).1 (q i.succ) (hτ Fin.castSucc_lt_succ))
  have hD : Measurable D := (Finset.measurable_prod _ fun i _ =>
    measurable_segment_green z β _ _ _ _ _ (measurable_pi_apply _) (measurable_pi_apply _)).ennreal_ofReal
  have hden : Measurable (fun w => measureToMeasurePartitionFunction z β s t h (Measure.dirac w) ζ) := by
    simp only [measureToMeasurePartitionFunction, superposition, lintegral_dirac]
    exact (measurable_segment_green z β s t h
      (fun p : ℝ × ℝ => p.1) (fun p => p.2) measurable_fst measurable_snd).ennreal_ofReal.lintegral_prod_right
  have hpad : Measurable (fun p : (ℝ × ℝ) × (Fin k → ℝ) =>
      (Fin.cons p.1.1 (Fin.snoc p.2 p.1.2) : Fin (k + 2) → ℝ)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases measurable_fst.fst (fun j => ?_) i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.cons_succ, Fin.snoc_last] using measurable_fst.snd
    · simpa only [Fin.cons_succ, Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_snd
  have hraw : Measurable (fun p : (ℝ × ℝ) × (Fin k → ℝ) =>
      (D (Fin.cons p.1.1 (Fin.snoc p.2 p.1.2)) /
        measureToMeasurePartitionFunction z β s t h (Measure.dirac p.1.1) ζ) *
        B.indicator 1 (Fin.cons p.1.1 (Fin.snoc p.2 p.1.2))) :=
    ((hD.comp hpad).div (hden.comp measurable_fst.fst)).mul
      ((measurable_const.indicator hB).comp hpad)
  have hresult : Measurable (fun a => ∫⁻ x, ∫⁻ w : Fin k → ℝ,
      (D (Fin.cons a (Fin.snoc w x)) / measureToMeasurePartitionFunction z β s t h (Measure.dirac a) ζ) *
        B.indicator 1 (Fin.cons a (Fin.snoc w x)) ∂volume ∂ζ) := by
    apply Measurable.lintegral_prod_right
    exact hraw.lintegral_prod_right
  -- Integrate the initial Dirac mass in the given full-grid density.
  have hvalue (a : ℝ) : (R a).toMeasure ((pathGrid τ) ⁻¹' B) =
      ∫⁻ x, ∫⁻ w : Fin k → ℝ,
        (D (Fin.cons a (Fin.snoc w x)) / measureToMeasurePartitionFunction z β s t h (Measure.dirac a) ζ) *
          B.indicator 1 (Fin.cons a (Fin.snoc w x)) ∂volume ∂ζ := by
    have hA : MeasurableSet ((pathGrid τ) ⁻¹' B) := hB.preimage
      (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    have hh := m2m_grid_lintegral_local z β s t h (Measure.dirac a) ζ (hPair a)
      (R a) τ hτ hs ht (hgrid a) (B.indicator 1) (measurable_const.indicator hB)
    change (∫⁻ X, ((pathGrid τ) ⁻¹' B).indicator 1 X ∂(R a).toMeasure) = _ at hh
    rw [lintegral_indicator_one hA] at hh
    simpa only [D, lintegral_dirac] using hh
  simp_rw [hvalue]
  exact hresult

/-- The finite-grid factorization step in the proof of `prop:KMG`
(PLAN-KMG, C8): integrating a normalized density on the discarded coordinates
replaces its test by its conditional prediction, retaining the outside test. -/
theorem lintegral_cut_density_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)] (S : Finset ι)
    (ρ a b H D G : (ι → ℝ) → ℝ≥0∞)
    (hρ : Measurable ρ) (ha : Measurable a) (hH : Measurable H)
    (hD : Measurable D) (hG : Measurable G)
    (hfactor : ∀ q, ρ q = b q * a q)
    (hfixed : ∀ q q', (∀ i ∉ S, q' i = q i) →
      b q' = b q ∧ D q' = D q ∧ G q' = G q)
    (hmass : ∀ q, lmarginal ν S a q = 1)
    (hpred : ∀ q, lmarginal ν S (fun q => a q * H q) q = G q) :
    (∫⁻ q, ρ q * D q * H q ∂Measure.pi ν) =
      ∫⁻ q, ρ q * D q * G q ∂Measure.pi ν := by
  apply lintegral_eq_of_lmarginal_eq S ((hρ.mul hD).mul hH) ((hρ.mul hD).mul hG)
  funext q
  have hpatch (v : (i : S) → ℝ) :
      b (Function.updateFinset q S v) = b q ∧
      D (Function.updateFinset q S v) = D q ∧
      G (Function.updateFinset q S v) = G q := by
    apply hfixed q _
    intro i hi
    simp only [Function.updateFinset, hi, dite_false]
  have hmul : Measurable (fun v : (i : S) → ℝ =>
      a (Function.updateFinset q S v) * H (Function.updateFinset q S v)) :=
    (ha.mul hH).comp measurable_updateFinset
  have hsingle : Measurable (fun v : (i : S) → ℝ => a (Function.updateFinset q S v)) :=
    ha.comp measurable_updateFinset
  -- Fix the outside coordinates and integrate the normalized shorter density.
  calc
    _ = ∫⁻ v : (i : S) → ℝ,
        (b q * D q) * (a (Function.updateFinset q S v) * H (Function.updateFinset q S v))
          ∂Measure.pi (fun i : S => ν i) := by
      apply lintegral_congr
      intro v
      simp only [Pi.mul_apply]
      rw [hfactor, (hpatch v).1, (hpatch v).2.1]
      ac_rfl
    _ = b q * D q * G q := by
      rw [lintegral_const_mul _ hmul]
      exact congrArg (fun c => b q * D q * c) (hpred q)
    _ = ∫⁻ v : (i : S) → ℝ,
        (b q * D q * G q) * a (Function.updateFinset q S v)
          ∂Measure.pi (fun i : S => ν i) := by
      rw [lintegral_const_mul _ hsingle]
      change _ = (b q * D q * G q) * lmarginal ν S a q
      rw [hmass, mul_one]
    _ = _ := by
      apply lintegral_congr
      intro v
      simp only [Pi.mul_apply]
      rw [hfactor, (hpatch v).1, (hpatch v).2.1, (hpatch v).2.2]
      ac_rfl

/-- The Dirac mass at the cut in `eq:m2mpoly` fixes that coordinate and
leaves precisely the discarded-coordinate product integral in the proof of
`prop:KMG` (PLAN-KMG, C8). This works at either endpoint of the shorter grid. -/
theorem lmarginal_cut_eq_pi_dirac {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (ξ : Fin (n + 1) → Measure ℝ) [∀ i, SigmaFinite (ξ i)]
    (sh : Fin (n + 1) → ι) (hsh : Function.Injective sh)
    (c : Fin (n + 1)) (q : ι → ℝ)
    (hc : ξ c = Measure.dirac (q (sh c)))
    (hbase : ∀ i, ξ (c.succAbove i) = ν (sh (c.succAbove i)))
    (H : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    lmarginal ν (Finset.univ.image (sh ∘ c.succAbove)) (fun q => H (q ∘ sh)) q =
      ∫⁻ w, H w ∂Measure.pi ξ := by
  classical
  let e := sh ∘ c.succAbove
  have he : Function.Injective e := hsh.comp c.succAbove_right_injective
  have hcS : sh c ∉ Finset.univ.image e := by
    intro hh
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
    exact (c.succAbove_ne i) (hsh hi)
  have hins : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.insertNth c p.1 p.2 : Fin (n + 1) → ℝ)) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk] using
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) c).symm.measurable
  have hg : Measurable (fun a : Fin n → ℝ => H (Fin.insertNth c (q (sh c)) a)) :=
    hH.comp (hins.comp (measurable_const.prodMk measurable_id))
  -- On each fiber the short tuple is obtained by inserting its fixed cut value.
  have hfiber : lmarginal ν (Finset.univ.image e) (fun q => H (q ∘ sh)) q =
      ∫⁻ a, H (Fin.insertNth c (q (sh c)) a) ∂Measure.pi (fun i => ν (e i)) := by
    apply lmarginal_cut_grid_fiber ν e he q _ _ hg
    intro q' hq'
    apply congrArg H
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨hq' _ hcS, rfl⟩
  rw [hfiber]
  symm
  -- The product measure with one Dirac coordinate gives the same fiber integral.
  rw [((measurePreserving_piFinSuccAbove ξ c).symm).lintegral_map_equiv H]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
  have hprod : Measurable (fun p : ℝ × (Fin n → ℝ) => H (Fin.insertNth c p.1 p.2)) :=
    hH.comp hins
  rw [lintegral_prod _ hprod.aemeasurable, hc, lintegral_dirac]
  simp only [hbase, e, Function.comp_apply]

/-- In the cut-fiber calculation of `prop:KMG` (PLAN-KMG, C8), a density
depending on the cut value may be evaluated at that fixed value before
integrating the other short-grid coordinates. -/
theorem lmarginal_cut_parameter_eq_pi_dirac {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (ξ : Fin (n + 1) → Measure ℝ) [∀ i, SigmaFinite (ξ i)]
    (sh : Fin (n + 1) → ι) (hsh : Function.Injective sh)
    (c : Fin (n + 1)) (q : ι → ℝ)
    (hc : ξ c = Measure.dirac (q (sh c)))
    (hbase : ∀ i, ξ (c.succAbove i) = ν (sh (c.succAbove i)))
    (H : ℝ → (Fin (n + 1) → ℝ) → ℝ≥0∞) (hH : Measurable (H (q (sh c)))) :
    lmarginal ν (Finset.univ.image (sh ∘ c.succAbove))
      (fun q => H (q (sh c)) (q ∘ sh)) q = ∫⁻ w, H (q (sh c)) w ∂Measure.pi ξ := by
  classical
  have hcS : sh c ∉ Finset.univ.image (sh ∘ c.succAbove) := by
    intro hh
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
    exact (c.succAbove_ne i) (hsh hi)
  calc
    _ = lmarginal ν (Finset.univ.image (sh ∘ c.succAbove))
        (fun q' => H (q (sh c)) (q' ∘ sh)) q := by
      unfold lmarginal
      apply lintegral_congr
      intro a
      simp only [Function.updateFinset, hcS, dite_false]
    _ = _ := lmarginal_cut_eq_pi_dirac ν ξ sh hsh c q hc hbase _ hH

/-- The two cylinder time lists in the proof of `prop:KMG` (PLAN-KMG, C8)
lie on a common ordered grid containing the cut and both outer endpoints.
The projection maps preserve repeated observations in each original list. -/
theorem exists_sorted_cut_grid {s u t : ℝ} (hsu : s < u) (hut : u < t)
    {n m : ℕ} (τF : Fin n → ↥(Icc s t)) (τE : Fin m → ↥(Icc s t)) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)), StrictMono τ ∧
      (τ 0).1 = s ∧ (τ (Fin.last (k + 1))).1 = t ∧
      ∃ (j : Fin (k + 2)) (ιF : Fin n → Fin (k + 2)) (ιE : Fin m → Fin (k + 2)),
        0 < j ∧ j < Fin.last (k + 1) ∧ (τ j).1 = u ∧
        (∀ i, τ (ιF i) = τF i) ∧ (∀ i, τ (ιE i) = τE i) := by
  classical
  let U : ↥(Icc s t) := ⟨u, hsu.le, hut.le⟩
  let S := insert U ((Finset.univ.image τF) ∪ (Finset.univ.image τE))
  obtain ⟨k, τ, hτ, hs, ht, hcover⟩ := exists_sorted_path_grid s t (hsu.trans hut) S
  obtain ⟨j, hj⟩ := hcover U (Finset.mem_insert_self _ _)
  have hF (i : Fin n) : ∃ j, τ j = τF i := hcover _
    (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  have hE (i : Fin m) : ∃ j, τ j = τE i := hcover _
    (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  choose ιF hιF using hF
  choose ιE hιE using hE
  refine ⟨k, τ, hτ, congrArg Subtype.val hs, congrArg Subtype.val ht,
    j, ιF, ιE, ?_, ?_, congrArg Subtype.val hj, hιF, hιE⟩
  -- The strict cut belongs to the interior of the sorted grid.
  · apply hτ.lt_iff_lt.mp
    apply Subtype.coe_lt_coe.mp
    simpa only [hs, hj, U] using hsu
  · apply hτ.lt_iff_lt.mp
    apply Subtype.coe_lt_coe.mp
    simpa only [hj, ht, U] using hut

/-- The product base in `eq:m2mpoly` assigns the initial measure, Lebesgue
measure, and the terminal measure in that order (PLAN-KMG, C8). -/
theorem m2m_grid_base_measure_apply {n : ℕ} (μ ζ : Measure ℝ) (i : Fin (n + 2)) :
    Fin.cases μ (fun j : Fin (n + 1) =>
      Fin.lastCases ζ (fun _ : Fin n => volume) j) i =
      if i = 0 then μ else if i = Fin.last (n + 1) then ζ else volume := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero, ite_true]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.cases_succ, Fin.lastCases_last]
      have hne : (Fin.last n).succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      rw [ite_eq_right hne, ite_eq_left (Fin.succ_last n)]
    · simp

end GreensCDRP
