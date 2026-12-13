module

public import GreensCDRP.Polymer.PathLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Generating-class adapters for the Markov argument in `prop:polyexist(iii)`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-- Finite coordinate cylinders form the π-system used in `prop:polyexist(iii)`. -/
theorem isPiSystem_finEval_preimages {A I : Type*} (e : I → A → ℝ) :
    IsPiSystem {E : Set A | ∃ (n : ℕ) (τ : Fin n → I) (B : Set (Fin n → ℝ)),
      MeasurableSet B ∧ E = (fun X => fun i => e (τ i) X) ⁻¹' B} := by
  rintro _ ⟨n, τ, B, hB, rfl⟩ _ ⟨m, σ, D, hD, rfl⟩ _
  refine ⟨n + m, Fin.append τ σ,
    (fun w : Fin (n + m) → ℝ => fun i => w (Fin.castAdd m i)) ⁻¹' B ∩
      (fun w : Fin (n + m) → ℝ => fun i => w (Fin.natAdd n i)) ⁻¹' D,
    (hB.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)).inter
      (hD.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)), ?_⟩
  ext X
  simp only [mem_inter_iff, mem_preimage, Fin.append_left, Fin.append_right]

/-- Finite coordinate cylinders generate the coordinate σ-algebra in
`prop:polyexist(iii)`, including the empty coordinate list. -/
theorem iSup_comap_eq_generateFrom_finEval {A I : Type*} (e : I → A → ℝ) :
    (⨆ i, (borel ℝ).comap (e i)) =
      MeasurableSpace.generateFrom {E : Set A |
        ∃ (n : ℕ) (τ : Fin n → I) (B : Set (Fin n → ℝ)),
          MeasurableSet B ∧ E = (fun X => fun i => e (τ i) X) ⁻¹' B} := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨B, hB, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨1, fun _ => i, (fun w : Fin 1 → ℝ => w 0) ⁻¹' B,
      hB.preimage (measurable_pi_apply 0), rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, τ, B, hB, rfl⟩
    let : MeasurableSpace A := ⨆ i, (borel ℝ).comap (e i)
    exact hB.preimage (Measurable.of_eval fun j =>
      Measurable.of_comap_le (le_iSup (fun i => (borel ℝ).comap (e i)) (τ j)))

/-- The tested equality in `prop:polyexist(iii)` extends from a generating
π-system to its σ-algebra for two integrable tests. -/
theorem setIntegral_eq_of_generateFrom {A : Type*} {m : MeasurableSpace A}
    [m₀ : MeasurableSpace A] {μ : Measure A} {C : Set (Set A)}
    (hm : m ≤ m₀) (hgen : m = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) {f g : A → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hC : ∀ E ∈ C, ∫ X in E, f X ∂μ = ∫ X in E, g X ∂μ)
    (huniv : ∫ X, f X ∂μ = ∫ X, g X ∂μ) :
    ∀ E, MeasurableSet[m] E → ∫ X in E, f X ∂μ = ∫ X in E, g X ∂μ := by
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => ∫ X in E, f X ∂μ = ∫ X in E, g X ∂μ) hgen hpi ?_ ?_ ?_ ?_
  · simp only [Measure.restrict_empty, integral_zero_measure]
  · exact fun E hE => hC E hE
  · intro E hE hEq
    rw [setIntegral_compl (μ := μ) (f := f) (hm E hE) hf,
      setIntegral_compl (μ := μ) (f := g) (hm E hE) hg, hEq, huniv]
  · intro E hdisj hE hEq
    rw [integral_iUnion (μ := μ) (f := f) (fun i => hm _ (hE i)) hdisj hf.integrableOn,
      integral_iUnion (μ := μ) (f := g) (fun i => hm _ (hE i)) hdisj hg.integrableOn]
    exact tsum_congr hEq

/-- The outside coordinates in `prop:polyexist(iii)` are Borel measurable. -/
theorem outsidePathSigma_le {s u v t : ℝ} (hsu : s < u) (huv : u < v)
    (hvt : v < t) :
    outsidePathSigma hsu huv hvt ≤ (inferInstance : MeasurableSpace (Path s t)) := by
  apply sup_le
  · exact iSup_le fun r => (ContinuousMap.measurable_eval _).comap_le
  · exact iSup_le fun r => (ContinuousMap.measurable_eval _).comap_le

/-- Restricting a path to the segment in `prop:polyexist(iii)` is measurable. -/
theorem measurable_restrictPath {s u v t : ℝ} (hsu : s ≤ u) (hvt : v ≤ t) :
    Measurable (restrictPath hsu hvt) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro r
  exact ContinuousMap.measurable_eval _

/-- The segment-cylinder step of `prop:polyexist(iii)` determines the integral
of every bounded Borel test, by uniqueness of finite measures on cylinders. -/
theorem integral_kernel_eq_of_finEval {A B I : Type*}
    [MeasurableSpace A] [mB : MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel A B) [IsMarkovKernel κ]
    (r : A → B) (hr : Measurable r) (e : I → B → ℝ)
    (hgen : mB = ⨆ i, (borel ℝ).comap (e i))
    (hcyl : ∀ E : Set B,
      (∃ (n : ℕ) (τ : Fin n → I) (D : Set (Fin n → ℝ)),
        MeasurableSet D ∧ E = (fun Y => fun i => e (τ i) Y) ⁻¹' D) →
      (∀ X, Integrable (E.indicator (fun _ => (1 : ℝ))) (κ X)) ∧
      Integrable (fun X => E.indicator (fun _ => (1 : ℝ)) (r X)) μ ∧
      Integrable (fun X => ∫ Y, E.indicator (fun _ => (1 : ℝ)) Y ∂κ X) μ ∧
      (∫ X, E.indicator (fun _ => (1 : ℝ)) (r X) ∂μ) =
        ∫ X, ∫ Y, E.indicator (fun _ => (1 : ℝ)) Y ∂κ X ∂μ)
    (F : B → ℝ) (hF : Measurable F) (hbounded : ∃ C : ℝ, ∀ Y, |F Y| ≤ C) :
    (∀ X, Integrable F (κ X)) ∧ Integrable (fun X => F (r X)) μ ∧
    Integrable (fun X => ∫ Y, F Y ∂κ X) μ ∧
    (∫ X, F (r X) ∂μ) = ∫ X, ∫ Y, F Y ∂κ X ∂μ := by
  let ν := μ.map r
  let ξ := κ ∘ₘ μ
  have hcomp (f : B → ℝ) (hf : Integrable f ξ) :
      (∫ Y, f Y ∂ξ) = ∫ X, ∫ Y, f Y ∂κ X ∂μ := by
    dsimp only [ξ] at hf ⊢
    rw [Measure.comp_eq_comp_const_apply] at hf ⊢
    exact ProbabilityTheory.Kernel.integral_comp hf
  have hgenerate := hgen.trans (iSup_comap_eq_generateFrom_finEval e)
  -- The cylinder calculation identifies the two finite segment measures.
  have hmeasures : ν = ξ := by
    apply ext_of_generate_finite _ hgenerate (isPiSystem_finEval_preimages e)
    · intro E hE
      have hEm : MeasurableSet E := hgenerate ▸ MeasurableSpace.measurableSet_generateFrom hE
      have hind : Integrable (E.indicator (fun _ => (1 : ℝ))) ξ :=
        (integrable_const (1 : ℝ)).indicator hEm
      have hleft : ν.real E = ∫ X, E.indicator (fun _ => (1 : ℝ)) (r X) ∂μ := by
        rw [← integral_indicator_one hEm]
        exact integral_map_of_stronglyMeasurable hr (measurable_const.indicator hEm).stronglyMeasurable
      have hright : ξ.real E = ∫ X, ∫ Y, E.indicator (fun _ => (1 : ℝ)) Y ∂κ X ∂μ := by
        rw [← integral_indicator_one hEm]
        exact hcomp _ hind
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν E) (measure_ne_top ξ E)).mp
      exact hleft.trans ((hcyl E hE).2.2.2.trans hright.symm)
    · simp only [ν, ξ, Measure.map_apply hr MeasurableSet.univ, preimage_univ,
        Measure.comp_apply_univ]
  -- Integration against the equal measures extends the identity to bounded tests.
  obtain ⟨C, hC⟩ := hbounded
  have hnorm : ∀ Y, ‖F Y‖ ≤ C := fun Y => (Real.norm_eq_abs (F Y)).trans_le (hC Y)
  have hFi : Integrable F ξ := Integrable.of_bound hF.aestronglyMeasurable C
    (Eventually.of_forall hnorm)
  have hκi : ∀ X, Integrable F (κ X) := fun X =>
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hnorm)
  have hri : Integrable (fun X => F (r X)) μ :=
    Integrable.of_bound (hF.comp hr).aestronglyMeasurable C
      (Eventually.of_forall fun X => hnorm (r X))
  have hpi : Integrable (fun X => ∫ Y, F Y ∂κ X) μ := by
    refine Integrable.of_bound
      (hF.stronglyMeasurable.integral_kernel (κ := κ)).measurable.aestronglyMeasurable
      C (Eventually.of_forall fun X => ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := κ X) (Eventually.of_forall hnorm)
  refine ⟨hκi, hri, hpi, ?_⟩
  calc
    (∫ X, F (r X) ∂μ) = ∫ Y, F Y ∂ν :=
      (integral_map_of_stronglyMeasurable hr hF.stronglyMeasurable).symm
    _ = ∫ Y, F Y ∂ξ := by rw [hmeasures]
    _ = ∫ X, ∫ Y, F Y ∂κ X ∂μ := hcomp F hFi

end GreensCDRP
