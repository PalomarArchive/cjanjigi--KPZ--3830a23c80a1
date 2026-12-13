module

public import KPZErgodicity.Main.Shape.CghOcyFiniteDimensionalCoupling
public import PathLaws.BrownianBridgeGibbs.SimultaneousConditionalComparison
public import PathLaws.BrownianBridgeGibbs.ExteriorCylinderComparison
public import PathLaws.BrownianBridgeGibbs.InteriorCylinderComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BoundedContinuousFunction Topology

namespace KPZErgodicity

/-- The top curve's exterior paths, including both endpoints, in CGH `p.locreg`. -/
abbrev CGHExteriorPaths (a b : ℝ) := C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)

/-- The top curve's compact segment in CGH `p.locreg`. -/
def cghTopSegment (a b : ℝ) (h : C(ℝ, ℝ)) : C(Set.Icc a b, ℝ) :=
  h.restrict (Set.Icc a b)

/-- The top curve's exterior observation in CGH `p.locreg`. -/
def cghTopExterior (a b : ℝ) (h : C(ℝ, ℝ)) : CGHExteriorPaths a b :=
  (h.restrict (Set.Iic a), h.restrict (Set.Ici b))

/-- The conditional top-segment law given its exterior in CGH `p.locreg`. -/
noncomputable def conditionalCghTopLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (H : Ω → C(ℝ, ℝ)) (a b : ℝ) (ω : Ω) :
    Measure C(Set.Icc a b, ℝ) :=
  condDistrib (fun v => cghTopSegment a b (H v))
    (fun v => cghTopExterior a b (H v)) P (cghTopExterior a b (H ω))

/-- The conditional law on the original space agrees almost surely with that on
its path law, by `ProbabilityTheory.condDistrib_map`. -/
theorem conditionalCghTopLaw_eq_pathLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (a b : ℝ) :
    ∀ᵐ ω ∂P, conditionalCghTopLaw P H a b ω =
      condDistrib (cghTopSegment a b) (cghTopExterior a b) (P.map H)
        (cghTopExterior a b (H ω)) := by
  let : LocallyCompactSpace (Set.Iic a) := isClosed_Iic.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici b) := isClosed_Ici.locallyCompactSpace
  -- Restriction maps are continuous for the compact-open topology.
  have hS : Measurable (cghTopSegment a b) := by
    exact (ContinuousMap.continuous_restrict (Set.Icc a b)).measurable
  have hE : Measurable (cghTopExterior a b) := by
    exact ((ContinuousMap.continuous_restrict (Set.Iic a)).prodMk
      (ContinuousMap.continuous_restrict (Set.Ici b))).measurable
  -- Uniqueness of disintegration identifies the kernels under the exterior law.
  have h := ProbabilityTheory.condDistrib_map (ν := P) (X := cghTopExterior a b)
    (Y := cghTopSegment a b) hE.aemeasurable hS.aemeasurable hH.aemeasurable
  have hp := ae_of_ae_map (hE.comp hH).aemeasurable h
  filter_upwards [hp] with ω hω
  exact hω.symm
private def bridgeCylinderTest {a b : ℝ} {m : ℕ} (t : Fin m → Set.Icc a b)
    (f : (Fin m → ℝ) →ᵇ ℝ) : C(Set.Icc a b, ℝ) →ᵇ ℝ :=
  f.compContinuous ⟨fun v i => v (t i), continuous_pi fun _ => continuous_eval_const _⟩

private def exteriorVectorTest {n j k : ℕ} (l : Fin j → Fin n) (r : Fin k → Fin n)
    (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ) : (Fin n → ℝ) →ᵇ ℝ :=
  g.compContinuous ⟨fun q => (fun i => q (l i), fun i => q (r i)),
    (continuous_pi fun _ => continuous_apply _).prodMk
      (continuous_pi fun _ => continuous_apply _)⟩

private def interiorVectorTest {n m : ℕ} (s : Fin m → Fin n)
    (f : (Fin m → ℝ) →ᵇ ℝ) : (Fin n → ℝ) →ᵇ ℝ :=
  f.compContinuous ⟨fun q i => q (s i), continuous_pi fun _ => continuous_apply _⟩

private noncomputable def bridgeExpectationTest {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {n : ℕ} (ia ib : Fin n)
    (F : C(Set.Icc a b, ℝ) →ᵇ ℝ) : (Fin n → ℝ) →ᵇ ℝ := by
  let K (q : Fin n → ℝ) := ∫ v, F v ∂(PathLaws.brownianBridgeLaw hab
    (q ia) (q ib) W : Measure C(Set.Icc a b, ℝ))
  -- Endpoint continuity and the uniform integral bound give a bounded test.
  have hK : Continuous K :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp
      ((PathLaws.BrownianBridgeGibbs.continuous_brownianBridgeLaw hab W).comp
        (((continuous_apply ia) : Continuous (fun q : Fin n → ℝ => q ia)).prodMk
          ((continuous_apply ib) : Continuous (fun q : Fin n → ℝ => q ib))))
  exact BoundedContinuousFunction.mkOfBound ⟨K, hK⟩ (2 * ‖F‖) (by
    intro x y
    have hx := F.norm_integral_le_norm
      (PathLaws.brownianBridgeLaw hab (x ia) (x ib) W : Measure C(Set.Icc a b, ℝ))
    have hy := F.norm_integral_le_norm
      (PathLaws.brownianBridgeLaw hab (y ia) (y ib) W : Measure C(Set.Icc a b, ℝ))
    change ‖K x‖ ≤ ‖F‖ at hx
    change ‖K y‖ ≤ ‖F‖ at hy
    change dist (K x) (K y) ≤ 2 * ‖F‖
    exact (dist_le_norm_add_norm _ _).trans (by linarith))

/-- Finite bridge-cylinder tests are integrable by the bounded continuous
construction in `weak_exterior_comparison`. -/
theorem finite_vector_bridge_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n j k m : ℕ}
    (Y : Ω → Fin n → ℝ) (hY : AEMeasurable Y P)
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (l : Fin j → Fin n) (r : Fin k → Fin n) (s : Fin m → Fin n) (ia ib : Fin n)
    (t : Fin m → Set.Icc a b) (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ)
    (f : (Fin m → ℝ) →ᵇ ℝ) :
    (∀ ω, Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
      (PathLaws.brownianBridgeLaw hab (Y ω ia) (Y ω ib) W : Measure C(Set.Icc a b, ℝ))) ∧
    Integrable (fun ω => g (fun i => Y ω (l i), fun i => Y ω (r i)) *
      (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
        (Y ω ia) (Y ω ib) W : Measure C(Set.Icc a b, ℝ)))) P ∧
    Integrable (fun ω => g (fun i => Y ω (l i), fun i => Y ω (r i)) *
      f (fun i => Y ω (s i))) P := by
  let F := bridgeCylinderTest t f
  let G := exteriorVectorTest l r g
  let J := interiorVectorTest s f
  let Kb := bridgeExpectationTest hab W ia ib F
  -- Bounded continuous products are integrable under the vector law.
  refine ⟨fun ω => F.integrable (μ := (PathLaws.brownianBridgeLaw hab (Y ω ia) (Y ω ib) W : Measure C(Set.Icc a b, ℝ))), ?_, ?_⟩
  · exact (integrable_map_measure (G * Kb).continuous.measurable.aestronglyMeasurable hY).mp
      ((G * Kb).integrable (μ := P.map Y))
  · exact (integrable_map_measure (G * J).continuous.measurable.aestronglyMeasurable hY).mp
      ((G * J).integrable (μ := P.map Y))
/-- Finite-vector weak convergence transfers the exterior-cylinder comparison;
this is the finite-dimensional form of `weak_exterior_comparison`. -/
theorem finite_vector_bridge_comparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} {L : Filter ι} [NeBot L]
    {n j k m : ℕ} (X : ι → Ω → Fin n → ℝ) (Y : Ω → Fin n → ℝ)
    (hXY : TendstoInDistribution X L Y (fun _ => P) P)
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (l : Fin j → Fin n) (r : Fin k → Fin n) (s : Fin m → Fin n) (ia ib : Fin n)
    (t : Fin m → Set.Icc a b)
    (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ)
    (f : (Fin m → ℝ) →ᵇ ℝ)
    (hpre : ∀ᶠ z in L,
      (∀ ω, Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
        (PathLaws.brownianBridgeLaw hab (X z ω ia) (X z ω ib) W : Measure C(Set.Icc a b, ℝ))) →
      Integrable (fun ω => g (fun i => X z ω (l i), fun i => X z ω (r i)) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
          (X z ω ia) (X z ω ib) W : Measure C(Set.Icc a b, ℝ)))) P →
      Integrable (fun ω => g (fun i => X z ω (l i), fun i => X z ω (r i)) *
        f (fun i => X z ω (s i))) P →
      (∫ ω, g (fun i => X z ω (l i), fun i => X z ω (r i)) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
          (X z ω ia) (X z ω ib) W : Measure C(Set.Icc a b, ℝ))) ∂P) ≤
      ∫ ω, g (fun i => X z ω (l i), fun i => X z ω (r i)) *
        f (fun i => X z ω (s i)) ∂P) :
    (∀ ω, Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
      (PathLaws.brownianBridgeLaw hab (Y ω ia) (Y ω ib) W : Measure C(Set.Icc a b, ℝ))) ∧
    Integrable (fun ω => g (fun i => Y ω (l i), fun i => Y ω (r i)) *
      (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
        (Y ω ia) (Y ω ib) W : Measure C(Set.Icc a b, ℝ)))) P ∧
    Integrable (fun ω => g (fun i => Y ω (l i), fun i => Y ω (r i)) *
      f (fun i => Y ω (s i))) P ∧
    (∫ ω, g (fun i => Y ω (l i), fun i => Y ω (r i)) *
      (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
        (Y ω ia) (Y ω ib) W : Measure C(Set.Icc a b, ℝ))) ∂P) ≤
    ∫ ω, g (fun i => Y ω (l i), fun i => Y ω (r i)) *
      f (fun i => Y ω (s i)) ∂P := by
  let F := bridgeCylinderTest t f
  let G := exteriorVectorTest l r g
  let J := interiorVectorTest s f
  let Kb := bridgeExpectationTest hab W ia ib F
  -- Apply finite-dimensional weak convergence to the two bounded products.
  have hc := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hXY.forall_aemeasurable hXY.aemeasurable_limit).mp hXY
  have hl := hc (G * Kb)
  have hr := hc (G * J)
  have hi := finite_vector_bridge_integrable P Y hXY.aemeasurable_limit hab W l r s ia ib t g f
  refine ⟨hi.1, hi.2.1, hi.2.2, le_of_tendsto_of_tendsto hl hr ?_⟩
  filter_upwards [hpre] with z hz
  have hzint := finite_vector_bridge_integrable P (X z) (hXY.forall_aemeasurable z)
    hab W l r s ia ib t g f
  exact hz hzint.1 hzint.2.1 hzint.2.2

/-- Finite interior and exterior cylinder comparisons imply the simultaneous
conditional order of `ae_conditional_bridge_stochastically_dominated`. -/
theorem pathLaw_conditional_bridge_order_of_finite {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (ν : ProbabilityMeasure C(ℝ, ℝ))
    (hfin : ∀ (j k m : ℕ) (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b)
      (t : Fin m → Set.Icc a b)
      (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ), (∀ z, 0 ≤ g z) →
      ∀ (f : (Fin m → ℝ) →ᵇ ℝ), Monotone f →
      (∀ p : C(ℝ, ℝ), Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
        (PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) →
      Integrable (fun p => g (fun i => p (x i).1, fun i => p (y i).1) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W :
          Measure C(Set.Icc a b, ℝ)))) (ν : Measure C(ℝ, ℝ)) →
      Integrable (fun p => g (fun i => p (x i).1, fun i => p (y i).1) *
        f (fun i => p (t i).1)) (ν : Measure C(ℝ, ℝ)) →
      (∫ p, g (fun i => p (x i).1, fun i => p (y i).1) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W :
          Measure C(Set.Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (fun i => p (x i).1, fun i => p (y i).1) *
        f (fun i => p (t i).1) ∂(ν : Measure C(ℝ, ℝ))) :
    ∀ᵐ p ∂(ν : Measure C(ℝ, ℝ)),
      PathLaws.is_stochastically_dominated
        (PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))
        (condDistrib (cghTopSegment a b) (cghTopExterior a b)
          (ν : Measure C(ℝ, ℝ)) (cghTopExterior a b p)) := by
  -- Extend finite interior evaluations after first extending the exterior tests.
  have ht : ∀ f : C(Set.Icc a b, ℝ) →ᵇ ℝ, Monotone f →
      ∀ g : (C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)) →ᵇ ℝ, (∀ q, 0 ≤ g q) →
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          (∫ v, f v ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          f (p.comp ⟨Subtype.val, continuous_subtype_val⟩) ∂(ν : Measure C(ℝ, ℝ)) := by
    intro f hf g hg
    apply (PathLaws.BrownianBridgeGibbs.integral_interior_test_le_of_finite_evaluations
      hab W ν g hg ?_ f hf).2.2.2
    intro m t F hF _ _ _
    let T : C(Set.Icc a b, ℝ) →ᵇ ℝ := F.compContinuous
      ⟨fun v i => v (t i), continuous_pi fun i => continuous_eval_const _⟩
    let A (p : C(ℝ, ℝ)) := ∫ v, T v ∂(PathLaws.brownianBridgeLaw hab
      (p a) (p b) W : Measure C(Set.Icc a b, ℝ))
    have hA : Continuous A :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction T).comp
        ((PathLaws.BrownianBridgeGibbs.continuous_brownianBridgeLaw hab W).comp
          ((continuous_eval_const a).prodMk (continuous_eval_const b)))
    let Ab : C(ℝ, ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨A, hA⟩ (2 * ‖T‖) (by
      intro p q
      have hp := T.norm_integral_le_norm (PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))
      have hq := T.norm_integral_le_norm (PathLaws.brownianBridgeLaw hab (q a) (q b) W : Measure C(Set.Icc a b, ℝ))
      change ‖A p‖ ≤ ‖T‖ at hp
      change ‖A q‖ ≤ ‖T‖ at hq
      calc
        dist (A p) (A q) ≤ ‖A p‖ + ‖A q‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * ‖T‖ := by linarith)
    let Bb : C(ℝ, ℝ) →ᵇ ℝ := F.compContinuous
      ⟨fun p i => p (t i).1, continuous_pi fun i => continuous_eval_const _⟩
    exact (PathLaws.BrownianBridgeGibbs.integral_exterior_test_le_of_finite_evaluations
      hab ν Ab Bb (fun j k x y G hG hleft hright => hfin j k m x y t G hG F hF
        (fun p => T.integrable (μ := (PathLaws.brownianBridgeLaw hab (p a) (p b) W :
          Measure C(Set.Icc a b, ℝ)))) hleft hright) g hg).2.2
  -- One conull event covers the entire class of increasing Borel tests.
  have h := PathLaws.BrownianBridgeGibbs.ae_conditional_bridge_stochastically_dominated hab W ν ht
  filter_upwards [h] with p hp
  convert hp using 1
  have hs : cghTopSegment a b = (fun p : C(ℝ, ℝ) => p.comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))) := by
    funext p; ext x; rfl
  have he : cghTopExterior a b = (fun p : C(ℝ, ℝ) =>
      (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Iic a, ℝ)),
       p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici b, ℝ)))) := by
    funext p; apply Prod.ext <;> ext x <;> rfl
  rw [hs, he]

/-- The finite-cylinder comparison on a measurable path law yields the CGH
conditional order on its original sample space, by `conditionalCghTopLaw_eq_pathLaw`. -/
theorem conditionalCghTopLaw_order_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hfin : ∀ (j k m : ℕ) (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b)
      (t : Fin m → Set.Icc a b)
      (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ), (∀ z, 0 ≤ g z) →
      ∀ (f : (Fin m → ℝ) →ᵇ ℝ), Monotone f →
      (∀ ω, Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
        (PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) W : Measure C(Set.Icc a b, ℝ))) →
      Integrable (fun ω => g (fun i => H ω (x i).1, fun i => H ω (y i).1) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) W :
          Measure C(Set.Icc a b, ℝ)))) P →
      Integrable (fun ω => g (fun i => H ω (x i).1, fun i => H ω (y i).1) *
        f (fun i => H ω (t i).1)) P →
      (∫ ω, g (fun i => H ω (x i).1, fun i => H ω (y i).1) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) W :
          Measure C(Set.Icc a b, ℝ))) ∂P) ≤
      ∫ ω, g (fun i => H ω (x i).1, fun i => H ω (y i).1) *
        f (fun i => H ω (t i).1) ∂P) :
    ∀ᵐ ω ∂P, PathLaws.is_stochastically_dominated
      (PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) W : Measure C(Set.Icc a b, ℝ))
      (conditionalCghTopLaw P H a b ω) := by
  let ν : ProbabilityMeasure C(ℝ, ℝ) := ⟨P.map H, inferInstance⟩
  -- Transfer the finite tests to the distribution of the entire path.
  have hfin' : ∀ (j k m : ℕ) (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b)
      (t : Fin m → Set.Icc a b)
      (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ), (∀ z, 0 ≤ g z) →
      ∀ (f : (Fin m → ℝ) →ᵇ ℝ), Monotone f →
      (∀ p : C(ℝ, ℝ), Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
        (PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) →
      Integrable (fun p => g (fun i => p (x i).1, fun i => p (y i).1) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W :
          Measure C(Set.Icc a b, ℝ)))) (ν : Measure C(ℝ, ℝ)) →
      Integrable (fun p => g (fun i => p (x i).1, fun i => p (y i).1) *
        f (fun i => p (t i).1)) (ν : Measure C(ℝ, ℝ)) →
      (∫ p, g (fun i => p (x i).1, fun i => p (y i).1) *
        (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W :
          Measure C(Set.Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (fun i => p (x i).1, fun i => p (y i).1) *
        f (fun i => p (t i).1) ∂(ν : Measure C(ℝ, ℝ)) := by
    intro j k m x y t g hg f hf hbridge hleft hright
    let T : C(Set.Icc a b, ℝ) →ᵇ ℝ := f.compContinuous
      ⟨fun v i => v (t i), continuous_pi fun i => continuous_eval_const _⟩
    have hc : Continuous (fun p : C(ℝ, ℝ) =>
        (∫ v, T v ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ)))) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction T).comp
        ((PathLaws.BrownianBridgeGibbs.continuous_brownianBridgeLaw hab W).comp
          ((continuous_eval_const a).prodMk (continuous_eval_const b)))
    have hgcont : Continuous (fun p : C(ℝ, ℝ) =>
        g (fun i => p (x i).1, fun i => p (y i).1)) :=
      g.continuous.comp ((continuous_pi fun i => continuous_eval_const _).prodMk
        (continuous_pi fun i => continuous_eval_const _))
    have hfcont : Continuous (fun p : C(ℝ, ℝ) => f (fun i => p (t i).1)) :=
      f.continuous.comp (continuous_pi fun i => continuous_eval_const _)
    change (∫ p, g (fun i => p (x i).1, fun i => p (y i).1) *
      (∫ v, T v ∂(PathLaws.brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ∂P.map H) ≤
      ∫ p, g (fun i => p (x i).1, fun i => p (y i).1) * f (fun i => p (t i).1) ∂P.map H
    have hl := integral_map (μ := P) hH.aemeasurable (hgcont.mul hc).measurable.aestronglyMeasurable
    have hr := integral_map (μ := P) hH.aemeasurable (hgcont.mul hfcont).measurable.aestronglyMeasurable
    simp only [Pi.mul_apply] at hl hr
    rw [hl, hr]
    apply hfin j k m x y t g hg f hf (fun ω => hbridge (H ω))
    · exact (integrable_map_measure (hgcont.mul hc).measurable.aestronglyMeasurable
        hH.aemeasurable).mp hleft
    · exact (integrable_map_measure (hgcont.mul hfcont).measurable.aestronglyMeasurable
        hH.aemeasurable).mp hright
  -- Pull the common path-law event back and identify the conditional kernels.
  have hp := pathLaw_conditional_bridge_order_of_finite hab W ν hfin'
  have hp' := ae_of_ae_map hH.aemeasurable hp
  filter_upwards [hp', conditionalCghTopLaw_eq_pathLaw P H hH a b] with ω hω heq
  rw [heq]
  exact hω

/-- CGH `p.locreg`: the finite OCY exterior-tested bridge inequality implies
conditional bridge domination for one measurable version of the limiting curve. -/
theorem cgh_first_curve_dominates_free_bridge_of_finite_ocy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (B : ProbabilityMeasure C(ℝ≥0, ℝ))
    (_hB : IsBrownianReal (fun t w => w t) (B : Measure C(ℝ≥0, ℝ)))
    (hfinite : ∀ (rows : ℕ+ → ℤ → Ω → C(ℝ, ℝ))
      (HN : (N : ℕ+) → Ω → C(ocyTopDomain N d, ℝ)),
      (∀ N r, Measurable (rows N r)) →
      (∀ N r, PathLaws.IsTwoSidedBrownianReal (rows N r) P) →
      (∀ N, iIndepFun (rows N) P) →
      (∀ N, Measurable (HN N)) →
      (∀ N, ∀ᵐ ω ∂P, is_rescaled_ocy_top_curve N d (fun r => rows N r ω)
        (ocyWeakTemperature N) (HN N ω)) →
      ∀ (a b : ℝ) (hab : a < b) (j k m : ℕ)
        (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b) (t : Fin m → Set.Icc a b)
        (N₀ : ℕ+) (hx : ∀ N : {N : ℕ+ // N₀ ≤ N}, ∀ i, (x i).1 ∈ ocyTopDomain N.1 d)
        (hy : ∀ N : {N : ℕ+ // N₀ ≤ N}, ∀ i, (y i).1 ∈ ocyTopDomain N.1 d)
        (ht : ∀ N : {N : ℕ+ // N₀ ≤ N}, ∀ i, (t i).1 ∈ ocyTopDomain N.1 d)
        (ha : ∀ N : {N : ℕ+ // N₀ ≤ N}, a ∈ ocyTopDomain N.1 d)
        (hb : ∀ N : {N : ℕ+ // N₀ ≤ N}, b ∈ ocyTopDomain N.1 d)
        (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ), (∀ z, 0 ≤ g z) →
        ∀ (f : (Fin m → ℝ) →ᵇ ℝ), Monotone f →
        ∀ᶠ N : {N : ℕ+ // N₀ ≤ N} in atTop,
          (∀ ω, Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
            (PathLaws.brownianBridgeLaw hab (HN N.1 ω ⟨a, ha N⟩)
              (HN N.1 ω ⟨b, hb N⟩) B : Measure C(Set.Icc a b, ℝ))) →
          Integrable (fun ω => g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
                    fun i => HN N.1 ω ⟨(y i).1, hy N i⟩) *
            (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
              (HN N.1 ω ⟨a, ha N⟩) (HN N.1 ω ⟨b, hb N⟩) B :
                Measure C(Set.Icc a b, ℝ)))) P →
          Integrable (fun ω => g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
                    fun i => HN N.1 ω ⟨(y i).1, hy N i⟩) *
            f (fun i => HN N.1 ω ⟨(t i).1, ht N i⟩)) P →
          (∫ ω, g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
                    fun i => HN N.1 ω ⟨(y i).1, hy N i⟩) *
            (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
              (HN N.1 ω ⟨a, ha N⟩) (HN N.1 ω ⟨b, hb N⟩) B :
                Measure C(Set.Icc a b, ℝ))) ∂P) ≤
          ∫ ω, g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
                    fun i => HN N.1 ω ⟨(y i).1, hy N i⟩) *
            f (fun i => HN N.1 ω ⟨(t i).1, ht N i⟩) ∂P) :
    ∃ H : Ω → C(ℝ, ℝ), Measurable H ∧
      (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
        ∀ x : ℝ, H ω x = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ x) ∧
      ∀ (a b : ℝ) (hab : a < b), ∀ᵐ ω ∂P,
        PathLaws.is_stochastically_dominated
          (PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) B : Measure C(Set.Icc a b, ℝ))
          (conditionalCghTopLaw P H a b ω) := by
  -- Choose the coupling and limiting profile once, before all intervals.
  obtain ⟨rows, hrm, hr, hri, H, hHm, hH, HN, hHNm, hHN, hlim⟩ :=
    exists_ocy_cgh_top_curve_finite_dimensional_coupling P W hW Z hZ d
  refine ⟨H, hHm, hH, ?_⟩
  intro a b hab
  apply conditionalCghTopLaw_order_of_finite P H hHm hab B
  intro j k m x y t g hg f hf _ _ _
  -- One list contains both exterior lists, the interior list and both endpoints.
  let q : Fin (j + (k + (m + 2))) → ℝ :=
    Fin.append (fun i => (x i).1) (Fin.append (fun i => (y i).1)
      (Fin.append (fun i => (t i).1) ![a, b]))
  let l : Fin j → Fin (j + (k + (m + 2))) := Fin.castAdd _
  let r : Fin k → Fin (j + (k + (m + 2))) := fun i => Fin.natAdd j (Fin.castAdd _ i)
  let s : Fin m → Fin (j + (k + (m + 2))) := fun i =>
    Fin.natAdd j (Fin.natAdd k (Fin.castAdd _ i))
  let ia : Fin (j + (k + (m + 2))) := Fin.natAdd j (Fin.natAdd k (Fin.natAdd m 0))
  let ib : Fin (j + (k + (m + 2))) := Fin.natAdd j (Fin.natAdd k (Fin.natAdd m 1))
  have hxl (i : Fin j) : q (l i) = (x i).1 := by simp [q, l]
  have hyr (i : Fin k) : q (r i) = (y i).1 := by simp [q, r]
  have hts (i : Fin m) : q (s i) = (t i).1 := by simp [q, s]
  have hqa : q ia = a := by simp [q, ia]
  have hqb : q ib = b := by simp [q, ib]
  obtain ⟨N₀, hq, hdist⟩ := hlim _ q
  let hx (N : {N : ℕ+ // N₀ ≤ N}) (i : Fin j) : (x i).1 ∈ ocyTopDomain N.1 d :=
    hxl i ▸ hq N.1 N.2 (l i)
  let hy (N : {N : ℕ+ // N₀ ≤ N}) (i : Fin k) : (y i).1 ∈ ocyTopDomain N.1 d :=
    hyr i ▸ hq N.1 N.2 (r i)
  let ht (N : {N : ℕ+ // N₀ ≤ N}) (i : Fin m) : (t i).1 ∈ ocyTopDomain N.1 d :=
    hts i ▸ hq N.1 N.2 (s i)
  let ha (N : {N : ℕ+ // N₀ ≤ N}) : a ∈ ocyTopDomain N.1 d := hqa ▸ hq N.1 N.2 ia
  let hb (N : {N : ℕ+ // N₀ ≤ N}) : b ∈ ocyTopDomain N.1 d := hqb ▸ hq N.1 N.2 ib
  have hp := hfinite rows HN hrm hr hri hHNm hHN a b hab j k m x y t
    N₀ hx hy ht ha hb g hg f hf
  -- The finite-model inequality passes through the joint vector limit.
  have hc := finite_vector_bridge_comparison P _ _ hdist hab B l r s ia ib t g f ?_
  · simpa only [hxl, hyr, hts, hqa, hqb] using hc.2.2.2
  · filter_upwards [hp] with N hN
    intro hbridge hleft hright
    -- Transport the supplied certificates along the coordinate identities.
    have hi := And.intro hbridge (And.intro hleft hright)
    have hi' : (∀ ω, Integrable (fun v : C(Set.Icc a b, ℝ) => f (fun i => v (t i)))
        (PathLaws.brownianBridgeLaw hab (HN N.1 ω ⟨a, ha N⟩)
          (HN N.1 ω ⟨b, hb N⟩) B : Measure C(Set.Icc a b, ℝ))) ∧
        Integrable (fun ω => g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
          fun i => HN N.1 ω ⟨(y i).1, hy N i⟩) *
          (∫ v, f (fun i => v (t i)) ∂(PathLaws.brownianBridgeLaw hab
            (HN N.1 ω ⟨a, ha N⟩) (HN N.1 ω ⟨b, hb N⟩) B : Measure C(Set.Icc a b, ℝ)))) P ∧
        Integrable (fun ω => g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
          fun i => HN N.1 ω ⟨(y i).1, hy N i⟩) *
          f (fun i => HN N.1 ω ⟨(t i).1, ht N i⟩)) P := by
      simpa only [hxl, hyr, hts, hqa, hqb] using hi
    have hN' := hN hi'.1 hi'.2.1 hi'.2.2
    simpa only [hxl, hyr, hts, hqa, hqb] using hN'
end KPZErgodicity
