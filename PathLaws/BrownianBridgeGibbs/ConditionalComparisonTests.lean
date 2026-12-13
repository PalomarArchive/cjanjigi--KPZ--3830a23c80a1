module

public import PathLaws.BrownianBridgeGibbs.WeakComparisonTransfer
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! Exterior endpoint tests for conditional bridge comparisons. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PathLaws.BrownianBridgeGibbs

/-- Continuous endpoint readouts give a continuous free-bridge expectation;
this is the endpoint-continuity step of `weak_exterior_comparison`. -/
theorem continuous_bridge_expectation_of_endpoints {Y : Type*} [TopologicalSpace Y]
    {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(Set.Icc a b, ℝ) →ᵇ ℝ) (e₀ e₁ : Y → ℝ)
    (he₀ : Continuous e₀) (he₁ : Continuous e₁) :
    Continuous (fun y => ∫ v, f v ∂(brownianBridgeLaw hab (e₀ y) (e₁ y) W :
      Measure C(Set.Icc a b, ℝ))) := by
  -- Compose weak continuity of the bridge law with the two endpoint readouts.
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    ((continuous_brownianBridgeLaw hab W).comp (he₀.prodMk he₁))

/-- A bounded continuous segment test has a continuous free-bridge expectation
as a function of the exterior paths. This is the endpoint continuity used by
`weak_exterior_comparison`. -/
theorem continuous_exterior_bridge_expectation {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (f : C(Set.Icc a b, ℝ) →ᵇ ℝ) :
    Continuous (fun q : C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ) =>
      ∫ v, f v ∂(brownianBridgeLaw hab (q.1 ⟨a, le_rfl⟩) (q.2 ⟨b, le_rfl⟩) W :
        Measure C(Set.Icc a b, ℝ))) := by
  -- Evaluate the exterior endpoints and apply weak continuity of the bridge law.
  exact continuous_bridge_expectation_of_endpoints hab W f _ _
    ((continuous_eval_const (⟨a, le_rfl⟩ : Set.Iic a)).comp continuous_fst)
    ((continuous_eval_const (⟨b, le_rfl⟩ : Set.Ici b)).comp continuous_snd)

private theorem ae_nonneg_of_nonneg_continuous_tests {X : Type*} [TopologicalSpace X] [NormalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (d : X → ℝ) (hd : Integrable d μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖d x‖ ≤ C)
    (htest : ∀ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∫ x, g x * d x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ d x := by
  -- Reduce almost-sure positivity to integrals over measurable sets.
  apply ae_nonneg_of_forall_setIntegral_nonneg hd
  intro s hs _
  let I : X → ℝ := s.indicator (fun _ => 1)
  have hI : Integrable I μ := (integrable_const 1).indicator hs
  have hI0 : ∀ x, 0 ≤ I x := by
    intro x
    by_cases hx : x ∈ s <;> simp [I, hx]
  have hId : Integrable (fun x => I x * d x) μ :=
    hd.bdd_mul (c := 1) hI.aestronglyMeasurable (by
      filter_upwards [] with x
      by_cases hx : x ∈ s <;> simp [I, hx])
  have htarget : (∫ x, I x * d x ∂μ) = ∫ x in s, d x ∂μ := by
    rw [← integral_indicator hs]
    congr 1
    ext x
    by_cases hx : x ∈ s <;> simp [I, hx]
  rw [← htarget]
  have hgoal : -(∫ x, I x * d x ∂μ) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    -- Approximate the indicator and clip the test at zero.
    obtain ⟨g, hg, hgi⟩ := hI.exists_boundedContinuous_integral_sub_le hδ
    let k : X →ᵇ ℝ := g ⊔ 0
    have hk0 : ∀ x, 0 ≤ k x := fun x => le_max_right _ _
    have hki : Integrable (fun x => k x * d x) μ :=
      hd.bdd_mul (c := ‖k‖) k.continuous.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => k.norm_coe_le_norm x)
    have herr : ∀ x, ‖I x - k x‖ ≤ ‖I x - g x‖ := by
      intro x
      have hh := abs_max_sub_max_le_abs (I x) (g x) 0
      simpa [k, max_eq_left (hI0 x), Real.norm_eq_abs] using hh
    have hnorm : Integrable (fun x => ‖I x - g x‖) μ := (hI.sub hgi).norm
    have hmajor : Integrable (fun x => C * ‖I x - g x‖) μ := hnorm.const_mul C
    -- Uniform boundedness controls the tested integral error.
    have hestimate : ‖∫ x, (I x - k x) * d x ∂μ‖ ≤ C * δ := by
      calc
        _ ≤ ∫ x, C * ‖I x - g x‖ ∂μ := by
          apply norm_integral_le_of_norm_le hmajor
          filter_upwards [] with x
          rw [norm_mul]
          calc
            ‖I x - k x‖ * ‖d x‖ ≤ ‖I x - g x‖ * C :=
              mul_le_mul (herr x) (hbound x) (norm_nonneg _) (norm_nonneg _)
            _ = C * ‖I x - g x‖ := mul_comm _ _
        _ = C * (∫ x, ‖I x - g x‖ ∂μ) := integral_const_mul _ _
        _ ≤ C * δ := mul_le_mul_of_nonneg_left hg hC
    have ht := htest k hk0
    have heq : (∫ x, (I x - k x) * d x ∂μ) =
        (∫ x, I x * d x ∂μ) - ∫ x, k x * d x ∂μ := by
      rw [← integral_sub hId hki]
      congr 1
      ext x
      ring
    rw [heq, Real.norm_eq_abs] at hestimate
    have hh := (abs_le.mp hestimate).1
    have hc : C * δ ≤ ε := by
      dsimp [δ]
      have : C / (C + 1) ≤ 1 := (div_le_one (by linarith : 0 < C + 1)).2 (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hε.le,
        mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)]
    linarith
  linarith

/-- A weighted comparison implies the fixed-test conditional comparison for an
arbitrary measurable exterior observation, as in `ae_conditional_bridge_comparison`. -/
theorem ae_conditional_bridge_comparison_of_observation
    {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [NormalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Ω → C(Set.Icc a b, ℝ)) (O : Ω → Y) (hV : Measurable V) (hO : Measurable O)
    [ (μ.map O).WeaklyRegular ] (e₀ e₁ : Y → ℝ) (he₀ : Continuous e₀) (he₁ : Continuous e₁)
    (f : C(Set.Icc a b, ℝ) →ᵇ ℝ)
    (htest : ∀ g : Y →ᵇ ℝ, (∀ y, 0 ≤ g y) →
      (∫ ω, g (O ω) * (∫ v, f v ∂(brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W :
        Measure C(Set.Icc a b, ℝ))) ∂μ) ≤ ∫ ω, g (O ω) * f (V ω) ∂μ) :
    (∀ g : Y →ᵇ ℝ,
      Integrable (fun ω => g (O ω) * (∫ v, f v ∂(brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W :
        Measure C(Set.Icc a b, ℝ)))) μ ∧
      Integrable (fun ω => g (O ω) * f (V ω)) μ) ∧
    ∀ᵐ ω ∂μ,
      Integrable f (brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W : Measure C(Set.Icc a b, ℝ)) ∧
      Integrable f (condDistrib V O μ (O ω)) ∧
      (∫ v, f v ∂(brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W :
        Measure C(Set.Icc a b, ℝ))) ≤ ∫ v, f v ∂condDistrib V O μ (O ω) := by
  let ρ := μ.map O
  let κ := condDistrib V O μ
  let B : Y → ℝ := fun y =>
    ∫ v, f v ∂(brownianBridgeLaw hab (e₀ y) (e₁ y) W : Measure C(Set.Icc a b, ℝ))
  let A : Y → ℝ := fun y => ∫ v, f v ∂κ y
  have hB : Continuous B := continuous_bridge_expectation_of_endpoints hab W f e₀ e₁ he₀ he₁
  -- Pull bounded continuous tests back from the exterior and joint laws.
  have htests_integrable : ∀ g : Y →ᵇ ℝ,
      Integrable (fun p => g (O p) * B (O p)) μ ∧
      Integrable (fun p => g (O p) * f (V p)) μ := by
    intro g
    let Bc : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨B, hB⟩ (2 * ‖f‖) (by
      intro x y
      have hx : ‖B x‖ ≤ ‖f‖ := f.norm_integral_le_norm _
      have hy : ‖B y‖ ≤ ‖f‖ := f.norm_integral_le_norm _
      calc
        dist (B x) (B y) ≤ ‖B x‖ + ‖B y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * ‖f‖ := by linarith)
    let G := (g.compContinuous ⟨Prod.fst, continuous_fst⟩) *
      (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
    constructor
    · exact (integrable_map_measure (g * Bc).continuous.aestronglyMeasurable hO.aemeasurable).mp
        ((g * Bc).integrable (μ := μ.map O))
    · exact (integrable_map_measure G.continuous.aestronglyMeasurable
        (hO.prodMk hV).aemeasurable).mp
        (G.integrable (μ := μ.map (fun p => (O p, V p))))
  have hA : StronglyMeasurable A := by
    have hf : StronglyMeasurable (fun p : Y × C(Set.Icc a b, ℝ) => f p.2) :=
      f.continuous.measurable.stronglyMeasurable.comp_measurable measurable_snd
    exact hf.integral_condDistrib
  have hboundA : ∀ q, ‖A q‖ ≤ ‖f‖ := fun q => f.norm_integral_le_norm (κ q)
  have hboundB : ∀ q, ‖B q‖ ≤ ‖f‖ := fun q => f.norm_integral_le_norm _
  -- The two kernel expectations are measurable and uniformly bounded.
  have hDint : Integrable (fun q => A q - B q) ρ := by
    apply Integrable.mono' (integrable_const (2 * ‖f‖))
      (hA.aestronglyMeasurable.sub hB.measurable.aestronglyMeasurable)
    filter_upwards [] with q
    calc
      ‖A q - B q‖ ≤ ‖A q‖ + ‖B q‖ := norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by linarith [hboundA q, hboundB q]
  have hDtest : ∀ g : Y →ᵇ ℝ,
      (∀ q, 0 ≤ g q) → 0 ≤ ∫ q, g q * (A q - B q) ∂ρ := by
    intro g hg
    -- Disintegrate the joint exterior and segment law for the actual test.
    let G := (g.compContinuous ⟨Prod.fst, continuous_fst⟩) *
      (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
    have hAJ : (∫ q, g q * A q ∂ρ) = ∫ p, g (O p) * f (V p) ∂μ := by
      calc
        _ = ∫ q, ∫ v, G (q, v) ∂κ q ∂ρ := by
          apply integral_congr_ae
          filter_upwards [] with q
          simp only [G, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
            BoundedContinuousFunction.coe_compContinuous, Function.comp_apply,
            ContinuousMap.coe_mk, integral_const_mul, A]
        _ = ∫ z, G z ∂(ρ ⊗ₘ κ) := (Measure.integral_compProd (G.integrable (μ := ρ ⊗ₘ κ))).symm
        _ = ∫ p, g (O p) * f (V p) ∂μ := by
          rw [show ρ ⊗ₘ κ = μ.map (fun p => (O p, V p)) from
            compProd_map_condDistrib hO.aemeasurable hV.aemeasurable]
          rw [integral_map (hO.prodMk hV).aemeasurable G.continuous.measurable.aestronglyMeasurable]
          rfl
    -- The free expectation already factors through the exterior restriction.
    have hBJ : (∫ q, g q * B q ∂ρ) = ∫ p, g (O p) * B (O p) ∂μ := by
      exact integral_map hO.aemeasurable
        (g.continuous.mul hB).measurable.aestronglyMeasurable
    have hAint : Integrable A ρ := by
      exact Integrable.mono' (integrable_const ‖f‖) hA.aestronglyMeasurable
        (Filter.Eventually.of_forall hboundA)
    have hBint : Integrable B ρ := by
      exact Integrable.mono' (integrable_const ‖f‖) hB.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall hboundB)
    have hgA := hAint.bdd_mul g.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => g.norm_coe_le_norm q))
    have hgB := hBint.bdd_mul g.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => g.norm_coe_le_norm q))
    have hin : (∫ q, g q * (A q - B q) ∂ρ) =
        (∫ q, g q * A q ∂ρ) - ∫ q, g q * B q ∂ρ := by
      rw [← integral_sub hgA hgB]
      congr 1
      ext q
      ring
    rw [hin, hAJ, hBJ]
    have hh := htest g hg
    change (∫ p, g (O p) * B (O p) ∂μ) ≤
      ∫ p, g (O p) * f (V p) ∂μ at hh
    exact sub_nonneg.mpr hh
  -- Extend the comparison to indicator tests and pull it back along the exterior map.
  have hD := ae_nonneg_of_nonneg_continuous_tests ρ (fun q => A q - B q) hDint (2 * ‖f‖)
    (by positivity) (fun q => by
      calc
        ‖A q - B q‖ ≤ ‖A q‖ + ‖B q‖ := norm_sub_le _ _
        _ ≤ 2 * ‖f‖ := by linarith [hboundA q, hboundB q]) hDtest
  have hD' : ∀ᵐ p ∂μ, 0 ≤ A (O p) - B (O p) := by
    exact ae_of_ae_map hO.aemeasurable hD
  refine ⟨htests_integrable, ?_⟩
  filter_upwards [hD'] with p hp
  exact ⟨f.integrable (μ := (brownianBridgeLaw hab (e₀ (O p)) (e₁ (O p)) W : Measure C(Set.Icc a b, ℝ))),
    f.integrable (μ := κ (O p)), sub_nonneg.mp hp⟩

/-- An exterior-tested comparison yields the almost-sure conditional bridge
comparison for a fixed bounded continuous segment test. This is the conditional
form of `weak_exterior_comparison`. -/
theorem ae_conditional_bridge_comparison {a b : ℝ} (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (ν : ProbabilityMeasure C(ℝ, ℝ)) (f : C(Set.Icc a b, ℝ) →ᵇ ℝ)
    (htest : ∀ g : (C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)) →ᵇ ℝ,
      (∀ q, 0 ≤ g q) →
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          f (p.comp ⟨Subtype.val, continuous_subtype_val⟩) ∂(ν : Measure C(ℝ, ℝ))) :
    (∀ g : (C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)) →ᵇ ℝ,
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ)))) (ν : Measure C(ℝ, ℝ)) ∧
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          f (p.comp ⟨Subtype.val, continuous_subtype_val⟩)) (ν : Measure C(ℝ, ℝ))) ∧
    ∀ᵐ p ∂(ν : Measure C(ℝ, ℝ)),
      Integrable f (brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ)) ∧
      Integrable f (condDistrib
        (fun p : C(ℝ, ℝ) => p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)))
        (fun p : C(ℝ, ℝ) => (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Iic a, ℝ)),
          p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici b, ℝ))))
        (ν : Measure C(ℝ, ℝ))
        (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)) ∧
      (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ≤
      ∫ v, f v ∂condDistrib
        (fun p : C(ℝ, ℝ) => p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)))
        (fun p : C(ℝ, ℝ) => (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Iic a, ℝ)),
          p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici b, ℝ))))
        (ν : Measure C(ℝ, ℝ))
        (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩) := by
  let : LocallyCompactSpace (Set.Iic a) := isClosed_Iic.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici b) := isClosed_Ici.locallyCompactSpace
  -- Restrict the full path to the segment and its two exterior half-lines.
  let O : C(ℝ, ℝ) → C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ) := fun p =>
    (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let V : C(ℝ, ℝ) → C(Set.Icc a b, ℝ) := fun p =>
    p.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hO : Continuous O := (ContinuousMap.continuous_precomp _).prodMk (ContinuousMap.continuous_precomp _)
  have hV : Continuous V := ContinuousMap.continuous_precomp _
  -- Apply the general comparison with endpoint evaluation.
  exact ae_conditional_bridge_comparison_of_observation hab W (ν : Measure C(ℝ, ℝ))
    V O hV.measurable hO.measurable
    (fun q => q.1 ⟨a, le_rfl⟩) (fun q => q.2 ⟨b, le_rfl⟩)
    ((continuous_eval_const (⟨a, le_rfl⟩ : Set.Iic a)).comp continuous_fst)
    ((continuous_eval_const (⟨b, le_rfl⟩ : Set.Ici b)).comp continuous_snd) f htest

end PathLaws.BrownianBridgeGibbs
