module

public import KPZErgodicity.Main.Shape.CghGuardedFall
public import KPZErgodicity.Main.Shape.CghLimitConditionalOrder
public import KPZErgodicity.Main.Shape.GreenReferenceTailFromCgh

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

/-- A continuous parabolic fall on a closed set of times is measurable, as in
the compact-interval fall argument of `cgh_guarded_forward_fall_le`. -/
theorem measurable_cgh_parabolic_fall {l h : ℝ}
    (K : Set (Set.Icc l h)) (hK : IsClosed K) (r : ℝ) :
    MeasurableSet {p : C(Set.Icc l h, ℝ) |
      ∃ u, u ∈ K ∧ p u + u.1 ^ 2 / 2 ≤ r} := by
  -- Project the closed crossing condition from the compact time interval.
  have hc : IsClosed {q : C(Set.Icc l h, ℝ) × Set.Icc l h |
      q.2 ∈ K ∧ q.1 q.2 + q.2.1 ^ 2 / 2 ≤ r} :=
    (hK.preimage continuous_snd).inter
      (isClosed_le (continuous_eval.add
        (((continuous_subtype_val.comp continuous_snd).pow 2).div_const 2))
        continuous_const)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp.measurableSet using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]

/-- The parabolic fall event in `cgh_guarded_forward_fall_le` is downward
closed under the pointwise order on paths. -/
theorem cgh_parabolic_fall_isLowerSet {l h : ℝ}
    (K : Set (Set.Icc l h)) (r : ℝ) :
    IsLowerSet {p : C(Set.Icc l h, ℝ) |
      ∃ u, u ∈ K ∧ p u + u.1 ^ 2 / 2 ≤ r} := by
  -- The same crossing time works after lowering the whole path.
  intro p q hpq ⟨u, hu, hfall⟩
  have hle : q u ≤ p u := hpq u
  exact ⟨u, hu, by linarith only [hle, hfall]⟩

/-- The unknown-centered profile differs by a deterministic constant from the
temperature-one profile of `cgh_first_curve_dominates_free_bridge_of_finite_ocy`;
compare `cgh_unknown_centered_measurable_profile` and `eq:Upsilon`. -/
theorem cgh_centered_profile_eq_shift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : GreensCDRP.NormalizedGreenField Ω)
    (d : Set.Ioi (0 : ℝ)) (a₀ : ℝ) (H R : Ω → C(ℝ, ℝ))
    (hH : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
      H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
          a₀ * d) + v ^ 2 / 2)
    (hR : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
      R ω v = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ v) :
    ∀ᵐ ω ∂P, ∀ v : ℝ,
      H ω v = R ω v - (d : ℝ) ^ (-(1 / 3 : ℝ)) * ((d : ℝ) / 24 + a₀ * d) := by
  -- Both measurable versions agree with their formulas on the common event.
  filter_upwards [hH, hR] with ω ⟨hz, hHω⟩ ⟨hz', hRω⟩
  intro v
  have h := hHω v
  have hr := hRω v
  simp only [cghScaledHeight, one_mul] at hr
  -- The two positive Green witnesses denote the same field.
  linarith only [h, hr]

/-- Translating both endpoints translates the free bridge law, by the affine
bridge representation `brownianBridgeLaw`. -/
theorem cgh_map_add_const_brownianBridgeLaw {a b : ℝ} (hab : a < b)
    (y x k : ℝ) (B : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (PathLaws.brownianBridgeLaw hab y x B : Measure C(Set.Icc a b, ℝ)).map
      (fun p => p + ContinuousMap.const (Set.Icc a b) k) =
    (PathLaws.brownianBridgeLaw hab (y + k) (x + k) B : Measure C(Set.Icc a b, ℝ)) := by
  -- Apply the same pointwise translation to the affine bridge sample map.
  have hm : Measurable (fun p : C(Set.Icc a b, ℝ) =>
      p + ContinuousMap.const (Set.Icc a b) k) :=
    (continuous_id.add continuous_const).measurable
  change ((B : Measure C(ℝ≥0, ℝ)).map (PathLaws.brownianBridgePath hab y x)).map _ =
    (B : Measure C(ℝ≥0, ℝ)).map (PathLaws.brownianBridgePath hab (y + k) (x + k))
  rw [Measure.map_map hm (PathLaws.measurable_brownianBridgePath hab y x)]
  congr 1
  funext w
  ext t
  change (w ⟨t.1 - a, sub_nonneg.mpr t.2.1⟩ -
    (t.1 - a) / (b - a) * w ⟨b - a, sub_nonneg.mpr hab.le⟩ +
    y + (t.1 - a) / (b - a) * (x - y)) + k =
    w ⟨t.1 - a, sub_nonneg.mpr t.2.1⟩ -
    (t.1 - a) / (b - a) * w ⟨b - a, sub_nonneg.mpr hab.le⟩ +
    (y + k) + (t.1 - a) / (b - a) * ((x + k) - (y + k))
  ring

/-- The conditional order in `ae_conditional_bridge_stochastically_dominated_of_observation`
implies its weighted inequality for bounded continuous segment and exterior tests. -/
theorem cgh_weighted_of_conditional_order
    {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {a b : ℝ} (hab : a < b)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ProbabilityMeasure C(ℝ≥0, ℝ))
    (V : Ω → C(Set.Icc a b, ℝ)) (O : Ω → Y)
    (hV : Measurable V) (hO : Measurable O)
    (e₀ e₁ : Y → ℝ) (he₀ : Continuous e₀) (he₁ : Continuous e₁)
    (horder : ∀ᵐ ω ∂P, PathLaws.is_stochastically_dominated
      (PathLaws.brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) B : Measure _)
      (condDistrib V O P (O ω)))
    (f : C(Set.Icc a b, ℝ) →ᵇ ℝ) (hf : Monotone f)
    (g : Y →ᵇ ℝ) (hg : ∀ y, 0 ≤ g y) :
    (∀ ω, Integrable f (PathLaws.brownianBridgeLaw hab
      (e₀ (O ω)) (e₁ (O ω)) B : Measure _)) ∧
    Integrable (fun ω => g (O ω) * (∫ v, f v ∂(PathLaws.brownianBridgeLaw hab
      (e₀ (O ω)) (e₁ (O ω)) B : Measure _))) P ∧
    Integrable (fun ω => g (O ω) * f (V ω)) P ∧
    (∫ ω, g (O ω) * (∫ v, f v ∂(PathLaws.brownianBridgeLaw hab
      (e₀ (O ω)) (e₁ (O ω)) B : Measure _)) ∂P) ≤
    ∫ ω, g (O ω) * f (V ω) ∂P := by
  let ρ := P.map O
  let κ := condDistrib V O P
  let A : Y → ℝ := fun y => ∫ v, f v ∂κ y
  let D : Y → ℝ := fun y => ∫ v, f v ∂(PathLaws.brownianBridgeLaw hab
    (e₀ y) (e₁ y) B : Measure C(Set.Icc a b, ℝ))
  -- Both conditional and free expectations are measurable and uniformly bounded.
  have hA : StronglyMeasurable A := by
    have h := f.continuous.measurable.stronglyMeasurable.comp_measurable
      (measurable_snd : Measurable (Prod.snd : Y × C(Set.Icc a b, ℝ) → _))
    exact h.integral_condDistrib
  have hD : Continuous D :=
    PathLaws.BrownianBridgeGibbs.continuous_bridge_expectation_of_endpoints hab B f e₀ e₁ he₀ he₁
  have hAi : Integrable A ρ := by
    apply Integrable.mono' (integrable_const ‖f‖) hA.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => f.norm_integral_le_norm (κ y))
  have hDi : Integrable D ρ := by
    apply Integrable.mono' (integrable_const ‖f‖) hD.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => f.norm_integral_le_norm _)
  have hgA : Integrable (fun y => g y * A y) ρ :=
    hAi.bdd_mul g.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => g.norm_coe_le_norm y))
  have hgD : Integrable (fun y => g y * D y) ρ :=
    hDi.bdd_mul g.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => g.norm_coe_le_norm y))
  -- Pull the weighted inequality back to the original probability space.
  have hiA : Integrable (fun ω => g (O ω) * A (O ω)) P :=
    (integrable_map_measure (g.continuous.measurable.stronglyMeasurable.mul hA).aestronglyMeasurable
      hO.aemeasurable).mp hgA
  have hiD : Integrable (fun ω => g (O ω) * D (O ω)) P :=
    (integrable_map_measure (g.continuous.mul hD).measurable.aestronglyMeasurable
      hO.aemeasurable).mp hgD
  have hle : (∫ ω, g (O ω) * D (O ω) ∂P) ≤
      ∫ ω, g (O ω) * A (O ω) ∂P := by
    apply integral_mono_ae hiD hiA
    filter_upwards [horder] with ω hω
    have htest := hω f f.continuous.measurable
      ⟨‖f‖, fun p => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm p⟩ hf
    exact mul_le_mul_of_nonneg_left htest.2.2 (hg (O ω))
  -- Disintegrate the joint exterior/segment law to identify the right side.
  let G := (g.compContinuous ⟨Prod.fst, continuous_fst⟩) *
    (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have : IsFiniteMeasure (P.map fun ω => (O ω, V ω)) := P.isFiniteMeasure_map _
  have hG := G.integrable (μ := P.map (fun ω => (O ω, V ω)))
  have hiG : Integrable (fun ω => g (O ω) * f (V ω)) P :=
    (integrable_map_measure G.continuous.measurable.aestronglyMeasurable
      (hO.prodMk hV).aemeasurable).mp hG
  have hAJ : (∫ ω, g (O ω) * A (O ω) ∂P) = ∫ ω, g (O ω) * f (V ω) ∂P := by
    calc
      _ = ∫ y, g y * A y ∂ρ := by
        simpa only [Pi.mul_apply] using (integral_map hO.aemeasurable
          (g.continuous.measurable.stronglyMeasurable.mul hA).aestronglyMeasurable).symm
      _ = ∫ y, ∫ v, G (y, v) ∂κ y ∂ρ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [G, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
          BoundedContinuousFunction.coe_compContinuous, Function.comp_apply,
          ContinuousMap.coe_mk, integral_const_mul, A]
      _ = ∫ z, G z ∂(ρ ⊗ₘ κ) := (Measure.integral_compProd (G.integrable (μ := ρ ⊗ₘ κ))).symm
      _ = ∫ ω, g (O ω) * f (V ω) ∂P := by
        rw [show ρ ⊗ₘ κ = P.map (fun ω => (O ω, V ω)) from
          compProd_map_condDistrib hO.aemeasurable hV.aemeasurable]
        rw [integral_map (hO.prodMk hV).aemeasurable G.continuous.measurable.aestronglyMeasurable]
        rfl
  exact ⟨fun ω => f.integrable (μ := PathLaws.brownianBridgeLaw hab
    (e₀ (O ω)) (e₁ (O ω)) B), hiD, hiG, hAJ ▸ hle⟩

/-- A deterministic vertical shift transfers the conditional order of
`cgh_first_curve_dominates_free_bridge_of_finite_ocy` to any measurable
version of the shifted path. -/
theorem cgh_conditional_order_of_shift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ProbabilityMeasure C(ℝ≥0, ℝ)) (R H : Ω → C(ℝ, ℝ))
    (hR : Measurable R) (hH : Measurable H) (k : ℝ)
    (hshift : ∀ᵐ ω ∂P, ∀ x, H ω x = R ω x + k)
    {a b : ℝ} (hab : a < b)
    (horder : ∀ᵐ ω ∂P, PathLaws.is_stochastically_dominated
      (PathLaws.brownianBridgeLaw hab (R ω a) (R ω b) B : Measure _)
      (conditionalCghTopLaw P R a b ω)) :
    ∀ᵐ ω ∂P, PathLaws.is_stochastically_dominated
      (PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) B : Measure _)
      (conditionalCghTopLaw P H a b ω) := by
  let : LocallyCompactSpace (Set.Iic a) := isClosed_Iic.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici b) := isClosed_Ici.locallyCompactSpace
  let O := cghTopExterior a b
  let V := cghTopSegment a b
  let T : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) :=
    fun p => p + ContinuousMap.const _ k
  let E : CGHExteriorPaths a b → CGHExteriorPaths a b := fun q =>
    (q.1 + ContinuousMap.const _ k, q.2 + ContinuousMap.const _ k)
  have hT : Continuous T := continuous_id.add continuous_const
  have hE : Continuous E := (continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const)
  have hO : Continuous O := (ContinuousMap.continuous_restrict (Set.Iic a)).prodMk
    (ContinuousMap.continuous_restrict (Set.Ici b))
  have hV : Continuous V := ContinuousMap.continuous_restrict (Set.Icc a b)
  let e₀ : CGHExteriorPaths a b → ℝ := fun q => q.1 ⟨a, le_rfl⟩
  let e₁ : CGHExteriorPaths a b → ℝ := fun q => q.2 ⟨b, le_rfl⟩
  have he₀ : Continuous e₀ := (continuous_eval_const _).comp continuous_fst
  have he₁ : Continuous e₁ := (continuous_eval_const _).comp continuous_snd
  -- Weighted inequalities for the actual observation imply its simultaneous order.
  apply PathLaws.BrownianBridgeGibbs.ae_conditional_bridge_stochastically_dominated_of_observation
    hab B P (V ∘ H) (O ∘ H) (hV.measurable.comp hH) (hO.measurable.comp hH)
    e₀ e₁ he₀ he₁
  intro f hf g hg
  let f₀ := f.compContinuous ⟨T, hT⟩
  let g₀ := g.compContinuous ⟨E, hE⟩
  have hf₀ : Monotone f₀ := by
    intro p q hp
    apply hf
    intro t
    change p t + k ≤ q t + k
    have ht : p t ≤ q t := hp t
    linarith only [ht]
  have hg₀ : ∀ y, 0 ≤ g₀ y := fun y => hg (E y)
  have hbase := cgh_weighted_of_conditional_order hab P B (V ∘ R) (O ∘ R)
    (hV.measurable.comp hR) (hO.measurable.comp hR) e₀ e₁ he₀ he₁
    horder f₀ hf₀ g₀ hg₀
  -- Translate the segment, exterior, endpoints and bridge on the common event.
  have hleft : (∫ ω, g₀ (O (R ω)) * (∫ v, f₀ v ∂(PathLaws.brownianBridgeLaw hab
      (e₀ (O (R ω))) (e₁ (O (R ω))) B : Measure _)) ∂P) =
      ∫ ω, g (O (H ω)) * (∫ v, f v ∂(PathLaws.brownianBridgeLaw hab
        (e₀ (O (H ω))) (e₁ (O (H ω))) B : Measure _)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hshift] with ω hω
    have ho : O (H ω) = E (O (R ω)) := by
      apply Prod.ext <;> ext t <;> simp only [O, E, cghTopExterior,
        ContinuousMap.restrict_apply, ContinuousMap.add_apply, ContinuousMap.const_apply, hω]
    have he0 : e₀ (O (H ω)) = e₀ (O (R ω)) + k := by
      simpa only [e₀, O, cghTopExterior, ContinuousMap.restrict_apply] using hω a
    have he1 : e₁ (O (H ω)) = e₁ (O (R ω)) + k := by
      simpa only [e₁, O, cghTopExterior, ContinuousMap.restrict_apply] using hω b
    rw [he0, he1, ho, ← cgh_map_add_const_brownianBridgeLaw hab _ _ k B,
      integral_map hT.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  have hright : (∫ ω, g₀ (O (R ω)) * f₀ (V (R ω)) ∂P) =
      ∫ ω, g (O (H ω)) * f (V (H ω)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hshift] with ω hω
    have ho : O (H ω) = E (O (R ω)) := by
      apply Prod.ext <;> ext t <;> simp only [O, E, cghTopExterior,
        ContinuousMap.restrict_apply, ContinuousMap.add_apply, ContinuousMap.const_apply, hω]
    have hv : V (H ω) = T (V (R ω)) := by
      ext t
      simp only [V, T, cghTopSegment, ContinuousMap.restrict_apply,
        ContinuousMap.add_apply, ContinuousMap.const_apply, hω]
    rw [ho, hv]
    rfl
  have hbound := hbase.2.2.2
  simp only [Function.comp_apply] at hbound ⊢
  rw [hleft, hright] at hbound
  exact hbound

/-- The unknown-centered version inherits the conditional order of
`cgh_first_curve_dominates_free_bridge_of_finite_ocy` on each fixed interval. -/
theorem cgh_unknown_centered_conditional_order {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : GreensCDRP.NormalizedGreenField Ω)
    (d : Set.Ioi (0 : ℝ)) (a₀ : ℝ) (B : ProbabilityMeasure C(ℝ≥0, ℝ))
    (H R : Ω → C(ℝ, ℝ)) (hH : Measurable H) (hR : Measurable R)
    (hactual : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
      H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
          a₀ * d) + v ^ 2 / 2)
    (href : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
      R ω v = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ v)
    {a b : ℝ} (hab : a < b)
    (horder : ∀ᵐ ω ∂P, PathLaws.is_stochastically_dominated
      (PathLaws.brownianBridgeLaw hab (R ω a) (R ω b) B : Measure _)
      (conditionalCghTopLaw P R a b ω)) :
    ∀ᵐ ω ∂P, PathLaws.is_stochastically_dominated
      (PathLaws.brownianBridgeLaw hab (H ω a) (H ω b) B : Measure _)
      (conditionalCghTopLaw P H a b ω) := by
  -- The two profile formulas differ by one deterministic height adjustment.
  have hs := cgh_centered_profile_eq_shift P Z d a₀ H R hactual href
  apply cgh_conditional_order_of_shift P B R H hR hH
    (-((d : ℝ) ^ (-(1 / 3 : ℝ)) * ((d : ℝ) / 24 + a₀ * d))) ?_ hab horder
  filter_upwards [hs] with ω hω
  intro x
  simpa only [sub_eq_add_neg] using hω x

/-- The measurable upper-event consequence of
`is_stochastically_dominated` follows by testing its indicator. -/
theorem cgh_order_measure_upper {a b : ℝ}
    (μ ν : Measure C(Set.Icc a b, ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (horder : PathLaws.is_stochastically_dominated μ ν)
    (S : Set C(Set.Icc a b, ℝ)) (hS : MeasurableSet S) (hupper : IsUpperSet S) :
    μ S ≤ ν S := by
  classical
  -- The upper-set property makes the measurable indicator a monotone test.
  let F : C(Set.Icc a b, ℝ) → ℝ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hb : ∃ C : ℝ, ∀ p, |F p| ≤ C := by
    refine ⟨1, ?_⟩
    intro p
    by_cases hp : p ∈ S <;> simp [F, hp]
  have hm : Monotone F := by
    intro p q hpq
    by_cases hp : p ∈ S
    · have hq := hupper hpq hp
      simp [F, hp, hq]
    · by_cases hq : q ∈ S <;> simp [F, hp, hq]
  -- Indicator integration gives the two event probabilities.
  have ht := (horder F hF hb hm).2.2
  simp only [F, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one] at ht
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp ht

/-- The measurable lower-event consequence of `is_stochastically_dominated`
uses the upper complement and the unit masses of the two probability laws. -/
theorem cgh_order_measure_lower {a b : ℝ}
    (μ ν : Measure C(Set.Icc a b, ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (horder : PathLaws.is_stochastically_dominated μ ν)
    (S : Set C(Set.Icc a b, ℝ)) (hS : MeasurableSet S) (hlower : IsLowerSet S) :
    ν S ≤ μ S := by
  -- Compare the upper complement, then subtract its mass from one.
  have hu : IsUpperSet Sᶜ := hlower.compl
  have h := cgh_order_measure_upper μ ν horder Sᶜ hS.compl hu
  have hc := tsub_le_tsub_left h (1 : ℝ≥0∞)
  have hμ : 1 - μ Sᶜ = μ S := by
    simpa only [measure_univ, compl_compl] using
      (measure_compl hS.compl (measure_ne_top μ Sᶜ)).symm
  have hν : 1 - ν Sᶜ = ν S := by
    simpa only [measure_univ, compl_compl] using
      (measure_compl hS.compl (measure_ne_top ν Sᶜ)).symm
  simpa only [hμ, hν] using hc

/-- The fall event in `cgh_guarded_forward_fall_le` and
`cgh_guarded_reverse_fall_le` decreases under the conditional path order. -/
theorem cgh_order_parabolic_fall {a b : ℝ}
    (μ ν : Measure C(Set.Icc a b, ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (horder : PathLaws.is_stochastically_dominated μ ν)
    (K : Set (Set.Icc a b)) (hK : IsClosed K) (r : ℝ) :
    ν {p | ∃ u, u ∈ K ∧ p u + u.1 ^ 2 / 2 ≤ r} ≤
      μ {p | ∃ u, u ∈ K ∧ p u + u.1 ^ 2 / 2 ≤ r} := by
  -- Use the common order event before choosing the threshold.
  exact cgh_order_measure_lower μ ν horder _ (measurable_cgh_parabolic_fall K hK r)
    (cgh_parabolic_fall_isLowerSet K r)

/-- Fixed-time upper evaluation is increasing, as used in the deterministic
first-hit step of `cgh_guarded_modulus_le`. -/
theorem cgh_order_parabolic_rise {a b : ℝ}
    (μ ν : Measure C(Set.Icc a b, ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (horder : PathLaws.is_stochastically_dominated μ ν)
    (t : Set.Icc a b) (r : ℝ) :
    μ {p | r ≤ p t + t.1 ^ 2 / 2} ≤ ν {p | r ≤ p t + t.1 ^ 2 / 2} := by
  -- Evaluation is continuous and pointwise order preserves the threshold.
  apply cgh_order_measure_upper μ ν horder _
    (measurableSet_le measurable_const ((ContinuousMap.measurable_eval t).add_const _))
  intro p q hpq hp
  have ht : p t ≤ q t := hpq t
  change r ≤ p t + t.1 ^ 2 / 2 at hp
  change r ≤ q t + t.1 ^ 2 / 2
  linarith only [ht, hp]

/-- CGH `p.locreg` supplies the forward fall, reverse fall and deterministic
first-hit rise comparisons in `green_reference_tail_from_cgh` for the
unknown-centered CDRP profile. -/
theorem green_reference_tail_of_cgh_continuum_domination
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hdom : ∀ (d : Set.Ioi (0 : ℝ)) (B : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun t w => w t) (B : Measure C(ℝ≥0, ℝ)) →
      ∃ R : Ω → C(ℝ, ℝ), Measurable R ∧
        (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
          ∀ x : ℝ, R ω x = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ x) ∧
        ∀ (l u : ℝ) (hlu : l < u), ∀ᵐ ω ∂P,
          PathLaws.is_stochastically_dominated
            (PathLaws.brownianBridgeLaw hlu (R ω l) (R ω u) B : Measure C(Set.Icc l u, ℝ))
            (conditionalCghTopLaw P R l u ω))
    (C : ℝ) (hC : 0 < C) :
    ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) := by
  -- The reference-tail estimate reduces the task to its three conditional events.
  apply green_reference_tail_from_cgh P W hW Z hZ C hC
  intro _ _ a₀ _ d hd H hH hactual B hB a haSmall s _
  obtain ⟨R, hR, href, horder⟩ := hdom d B hB
  refine ⟨?_, ?_, ?_⟩
  · -- On [0,2], take the simultaneous order before choosing the forward barrier.
    have h02 : (0 : ℝ) < 2 := by norm_num
    have hforward := cgh_unknown_centered_conditional_order P Z d a₀ B H R hH hR
      hactual href h02 (horder 0 2 h02)
    filter_upwards [hforward] with ω hω
    unfold conditionalCghTopLaw cghTopExterior cghTopSegment at hω
    exact cgh_order_parabolic_fall _ _ hω {u | u.1 ≤ (a : ℝ)}
      (isClosed_le continuous_subtype_val continuous_const)
      (H ω 0 - s * Real.sqrt (a : ℝ) / 2)
  · -- On [a-2,a], the reverse fall ranges over positions at or to the right of zero.
    let _ : StandardBorelSpace C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) :=
      interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
    have haa : (a : ℝ) - 2 < (a : ℝ) := by linarith only
    have hreverse := cgh_unknown_centered_conditional_order P Z d a₀ B H R hH hR
      hactual href haa (horder _ _ haa)
    filter_upwards [hreverse] with ω hω
    unfold conditionalCghTopLaw cghTopExterior cghTopSegment at hω
    exact cgh_order_parabolic_fall _ _ hω {u | 0 ≤ u.1}
      (isClosed_le continuous_const continuous_subtype_val)
      (H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2)
  · -- For each deterministic c, use the order on [c,2] and evaluate at a.
    intro c hc
    have hca : (c : ℝ) < a := hc
    have ha2 : (a : ℝ) ≤ 2 := by linarith only [haSmall]
    have hc2 : (c : ℝ) < 2 := hca.trans_le ha2
    have hrise := cgh_unknown_centered_conditional_order P Z d a₀ B H R hH hR
      hactual href hc2 (horder _ _ hc2)
    filter_upwards [hrise] with ω hω
    unfold conditionalCghTopLaw cghTopExterior cghTopSegment at hω
    exact cgh_order_parabolic_rise _ _ hω ⟨a, hca.le, ha2⟩
      (H ω 0 + s * Real.sqrt (a : ℝ) / 2)

end KPZErgodicity
