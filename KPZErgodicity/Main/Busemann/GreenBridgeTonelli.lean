module

public import KPZErgodicity.Main.Busemann.GreenBridgeMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace KPZErgodicity

/-- The weighted bridge mixed moment is integrable and obeys the exponential bound from
KM-PROVE-SHIFT-BRIDGE, `normalized_green_mixed_moment_exponential`. -/
theorem normalized_green_weighted_bridge_moment :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (a d t v y : ℝ) (had : a < d) (hdt : d < t)
        (E : Set ℝ) (_hE : MeasurableSet E) (F : ℝ → ℝ)
        (hF : Measurable F) (hFpos : ∀ u, 0 ≤ F u) (_hFi : IntegrableOn F E),
        Integrable (fun p : Ω × ℝ => F p.2 *
          (Z p.1 (⟨(a, v, d, p.2), had.le⟩, 1) *
           Z p.1 (⟨(d, p.2, t, y), hdt.le⟩, 1))) (P.prod (volume.restrict E)) ∧
        Integrable (fun ω => ∫ u in E, F u *
          (Z ω (⟨(a, v, d, u), had.le⟩, 1) *
           Z ω (⟨(d, u, t, y), hdt.le⟩, 1))) P ∧
        (∫ ω, (∫ u in E, F u *
          (Z ω (⟨(a, v, d, u), had.le⟩, 1) *
           Z ω (⟨(d, u, t, y), hdt.le⟩, 1))) ∂P) ≤
          C * Real.exp (C * (t - a)) * (∫ u in E, F u) := by
  obtain ⟨C, hC, hmoment⟩ := normalized_green_mixed_moment_exponential
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ a d t v y had hdt E hE F hF hFpos hFi
  let X : Ω × ℝ → ℝ := fun p => F p.2 *
    (Z p.1 (⟨(a, v, d, p.2), had.le⟩, 1) *
     Z p.1 (⟨(d, p.2, t, y), hdt.le⟩, 1))
  let B := C * Real.exp (C * (t - a))
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    (show IsClosed GreensCDRP.timeOrderedQuadruples from isClosed_le continuous_fst
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  -- Joint evaluation is measurable in the sample and the bridge endpoint.
  have hXm : Measurable X := by
    have h1 : Measurable (fun p : Ω × ℝ =>
        Z p.1 (⟨(a, v, d, p.2), had.le⟩, 1)) :=
      continuous_eval.measurable.comp ((hZ.1.comp measurable_fst).prodMk (by fun_prop))
    have h2 : Measurable (fun p : Ω × ℝ =>
        Z p.1 (⟨(d, p.2, t, y), hdt.le⟩, 1)) :=
      continuous_eval.measurable.comp ((hZ.1.comp measurable_fst).prodMk (by fun_prop))
    exact (hF.comp measurable_snd).mul (h1.mul h2)
  -- Fixed endpoint moments are integrable and bounded, with nonnegative samples.
  have hslice (u : ℝ) : Integrable (fun ω => X (ω, u)) P :=
    ((hmoment Ω P W hW Z hZ a v d u d u t y had hdt).1).const_mul (F u)
  have hpos (u : ℝ) : ∀ᵐ ω ∂P, 0 ≤ X (ω, u) := by
    filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hp
    exact mul_nonneg (hFpos u) (mul_nonneg (hp a v d u 1 had.le).le
      (hp d u t y 1 hdt.le).le)
  have hbound (u : ℝ) : (∫ ω, ‖X (ω, u)‖ ∂P) ≤ B * F u := by
    have heq : (∫ ω, ‖X (ω, u)‖ ∂P) = ∫ ω, X (ω, u) ∂P := by
      apply integral_congr_ae
      filter_upwards [hpos u] with ω hp
      exact Real.norm_of_nonneg hp
    rw [heq]
    change (∫ ω, F u * (Z ω (⟨(a, v, d, u), had.le⟩, 1) *
      Z ω (⟨(d, u, t, y), hdt.le⟩, 1)) ∂P) ≤ B * F u
    rw [integral_const_mul]
    have hb := (hmoment Ω P W hW Z hZ a v d u d u t y had hdt).2
    have hd : (d - a) + (t - d) = t - a := by ring
    rw [hd] at hb
    exact (mul_le_mul_of_nonneg_left hb (hFpos u)).trans_eq (mul_comm _ _)
  -- Tonelli's integrability criterion is controlled by the integrable weight.
  have hnorm : Integrable (fun u => ∫ ω, ‖X (ω, u)‖ ∂P) (volume.restrict E) := by
    apply (hFi.const_mul B).mono_nonneg
      (hXm.aestronglyMeasurable.prod_swap.norm.integral_prod_right') (Eventually.of_forall fun u => integral_nonneg fun _ => norm_nonneg _)
    exact Eventually.of_forall hbound
  have hXi : Integrable X (P.prod (volume.restrict E)) :=
    (integrable_prod_iff' hXm.aestronglyMeasurable).2 ⟨Eventually.of_forall hslice, hnorm⟩
  refine ⟨hXi, hXi.integral_prod_left, ?_⟩
  -- Exchange the integrals and integrate the fixed-endpoint bound.
  change (∫ ω, (∫ u in E, X (ω, u)) ∂P) ≤ B * ∫ u in E, F u
  rw [integral_integral_swap hXi, ← integral_const_mul]
  apply integral_mono hXi.integral_prod_right (hFi.const_mul B)
  intro u
  calc
    (∫ ω, X (ω, u) ∂P) = ∫ ω, ‖X (ω, u)‖ ∂P := by
      apply integral_congr_ae
      filter_upwards [hpos u] with ω hp
      exact (Real.norm_of_nonneg hp).symm
    _ ≤ B * F u := hbound u

end KPZErgodicity

end
