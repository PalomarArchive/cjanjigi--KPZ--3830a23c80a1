module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.TwoSidedDeparture

@[expose] public section

/-!
# Gaussian deconvolution for the two queue outputs

The approved H, Appendix A.1 reduction of Z, cor:Burke, preserves the input
sum and makes the output difference a measurable function of the input difference.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open PathLaws PathLaws.Queues

namespace PathLaws.StationaryOCY.TwoOutput

/-- H `QPDpRp`: subtracting the first input makes the departure depend
only on the difference of the two inputs. -/
theorem departure_common_path (β : PositiveTemperature)
    (B Y B' Y' D D' : PinnedPath)
    (hD : is_d β B Y D) (hD' : is_d β B' Y' D')
    (hW : ∀ x, Y x - B x = Y' x - B' x) (t : ℝ) :
    D t - B t = D' t - B' t := by
  obtain ⟨p, hp, hd⟩ := hD
  obtain ⟨p', hp', hd'⟩ := hD'
  -- Equal difference paths have equal unnormalized integral weights.
  have hI (x : ℝ) : queueWeightIntegral β p x = queueWeightIntegral β p' x := by
    unfold queueWeightIntegral queueWeight
    simp only [hp, hp']
    simp_rw [hW]
  -- The endpoint terms cancel after subtracting the first input.
  rw [hd, hd', d, d, q_eq_log_weightIntegral, q_eq_log_weightIntegral,
    q_eq_log_weightIntegral, q_eq_log_weightIntegral, hI, hI]
  simp only [hp, hp', B.property, Y.property, B'.property, Y'.property,
    sub_self, zero_add]
  ring

/-- H `QPDpRp`: the two queue outputs preserve the sum of the inputs. -/
theorem queue_output_sum (β : PositiveTemperature) (B Y R D : PinnedPath)
    (hR : is_r β B Y R) (hD : is_d β B Y D) (t : ℝ) :
    R t + D t = B t + Y t := by
  obtain ⟨p, hp, hr⟩ := hR
  obtain ⟨p', hp', hd⟩ := hD
  have he : p = p' := Subtype.ext (hp.trans hp'.symm)
  subst p'
  rw [hr, hd, r, d]
  simp only [hp]
  ring

/-- H `thm:ocy`: the departure marginal determines the full product law
by sum/difference independence and Gaussian deconvolution. -/
theorem burke_product_law_of_departure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y R D : Ω → PinnedPath)
    (mB : AEMeasurable B P) (mY : AEMeasurable Y P)
    (mR : AEMeasurable R P) (mD : AEMeasurable D P)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).val) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).val) P 1 b)
    (hInd : IndepFun B Y P)
    (hgraph : ∀ᵐ ω ∂P, is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω))
    (hD : is_two_sided_brownian_with_drift (fun ω => (D ω).val) P 1 b) :
    IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P := by
  let S : Ω → C(ℝ, ℝ) := fun ω => (B ω).val + (Y ω).val
  let W : Ω → C(ℝ, ℝ) := fun ω => (Y ω).val - (B ω).val
  let V : Ω → C(ℝ, ℝ) := fun ω => (D ω).val - (R ω).val
  have hSW := brownian_sum_sub_independent_provider P _ _ 1 a b hB hY
    (hInd.comp measurable_subtype_coe measurable_subtype_coe)
  have hS : is_two_sided_brownian_with_drift S P 2 (a + b) := by
    simpa only [mul_one] using hSW.1
  have mV : AEMeasurable V P :=
    (measurable_subtype_coe.comp_aemeasurable mD).sub
      (measurable_subtype_coe.comp_aemeasurable mR)
  -- A zero-driver queue writes V as a measurable function of W alone.
  let z : PinnedPath := ⟨0, by simp⟩
  let pin : C(ℝ, ℝ) → PinnedPath := fun w =>
    ⟨reanchorPath 0 w, by simp [reanchorPath]⟩
  have mpin : Measurable pin :=
    (continuous_reanchorPath_provider 0).measurable.subtype_mk
  have hpin (ω : Ω) (t : ℝ) : pin (W ω) t = Y ω t - B ω t := by
    change (Y ω (t + 0) - B ω (t + 0)) - (Y ω 0 - B ω 0) = _
    rw [add_zero, (Y ω).property, (B ω).property, sub_self, sub_zero]
  have hdom : ∀ᵐ ω ∂P, queue_domain z (pin (W ω)) := by
    filter_upwards [brownian_left_slope P _ a hB, brownian_left_slope P _ b hY]
      with ω hω hω'
    have hz : has_left_slope z 0 := by
      change Tendsto (fun x : ℝ => (0 : ℝ) / x) atBot (𝓝 0)
      simpa only [zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0))
    have hw : has_left_slope (pin (W ω)) (b - a) := by
      change Tendsto (fun x => pin (W ω) x / x) atBot (𝓝 (b - a))
      simp_rw [hpin, sub_div]
      exact hω'.sub hω
    exact (queue_preserves_left_slopes_provider β z (pin (W ω)) 0 (b - a)
      hz hw (sub_pos.mpr hab)).1
  obtain ⟨dmap, _, mdmap, _, hdmap⟩ := queue_output_extensions β
  let f : C(ℝ, ℝ) → C(ℝ, ℝ) := fun w => (2 : ℝ) • (dmap (z, pin w)).val - w
  have mh : Measurable (fun w : C(ℝ, ℝ) => (z, pin w)) := measurable_const.prodMk mpin
  have mf : Measurable f :=
    ((measurable_subtype_coe.comp (mdmap.comp mh)).const_smul (2 : ℝ)).sub measurable_id
  have hVeq : (fun ω => f (W ω)) =ᵐ[P] V := by
    filter_upwards [hgraph, hdom] with ω hg hw
    have hd0 := (hdmap (z, pin (W ω)) hw).1
    have he := departure_common_path β (B ω) (Y ω) z (pin (W ω)) (D ω)
      (dmap (z, pin (W ω))) hg.2 hd0 (fun t => by
        change Y ω t - B ω t = pin (W ω) t - 0
        rw [hpin, sub_zero])
    ext t
    have hs := queue_output_sum β (B ω) (Y ω) (R ω) (D ω) hg.1 hg.2 t
    have ht := he t
    change 2 * dmap (z, pin (W ω)) t - (Y ω t - B ω t) = D ω t - R ω t
    change D ω t - B ω t = dmap (z, pin (W ω)) t - 0 at ht
    linarith only [hs, ht]
  have hi : IndepFun S V P :=
    (hSW.2.2.comp measurable_id mf).congr EventuallyEq.rfl hVeq
  -- Sum conservation identifies the given departure with the half-sum.
  have hhalf : (fun ω => (D ω).val) =ᵐ[P]
      (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) := by
    filter_upwards [hgraph] with ω hg
    ext t
    have hs := queue_output_sum β (B ω) (Y ω) (R ω) (D ω) hg.1 hg.2 t
    change D ω t = (1 / 2 : ℝ) * (B ω t + Y ω t + (D ω t - R ω t))
    linarith only [hs]
  have hdhalf := brownian_drift_of_identDistrib hD
    (IdentDistrib.of_ae_eq (measurable_subtype_coe.comp_aemeasurable mD) hhalf)
  have hv : is_two_sided_brownian_with_drift V P 2 (b - a) := by
    have h := is_two_sided_brownian_with_drift_of_half_add_provider P S V 2 (a + b) 1 b
      hS mV hi hdhalf (by norm_num)
    convert h using 1 <;> ring
  -- Invert the independent Gaussian sum/difference transform.
  have hrec := brownian_half_sub_half_add_independent_provider P S V 2 (a + b) (b - a)
    hS hv hi
  have hRa : is_two_sided_brownian_with_drift
      (fun ω => (1 / 2 : ℝ) • (S ω - V ω)) P 1 a := by
    convert hrec.1 using 1 <;> ring
  have hDb : is_two_sided_brownian_with_drift
      (fun ω => (1 / 2 : ℝ) • (S ω + V ω)) P 1 b := by
    convert hrec.2.1 using 1 <;> ring
  have hpair := (identDistrib_two_sided_brownian_with_drift_provider P P _ _ 1 a hRa hB).prodMk
    (identDistrib_two_sided_brownian_with_drift_provider P P _ _ 1 b hDb hY)
    hrec.2.2 (hInd.comp measurable_subtype_coe measurable_subtype_coe)
  have heq : (fun ω => ((1 / 2 : ℝ) • (S ω - V ω),
      (1 / 2 : ℝ) • (S ω + V ω))) =ᵐ[P]
      (fun ω => ((R ω).val, (D ω).val)) := by
    filter_upwards [hgraph, hhalf] with ω hg hh
    apply Prod.ext
    · ext t
      have hs := queue_output_sum β (B ω) (Y ω) (R ω) (D ω) hg.1 hg.2 t
      change (1 / 2 : ℝ) * (B ω t + Y ω t - (D ω t - R ω t)) = R ω t
      linarith only [hs]
    · exact hh.symm
  have hjoint := (IdentDistrib.of_ae_eq hpair.aemeasurable_fst heq).symm.trans hpair
  -- The pinned-path subtype carries exactly the induced measurable structure.
  let e : (PinnedPath × PinnedPath) → C(ℝ, ℝ) × C(ℝ, ℝ) := fun p => (p.1.val, p.2.val)
  have me : Measurable e := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have hcoe : MeasurableEmbedding (Subtype.val : PinnedPath → C(ℝ, ℝ)) :=
    MeasurableEmbedding.subtype_coe
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  have he : MeasurableEmbedding e := hcoe.prodMap hcoe
  refine ⟨mR.prodMk mD, mB.prodMk mY, he.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable me.aemeasurable (mR.prodMk mD),
    AEMeasurable.map_map_of_aemeasurable me.aemeasurable (mB.prodMk mY)]
  exact hjoint.map_eq


end PathLaws.StationaryOCY.TwoOutput
