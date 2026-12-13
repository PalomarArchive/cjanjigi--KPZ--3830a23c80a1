module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Strong continuity of spatial translations; [BI-6.1]. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Pointwise

namespace GaussianAnalysis

private theorem integral_sq_eq_norm_sq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (g : Lp ℝ 2 ν) : (∫ x, g x ^ 2 ∂ν) = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext x
  simp only [RCLike.inner_apply, conj_trivial, pow_two]

/-- Spatial translation is strongly continuous on L², by approximation with
continuous compactly supported functions; [BI-6.1]. -/
theorem continuous_l2_translation {G : Type*} [NormedAddCommGroup G]
    [ProperSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (ν : Measure G) [ν.Regular] [ν.IsAddRightInvariant]
    (f : Lp ℝ 2 ν) : Continuous (fun v : G =>
      Lp.compMeasurePreserving (fun x : G => x - v)
        (measurePreserving_sub_right ν v) f) := by
  let T (v : G) : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ
    (fun x : G => x - v) (measurePreserving_sub_right ν v) (p := 2)
  -- Compactly supported continuous tests have continuous translated square norms.
  have hcompact (g : G → ℝ) (hg : HasCompactSupport g) (hc : Continuous g)
      (hm : MemLp g 2 ν) : Continuous (fun v => T v (hm.toLp g)) := by
    apply continuous_iff_continuousAt.mpr
    intro v₀
    let K := Metric.closedBall v₀ 1 + tsupport g
    have hK : IsCompact K := (isCompact_closedBall v₀ 1).add hg
    have hsupport (v x : G) (hv : v ∈ Metric.closedBall v₀ 1) (hx : x ∉ K) :
        (g (x - v) - g (x - v₀)) ^ 2 = 0 := by
      have hz (w : G) (hw : w ∈ Metric.closedBall v₀ 1) : g (x - w) = 0 := by
        by_contra hn
        apply hx
        exact Set.mem_add.mpr ⟨w, hw, x - w, subset_tsupport g hn, by abel⟩
      rw [hz v hv, hz v₀ (by simp), sub_self, zero_pow (by decide : 2 ≠ 0)]
    have hi : ContinuousOn (fun v => ∫ x, (g (x - v) - g (x - v₀)) ^ 2 ∂ν)
        (Metric.closedBall v₀ 1) :=
      continuousOn_integral_of_compact_support hK
        (by fun_prop) hsupport
    have heq (v : G) : (∫ x, (g (x - v) - g (x - v₀)) ^ 2 ∂ν) =
        ‖T v (hm.toLp g) - T v₀ (hm.toLp g)‖ ^ 2 := by
      have hr (w : G) : (T w (hm.toLp g) : G → ℝ) =ᵐ[ν] fun x => g (x - w) :=
        (Lp.coeFn_compMeasurePreserving (hm.toLp g) _).trans
          ((measurePreserving_sub_right ν w).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp)
      rw [← integral_sq_eq_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (T v (hm.toLp g)) (T v₀ (hm.toLp g)), hr v, hr v₀]
        with x hx hv hv₀
      simp only [hx, Pi.sub_apply, hv, hv₀]
    have ht : Tendsto (fun v => ∫ x, (g (x - v) - g (x - v₀)) ^ 2 ∂ν) (𝓝 v₀)
        (𝓝 (∫ x, (g (x - v₀) - g (x - v₀)) ^ 2 ∂ν)) :=
      hi.continuousAt (Metric.closedBall_mem_nhds v₀ zero_lt_one)
    simp only [heq, sub_self, zero_pow (by decide : 2 ≠ 0), integral_zero] at ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hs := (Real.continuous_sqrt.tendsto 0).comp ht
    change Tendsto (fun v => Real.sqrt (‖T v (hm.toLp g) - T v₀ (hm.toLp g)‖ ^ 2))
      (𝓝 v₀) (𝓝 (Real.sqrt 0)) at hs
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs
  -- Approximate the original vector and use the same isometry for both errors.
  apply continuous_iff_continuousAt.mpr
  intro v₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨g, hg, hfg, hc, hm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 4)))
  have hdist : dist f (hm.toLp g) ≤ ε / 4 := by
    rw [Lp.dist_def]
    have he : eLpNorm ((f : G → ℝ) - (hm.toLp g : G → ℝ)) 2 ν =
        eLpNorm ((f : G → ℝ) - g) 2 ν :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub hm.coeFn_toLp)
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨δ, hδ, hv⟩ := Metric.continuousAt_iff.mp ((hcompact g hg hc hm).continuousAt)
    (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun v hvδ => ?_⟩
  have hmiddle := hv hvδ
  calc
    dist (T v f) (T v₀ f) ≤ dist (T v f) (T v (hm.toLp g)) +
        dist (T v (hm.toLp g)) (T v₀ (hm.toLp g)) + dist (T v₀ (hm.toLp g)) (T v₀ f) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(T v).isometry.dist_eq, (T v₀).isometry.dist_eq, dist_comm (hm.toLp g) f]
      linarith

/-- Spatial translations are strongly continuous on a parameter-product L² space.
The parameter needs only a measurable structure; [BI-6.1]. -/
theorem continuous_prod_spatial_translation {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] (n : ℕ)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Continuous (fun v : Fin n → ℝ =>
      Lp.compMeasurePreserving
        (Prod.map id (fun z : Fin n → ℝ => z - v))
        ((MeasurePreserving.id μ).prod (measurePreserving_sub_right volume v)) f) := by
  let T : (Fin n → ℝ) → Lp ℝ 2 (volume : Measure (Fin n → ℝ)) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin n → ℝ)) := fun v => Lp.compMeasurePreservingₗᵢ ℝ
    (fun z : Fin n → ℝ => z - v) (measurePreserving_sub_right volume v)
  let P : (Fin n → ℝ) → Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) →ₗᵢ[ℝ]
      Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) := fun v => Lp.compMeasurePreservingₗᵢ ℝ
    (Prod.map id (fun z : Fin n → ℝ => z - v))
    ((MeasurePreserving.id μ).prod (measurePreserving_sub_right volume v))
  -- Apply ordinary spatial translation continuity separately on each section.
  have hT (g : Lp ℝ 2 (volume : Measure (Fin n → ℝ))) :
      Continuous (fun v => T v g) := by
    exact continuous_l2_translation volume g
  have hsections : ∀ᵐ s ∂μ, MemLp (fun z => f (s, z)) 2 volume := by
    filter_upwards [(Lp.memLp f).integrable_sq.prod_right_ae] with s hs
    exact (memLp_two_iff_integrable_sq
      ((Lp.stronglyMeasurable f).comp_measurable measurable_prodMk_left).aestronglyMeasurable).2 hs
  have hrep (v : Fin n → ℝ) : (P v f : S × (Fin n → ℝ) → ℝ) =ᵐ[μ.prod volume]
      fun q => f (q.1, q.2 - v) :=
    Lp.coeFn_compMeasurePreserving f _
  apply continuous_iff_continuousAt.mpr
  intro v₀
  let H := fun (v : Fin n → ℝ) s => ∫ z : Fin n → ℝ,
    (f (s, z - v) - f (s, z - v₀)) ^ 2
  have hsection_eq (s : S) (hs : MemLp (fun z => f (s, z)) 2 volume) (v : Fin n → ℝ) :
      H v s = ‖T v (hs.toLp _) - T v₀ (hs.toLp _)‖ ^ 2 := by
    have hr (w : Fin n → ℝ) : (T w (hs.toLp _) : (Fin n → ℝ) → ℝ) =ᵐ[volume]
        fun z => f (s, z - w) :=
      (Lp.coeFn_compMeasurePreserving (hs.toLp _) _).trans
        ((measurePreserving_sub_right volume w).quasiMeasurePreserving.ae_eq_comp hs.coeFn_toLp)
    rw [← integral_sq_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T v (hs.toLp _)) (T v₀ (hs.toLp _)), hr v, hr v₀] with z hz hv hv₀
    simp only [hz, Pi.sub_apply, hv, hv₀]
  have hmeas (v : Fin n → ℝ) : AEStronglyMeasurable (H v) μ := by
    have hm (w : Fin n → ℝ) : StronglyMeasurable
        (fun q : S × (Fin n → ℝ) => f (q.1, q.2 - w)) :=
      (Lp.stronglyMeasurable f).comp_measurable
        (measurable_fst.prodMk (measurable_snd.sub measurable_const))
    exact ((hm v).sub (hm v₀)).pow 2 |>.integral_prod_right' |>.aestronglyMeasurable
  -- The square section norms are dominated by four times the initial section norm.
  have hbound (v : Fin n → ℝ) : ∀ᵐ s ∂μ,
      ‖H v s‖ ≤ 4 * ∫ z : Fin n → ℝ, f (s, z) ^ 2 := by
    filter_upwards [hsections] with s hs
    have hnorm : ‖T v (hs.toLp _) - T v₀ (hs.toLp _)‖ ≤ 2 * ‖hs.toLp _‖ := by
      calc
        _ ≤ ‖T v (hs.toLp _)‖ + ‖T v₀ (hs.toLp _)‖ := norm_sub_le _ _
        _ = 2 * ‖hs.toLp _‖ := by rw [(T v).norm_map, (T v₀).norm_map, two_mul]
    have hid : (∫ z : Fin n → ℝ, f (s, z) ^ 2) = ‖hs.toLp _‖ ^ 2 := by
      rw [← integral_sq_eq_norm_sq]
      exact integral_congr_ae (hs.coeFn_toLp.symm.fun_comp (fun x : ℝ => x ^ 2))
    rw [hsection_eq s hs v, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hid]
    nlinarith only [hnorm, norm_nonneg (T v (hs.toLp _) - T v₀ (hs.toLp _)),
      norm_nonneg (hs.toLp _), sq_nonneg (2 * ‖hs.toLp _‖ -
        ‖T v (hs.toLp _) - T v₀ (hs.toLp _)‖)]
  have hbound_int : Integrable (fun s => 4 * ∫ z : Fin n → ℝ, f (s, z) ^ 2) μ :=
    (Lp.memLp f).integrable_sq.integral_prod_left.const_mul 4
  have hlimit : ∀ᵐ s ∂μ, Tendsto (fun v => H v s) (𝓝 v₀) (𝓝 0) := by
    filter_upwards [hsections] with s hs
    have ht := (((hT (hs.toLp _)).sub (continuous_const (y := T v₀ (hs.toLp _)))).norm.pow 2).tendsto v₀
    change Tendsto (fun v => ‖T v (hs.toLp _) - T v₀ (hs.toLp _)‖ ^ 2) (𝓝 v₀)
      (𝓝 (‖T v₀ (hs.toLp _) - T v₀ (hs.toLp _)‖ ^ 2)) at ht
    simpa only [hsection_eq s hs, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using ht
  have hlim := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hbound_int hlimit
  -- Fubini identifies the integral of section norms with the full L² norm.
  have hid (v : Fin n → ℝ) : (∫ s, H v s ∂μ) = ‖P v f - P v₀ f‖ ^ 2 := by
    have hae : (fun q : S × (Fin n → ℝ) => (f (q.1, q.2 - v) - f (q.1, q.2 - v₀)) ^ 2)
        =ᵐ[μ.prod volume] fun q => (P v f - P v₀ f) q ^ 2 := by
      filter_upwards [hrep v, hrep v₀, Lp.coeFn_sub (P v f) (P v₀ f)] with q hv hv₀ hq
      simp only [hq, Pi.sub_apply, hv, hv₀]
    have hint := (Lp.memLp (P v f - P v₀ f)).integrable_sq.congr hae.symm
    rw [← integral_prod _ hint, integral_congr_ae hae, integral_sq_eq_norm_sq]
  have hsquare : Tendsto (fun v => ‖P v f - P v₀ f‖ ^ 2) (𝓝 v₀) (𝓝 0) := by
    simpa only [hid, integral_zero] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (Real.continuous_sqrt.tendsto 0).comp hsquare
  change Tendsto (fun v => Real.sqrt (‖P v f - P v₀ f‖ ^ 2)) (𝓝 v₀) (𝓝 (Real.sqrt 0)) at ht
  change Tendsto (fun v => ‖P v f - P v₀ f‖) (𝓝 v₀) (𝓝 0)
  simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using ht


end GaussianAnalysis

end
