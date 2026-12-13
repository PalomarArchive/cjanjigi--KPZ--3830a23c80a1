module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.KM.OCYGibbs.IsTopBridgeTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- CH `NeilGibbsprop`, `RNFKeqn` and `RNFKeqnSpec`, with the corrected interval:
the literal top-bond weight on `[a,b]` has a positive finite bridge integral,
and its normalization determines a unique probability measure. -/
theorem existsUnique_top_bridge_tilt_provider (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (η : EnsemblePaths N) :
    ∃! ν : ProbabilityMeasure (SegmentPaths a b),
      is_top_bridge_tilt N a b ha hab W η (ν : Measure (SegmentPaths a b)) := by
  classical
  -- The time measure is finite on exactly the compact resampling interval.
  let : IsFiniteMeasure (volume.comap (Subtype.val : Icc a b → ℝ)) := by
    constructor
    rw [comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ]
    exact measure_Icc_lt_top
  -- The exterior and segment are continuous; the finite sum also covers N = 0.
  have hc : Continuous (fun q : SegmentPaths a b × Icc a b =>
      topBondPotential N a b ha η q.1 q.2) := by
    unfold topBondPotential
    apply continuous_finsetSum
    intro i _
    by_cases hi : i.1 = 0
    · simp only [hi, ite_true]
      have he : Continuous (fun q : SegmentPaths a b × Icc a b =>
          η i.succ ⟨q.2.1, ha.trans_le q.2.2.1⟩) := by
        fun_prop
      exact (he.sub continuous_eval).rexp
    · simp only [hi, ite_false]
      exact continuous_const
  have htime (p : SegmentPaths a b) :
      Integrable (topBondPotential N a b ha η p)
        (volume.comap (Subtype.val : Icc a b → ℝ)) :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- The exponential killing weight is measurable and lies in (0,1].
  let ρ := fun p : SegmentPaths a b => Real.exp (-(∫ s : Icc a b,
    topBondPotential N a b ha η p s ∂volume.comap Subtype.val))
  have hweight : is_top_bridge_weight N a b ha η ρ :=
    fun p => ⟨htime p, rfl⟩
  have hm : Measurable ρ :=
    hc.stronglyMeasurable.integral_prod_right'.measurable.neg.exp
  have hp (p : SegmentPaths a b) : 0 < ρ p := Real.exp_pos _
  have hb (p : SegmentPaths a b) : ρ p ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    apply integral_nonneg
    intro s
    unfold topBondPotential
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  -- A positive bounded weight has a positive finite integral under any probability bridge.
  let μ : Measure (SegmentPaths a b) := freeTopBridge N a b ha hab W η
  have hi : Integrable ρ μ := Integrable.mono' (integrable_const (1 : ℝ))
    hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (hp p)]
      exact hb p)
  have hz : 0 < ∫ p, ρ p ∂μ := integral_exp_pos hi
  have hmass : μ.withDensity (fun p => ENNReal.ofReal (ρ p)) univ =
      ENNReal.ofReal (∫ p, ρ p ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => (hp p).le)).symm
  -- Dividing the weighted measure by this mass makes its total mass one.
  let ν : Measure (SegmentPaths a b) :=
    (ENNReal.ofReal (∫ p, ρ p ∂μ))⁻¹ • μ.withDensity (fun p => ENNReal.ofReal (ρ p))
  have hν : IsProbabilityMeasure ν := by
    constructor
    change ((ENNReal.ofReal (∫ p, ρ p ∂μ))⁻¹ •
      μ.withDensity (fun p => ENNReal.ofReal (ρ p))) univ = 1
    rw [Measure.smul_apply, hmass, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hz)) ENNReal.ofReal_ne_top
  refine ⟨⟨ν, hν⟩, ⟨ρ, hweight, hm, hi, hz, rfl⟩, ?_⟩
  -- The characterization fixes the weight pointwise and hence fixes the normalized measure.
  intro ν' hν'
  obtain ⟨ρ', hw', _, _, _, heq⟩ := hν'
  have hρ : ρ' = ρ := funext fun p => (hw' p).2
  subst ρ'
  exact Subtype.ext heq

end PathLaws.Polymer.OCY

end
