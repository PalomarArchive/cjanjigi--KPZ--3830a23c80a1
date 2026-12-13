module

public import PathLaws.Provider.KM.OCYGibbs.ExistsUniqueTopBridgeTilt
public import PathLaws.Brownian.BridgeDisintegrationAux
public import PathLaws.Polymer.OCY.TodaTopBridge

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace PathLaws.Polymer.OCY

/-- The compact first-bond potential in CH `RNFKeqn` and `RNFKeqnSpec`,
with the corrected interval. The sum is empty when `N = 0`. -/
noncomputable def compactTopBondPotential (N : ℕ) (a b : ℝ)
    (L : Fin N → SegmentPaths a b) (p : SegmentPaths a b) (s : Icc a b) : ℝ :=
  ∑ i : Fin N, if i.1 = 0 then Real.exp (L i s - p s) else 0

/-- The compact potential is jointly continuous in its profiles, path and time,
as in CH `RNFKeqn` and `RNFKeqnSpec`. -/
theorem continuous_compactTopBondPotential (N : ℕ) (a b : ℝ) :
    Continuous (fun q : ((Fin N → SegmentPaths a b) × SegmentPaths a b) × Icc a b =>
      compactTopBondPotential N a b q.1.1 q.1.2 q.2) := by
  classical
  -- Evaluation is continuous on the compact time interval, and the sum is finite.
  unfold compactTopBondPotential
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true]
    fun_prop
  · simp only [hi, ite_false]
    exact continuous_const

/-- Restricting the lower curves gives the literal top potential of CH
`RNFKeqnSpec`, with the corrected interval. -/
theorem compactTopBondPotential_eq_topBondPotential (N : ℕ) (a b : ℝ)
    (ha : 0 < a) (η : EnsemblePaths N) (p : SegmentPaths a b) (s : Icc a b) :
    compactTopBondPotential N a b
      (fun i => ⟨fun t => η i.succ ⟨t.1, ha.trans_le t.2.1⟩, by fun_prop⟩) p s =
      topBondPotential N a b ha η p s := by
  -- Both sums have the same terms after restriction to the interval.
  rfl

/-- The compact potential is time-integrable on the corrected interval in CH
`RNFKeqn`. -/
theorem integrable_compactTopBondPotential (N : ℕ) (a b : ℝ)
    (L : Fin N → SegmentPaths a b) (p : SegmentPaths a b) :
    Integrable (compactTopBondPotential N a b L p)
      (volume.comap (Subtype.val : Icc a b → ℝ)) := by
  -- A continuous function on the compact time interval is integrable.
  let : IsFiniteMeasure (volume.comap (Subtype.val : Icc a b → ℝ)) := by
    constructor
    rw [comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ]
    exact measure_Icc_lt_top
  have hc : Continuous (compactTopBondPotential N a b L p) :=
    (continuous_compactTopBondPotential N a b).comp
      ((continuous_const : Continuous (fun _ : Icc a b => (L, p))).prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The weight in CH `NeilGibbsprop` and `RNFKeqn` on the corrected interval. -/
noncomputable def compactTopBondWeight (N : ℕ) (a b : ℝ)
    (L : Fin N → SegmentPaths a b) (p : SegmentPaths a b) : ℝ :=
  Real.exp (-(∫ s, compactTopBondPotential N a b L p s
    ∂volume.comap (Subtype.val : Icc a b → ℝ)))

/-- The CH `RNFKeqn` compact weight is positive and at most one. -/
theorem compactTopBondWeight_pos_le_one (N : ℕ) (a b : ℝ)
    (L : Fin N → SegmentPaths a b) (p : SegmentPaths a b) :
    0 < compactTopBondWeight N a b L p ∧ compactTopBondWeight N a b L p ≤ 1 := by
  -- The exponential is positive, and the nonnegative potential gives a nonpositive exponent.
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    apply integral_nonneg
    intro s
    unfold compactTopBondPotential
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl

/-- The CH `RNFKeqn` weight is jointly continuous in the lower profiles and
the top segment, on the corrected interval. -/
theorem continuous_compactTopBondWeight (N : ℕ) (a b : ℝ) :
    Continuous (fun q : (Fin N → SegmentPaths a b) × SegmentPaths a b =>
      compactTopBondWeight N a b q.1 q.2) := by
  by_cases hab : a ≤ b
  · -- Project real times continuously into the compact interval for a joint extension.
    let P := (Fin N → SegmentPaths a b) × SegmentPaths a b
    let F : P → ℝ → ℝ := fun z t =>
      compactTopBondPotential N a b z.1 z.2 (Set.projIcc a b hab t)
    have hproj : Continuous (fun z : ((Fin N → SegmentPaths a b) × SegmentPaths a b) × ℝ =>
        Set.projIcc a b hab z.2) := (continuous_projIcc (h := hab)).comp continuous_snd
    have hF : Continuous (Function.uncurry F) := by
      change Continuous (fun z : P × ℝ => compactTopBondPotential N a b z.1.1 z.1.2
        (Set.projIcc a b hab z.2))
      exact (continuous_compactTopBondPotential N a b).comp (continuous_fst.prodMk hproj)
    -- Integrate the extension over the oriented interval, then identify it with Icc.
    have hI : Continuous (fun z : (Fin N → SegmentPaths a b) × SegmentPaths a b =>
        ∫ t in a..b, F z t) := by
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hF a b
    have hsub : (fun z => ∫ s, compactTopBondPotential N a b z.1 z.2 s
        ∂volume.comap (Subtype.val : Icc a b → ℝ)) =
        fun z => ∫ t in a..b, F z t := by
      funext z
      have hext : (fun s : Icc a b => F z s) = compactTopBondPotential N a b z.1 z.2 := by
        funext s
        simp only [F, Set.projIcc_of_mem hab s.2]
      calc
        _ = ∫ s : Icc a b, F z s ∂volume.comap Subtype.val := by rw [hext]
        _ = ∫ t in Icc a b, F z t := integral_subtype_comap measurableSet_Icc (F z)
        _ = ∫ t in Ioc a b, F z t := integral_Icc_eq_integral_Ioc
        _ = ∫ t in a..b, F z t := (intervalIntegral.integral_of_le hab).symm
    rw [← hsub] at hI
    exact hI.neg.rexp
  · have hba : b < a := lt_of_not_ge hab
    -- The reversed interval has no points, so the compact integral is zero.
    let : IsEmpty (Icc a b) := ⟨fun s => (not_le_of_gt hba) (s.2.1.trans s.2.2)⟩
    have hzero : ∀ z : (Fin N → SegmentPaths a b) × SegmentPaths a b,
        compactTopBondWeight N a b z.1 z.2 = 1 := by
      intro z
      simp only [compactTopBondWeight, MeasureTheory.integral_of_isEmpty, neg_zero, Real.exp_zero]
    simpa only [hzero] using continuous_const

/-- The CH `NeilGibbsprop` compact weight and its product with a bounded
continuous test are integrable under the actual bridge; the normalizer is positive. -/
theorem compactTopBondWeight_bridge_integrable (N : ℕ) (a b : ℝ) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x y : ℝ)
    (L : Fin N → SegmentPaths a b) (f : SegmentPaths a b →ᵇ ℝ) :
    Integrable (compactTopBondWeight N a b L)
        (brownianBridgeLaw hab x y W : Measure (SegmentPaths a b)) ∧
    Integrable (fun p => compactTopBondWeight N a b L p * f p)
        (brownianBridgeLaw hab x y W : Measure (SegmentPaths a b)) ∧
    0 < ∫ p, compactTopBondWeight N a b L p
      ∂(brownianBridgeLaw hab x y W : Measure (SegmentPaths a b)) := by
  let μ : Measure (SegmentPaths a b) := brownianBridgeLaw hab x y W
  let x' : Fin (N + 1) → ℝ := fun _ => x
  let y' : Fin (N + 1) → ℝ := fun _ => y
  -- The accepted disintegration theorem supplies the one path weight and its positive normalizer.
  have hdis := exists_top_bridge_disintegration N hab x' y' W
  dsimp only at hdis
  have hweight (l : Fin N → SegmentPaths a b) :
      Integrable (compactTopBondWeight N a b l) μ ∧
        0 < ∫ p, compactTopBondWeight N a b l p ∂μ := by
    -- Unfold the disintegration's ninth conjunct and identify its masked lower path.
    have hh := hdis.2.2.2.2.2.2.2.2.1 l
    change Integrable (fun p => Real.exp (-(∫ s, compactTopBondPotential N a b l p s
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))) μ ∧ _
    simpa only [x', y', μ, compactTopBondWeight, compactTopBondPotential,
      Fin.cons_succ] using hh
  have hi := (hweight L).1
  refine ⟨hi, ?_, (hweight L).2⟩
  -- The same bound dominates the product by the norm of the test.
  have hc : Continuous (compactTopBondWeight N a b L) :=
    (continuous_compactTopBondWeight N a b).comp
      ((continuous_const : Continuous (fun _ : SegmentPaths a b => L)).prodMk continuous_id)
  apply Integrable.mono' (integrable_const ‖f‖) (hc.mul f.continuous).aestronglyMeasurable
  exact ae_of_all _ fun p => by
    change ‖compactTopBondWeight N a b L p * f p‖ ≤ ‖f‖
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_pos (compactTopBondWeight_pos_le_one N a b L p).1]
    calc
      compactTopBondWeight N a b L p * ‖f p‖ ≤ 1 * ‖f p‖ :=
        mul_le_mul_of_nonneg_right (compactTopBondWeight_pos_le_one N a b L p).2 (norm_nonneg _)
      _ ≤ ‖f‖ := by simpa only [one_mul] using f.norm_coe_le_norm p

private theorem continuous_bridge_integral {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (a b : ℝ) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (e : X → ℝ × ℝ) (he : Continuous e)
    (g : X × SegmentPaths a b → ℝ) (hg : Continuous g) (C : ℝ)
    (hC : ∀ q p, ‖g (q, p)‖ ≤ C) :
    Continuous (fun q => ∫ p, g (q, p)
      ∂(brownianBridgeLaw hab (e q).1 (e q).2 W : Measure (SegmentPaths a b))) := by
  let B := fun z : X × C(ℝ≥0, ℝ) => brownianBridgePath hab (e z.1).1 (e z.1).2 z.2
  have hB : Continuous B := (continuous_brownianBridgePath_joint_provider hab).comp
    ((he.comp continuous_fst).prodMk continuous_snd)
  let F := fun z : X × C(ℝ≥0, ℝ) => g (z.1, B z)
  have hF : Continuous F := hg.comp (continuous_fst.prodMk hB)
  -- The fixed input law permits global dominated continuity with constant bound C.
  have hcont : Continuous (fun q => ∫ w, F (q, w) ∂(W : Measure C(ℝ≥0, ℝ))) :=
    MeasureTheory.continuous_of_dominated (bound := fun _ => C)
      (fun q => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun q => ae_of_all _ fun w => hC q (B (q, w)))
      (integrable_const C)
      (ae_of_all _ fun w => hF.comp (continuous_id.prodMk continuous_const))
  -- The bridge law is the pushforward of the fixed input law.
  convert hcont using 1
  funext q
  exact integral_map (measurable_brownianBridgePath hab (e q).1 (e q).2).aemeasurable
    (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

/-- CH `NeilGibbsprop`: the normalized top-bond test expectation varies
continuously with both endpoints and the lower profiles. -/
theorem continuous_compactTopBondWeight_bridge_expectation (N : ℕ) (a b : ℝ)
    (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : SegmentPaths a b →ᵇ ℝ) :
    Continuous (fun q : (ℝ × ℝ) × (Fin N → SegmentPaths a b) =>
      (∫ p, compactTopBondWeight N a b q.2 p * f p
        ∂(brownianBridgeLaw hab q.1.1 q.1.2 W : Measure (SegmentPaths a b))) /
      (∫ p, compactTopBondWeight N a b q.2 p
        ∂(brownianBridgeLaw hab q.1.1 q.1.2 W : Measure (SegmentPaths a b)))) := by
  let r := fun z : ((ℝ × ℝ) × (Fin N → SegmentPaths a b)) × SegmentPaths a b =>
    compactTopBondWeight N a b z.1.2 z.2
  have hr : Continuous r := (continuous_compactTopBondWeight N a b).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  -- The bridge normalizer is continuous because the weight is bounded by one.
  have hden := continuous_bridge_integral a b hab W Prod.fst continuous_fst r hr 1
    (fun q p => by
      rw [Real.norm_eq_abs, abs_of_pos (compactTopBondWeight_pos_le_one N a b q.2 p).1]
      exact (compactTopBondWeight_pos_le_one N a b q.2 p).2)
  -- The weighted test is bounded by the test norm, so its bridge integral is continuous.
  have hnum := continuous_bridge_integral a b hab W Prod.fst continuous_fst
    (fun z => r z * f z.2) (hr.mul (f.continuous.comp continuous_snd)) ‖f‖
    (fun q p => by
      rw [norm_mul, Real.norm_eq_abs,
        abs_of_pos (compactTopBondWeight_pos_le_one N a b q.2 p).1]
      calc
        _ ≤ 1 * ‖f p‖ := mul_le_mul_of_nonneg_right
          (compactTopBondWeight_pos_le_one N a b q.2 p).2 (norm_nonneg _)
        _ ≤ ‖f‖ := by simpa only [one_mul] using f.norm_coe_le_norm p)
  -- The positive normalizer makes division continuous.
  exact hnum.div hden (fun q => ne_of_gt
    (compactTopBondWeight_bridge_integrable N a b hab W q.1.1 q.1.2 q.2 f).2.2)

/-- The CH `RNFKeqnSpec` weight is the literal top-bond weight after compact
restriction of the lower curves, on the corrected interval. -/
theorem compactTopBondWeight_eq_topBondPotential (N : ℕ) (a b : ℝ)
    (ha : 0 < a) (η : EnsemblePaths N) (p : SegmentPaths a b) :
    compactTopBondWeight N a b
      (fun i => ⟨fun t => η i.succ ⟨t.1, ha.trans_le t.2.1⟩, by fun_prop⟩) p =
    Real.exp (-(∫ s, topBondPotential N a b ha η p s
      ∂volume.comap (Subtype.val : Icc a b → ℝ))) := by
  -- The restriction identity holds pointwise inside the same integral.
  rfl

/-- The CH `NeilGibbsprop` normalized test expectation is bounded by the
uniform norm of the test. -/
theorem norm_compactTopBondWeight_bridge_expectation_le (N : ℕ) (a b : ℝ)
    (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x y : ℝ)
    (L : Fin N → SegmentPaths a b) (f : SegmentPaths a b →ᵇ ℝ) :
    ‖(∫ p, compactTopBondWeight N a b L p * f p
        ∂(brownianBridgeLaw hab x y W : Measure (SegmentPaths a b))) /
      (∫ p, compactTopBondWeight N a b L p
        ∂(brownianBridgeLaw hab x y W : Measure (SegmentPaths a b)))‖ ≤ ‖f‖ := by
  let μ : Measure (SegmentPaths a b) := brownianBridgeLaw hab x y W
  let r := compactTopBondWeight N a b L
  have h := compactTopBondWeight_bridge_integrable N a b hab W x y L f
  have hz : 0 < ∫ p, r p ∂μ := h.2.2
  -- Nonnegativity transfers the uniform test bound through the integral.
  have hb : ‖∫ p, r p * f p ∂μ‖ ≤ (∫ p, r p ∂μ) * ‖f‖ := by
    calc
      _ ≤ ∫ p, ‖r p * f p‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, r p * ‖f‖ ∂μ := by
        apply integral_mono h.2.1.norm (h.1.mul_const ‖f‖)
        intro p
        change ‖compactTopBondWeight N a b L p * f p‖ ≤
          compactTopBondWeight N a b L p * ‖f‖
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (compactTopBondWeight_pos_le_one N a b L p).1]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm p)
          (compactTopBondWeight_pos_le_one N a b L p).1.le
      _ = _ := integral_mul_const _ _
  change ‖(∫ p, r p * f p ∂μ) / (∫ p, r p ∂μ)‖ ≤ ‖f‖
  rw [norm_div, Real.norm_eq_abs (∫ p, r p ∂μ), abs_of_pos hz]
  exact (div_le_iff₀ hz).2 (by simpa only [mul_comm] using hb)

end PathLaws.Polymer.OCY
