module

public import PathLaws.Polymer.OCY.OcyTopBridgeTiltLimit

/-! Exterior data for the top-curve Gibbs law on the corrected interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PathLaws.Polymer.OCY

-- Retain the two top endpoints and precisely the first lower bond.
private def minimalExterior (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (o : ExteriorPaths N a b) :
    (ℝ × ℝ) × ({i : Fin N // i.1 = 0} → SegmentPaths a b) :=
  ((o.2.1 ⟨⟨a, ha⟩, le_rfl⟩, o.2.2 ⟨⟨b, ha.trans hab⟩, le_rfl⟩),
    fun i => ⟨fun s => o.1 i.1 ⟨s.1, ha.trans_le s.2.1⟩, by fun_prop⟩)

-- Endpoint evaluation and restriction to the compact interval are continuous.
private theorem continuous_minimalExterior (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) : Continuous (minimalExterior N a b ha hab) := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  apply Continuous.prodMk
  · change Continuous (fun o : ExteriorPaths N a b =>
      (o.2.1 ⟨⟨a, ha⟩, le_rfl⟩, o.2.2 ⟨⟨b, ha.trans hab⟩, le_rfl⟩))
    fun_prop
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ExteriorPaths N a b × Icc a b =>
      q.1.1 i.1 ⟨q.2.1, ha.trans_le q.2.2.1⟩)
    exact continuous_eval.comp (((continuous_apply i.1).comp
      (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

-- The subtype sum is the literal bond potential, including when N is zero.
private theorem minimalExterior_potential (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (η : EnsemblePaths N) (z : SegmentPaths a b) (s : Icc a b) :
    topBondPotential N a b ha η z s =
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s) := by
  -- Replace the indicator sum by the corresponding subtype sum.
  exact top_bond_indicator_sum (fun i => ⟨fun s => η i.succ
    ⟨s.1, ha.trans_le s.2.1⟩, by fun_prop⟩) z s

-- Extract the all-parameter bridge kernel once, using zero start and horizon b+1.
private theorem exists_minimal_kernel (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ))) :
    let H := (ℝ × ℝ) × ({i : Fin N // i.1 = 0} → SegmentPaths a b)
    let ρ := fun (d : H) (z : SegmentPaths a b) => Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.1 = 0}, Real.exp (d.2 i s - z s)
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))
    let F := fun d : H => (brownianBridgeLaw hab d.1.1 d.1.2 W : Measure (SegmentPaths a b))
    (∀ (d : H) (z : SegmentPaths a b), Integrable (fun s : Icc a b =>
      ∑ i : {i : Fin N // i.1 = 0}, Real.exp (d.2 i s - z s))
      (volume.comap (Subtype.val : Icc a b → ℝ))) ∧
    Measurable (Function.uncurry ρ) ∧ (∀ d z, 0 < ρ d z) ∧
      ∃ B : Kernel H (SegmentPaths a b), IsMarkovKernel B ∧
        ∀ d, Integrable (ρ d) (F d) ∧ 0 < ∫ z, ρ d z ∂F d ∧
          B d = (ENNReal.ofReal (∫ z, ρ d z ∂F d))⁻¹ •
            (F d).withDensity (fun z => ENNReal.ofReal (ρ d z)) := by
  let A : ℝ≥0 := ⟨a, ha.le⟩
  let D : ℝ≥0 := ⟨b, (ha.trans hab).le⟩
  -- Specialize the accepted finite-horizon construction at zero start.
  obtain ⟨_, _, _, h⟩ := exists_smooth_whittaker_doob_interior_top_bridge N
  obtain ⟨_, _, _, _, hbridge⟩ := h W hW
  have hAD : A < D := hab
  have hDH : D ≤ D + 1 := le_self_add
  obtain ⟨hV₀, hm, hp, _, B, hB, hformula, _⟩ := hbridge 0 (D + 1) A D hAD hDH
  exact ⟨hV₀, hm, fun d z => (hp d z).1, B, hB, hformula⟩

-- Read the normalized minimal kernel as the literal bridge tilt at an ensemble.
private theorem minimal_kernel_certificate (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (η : EnsemblePaths N)
    (ν : Measure (SegmentPaths a b))
    (hV₀ : ∀ z : SegmentPaths a b, Integrable (fun s : Icc a b =>
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s))
      (volume.comap (Subtype.val : Icc a b → ℝ)))
    (hρm : Measurable (fun z : SegmentPaths a b => Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))))
    (hi : Integrable (fun z => Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
      ∂volume.comap (Subtype.val : Icc a b → ℝ))))
      (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b)))
    (hpos : 0 < ∫ z, Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))
      ∂(freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b)))
    (hν : ν = (ENNReal.ofReal (∫ z, Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))
      ∂(freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b))))⁻¹ •
      (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-(∫ s : Icc a b,
          ∑ i : {i : Fin N // i.1 = 0},
            Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
          ∂volume.comap (Subtype.val : Icc a b → ℝ)))))) :
    is_top_bridge_tilt N a b ha hab W η ν := by
  let ρ := fun z => Real.exp (-(∫ s, topBondPotential N a b ha η z s
    ∂volume.comap (Subtype.val : Icc a b → ℝ)))
  -- Transfer the time-integrability certificate to the literal bond potential.
  have hV (z : SegmentPaths a b) : Integrable (topBondPotential N a b ha η z)
      (volume.comap (Subtype.val : Icc a b → ℝ)) := by
    convert hV₀ z using 1
    funext s
    exact minimalExterior_potential N a b ha hab η z s
  have hwpoint (z : SegmentPaths a b) :
      Real.exp (-(∫ s : Icc a b, ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
        ∂volume.comap (Subtype.val : Icc a b → ℝ))) = ρ z := by
    apply congrArg Real.exp
    apply congrArg Neg.neg
    apply integral_congr_ae
    exact ae_of_all _ fun s => (minimalExterior_potential N a b ha hab η z s).symm
  have hw : (fun z : SegmentPaths a b => Real.exp (-(∫ s : Icc a b,
      ∑ i : {i : Fin N // i.1 = 0},
        Real.exp ((minimalExterior N a b ha hab (exteriorRestriction N a b η)).2 i s - z s)
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))) = ρ :=
    funext hwpoint
  -- The pointwise weight identity transfers the bridge normalizer and density.
  rw [hw] at hρm hi hpos hν
  simp only [hwpoint] at hν
  refine ⟨ρ, ?_, hρm, hi, hpos, hν⟩
  intro z
  exact ⟨hV z, rfl⟩

-- Comap the minimal kernel along the actual exterior observation.
private theorem exists_exterior_kernel (N : ℕ) (a b : ℝ) (ha : 0 < a)
    (hab : a < b) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ))) :
    ∃ C : Kernel (ExteriorPaths N a b) (SegmentPaths a b), IsMarkovKernel C ∧
      ∀ η : EnsemblePaths N, is_top_bridge_tilt N a b ha hab W η
        (C (exteriorRestriction N a b η)) := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  obtain ⟨hV₀, hm, _, B, hB, hf⟩ := exists_minimal_kernel N a b ha hab W hW
  let : IsMarkovKernel B := hB
  let M := minimalExterior N a b ha hab
  let hM : Measurable M := (continuous_minimalExterior N a b ha hab).measurable
  let C := B.comap M hM
  refine ⟨C, Kernel.IsMarkovKernel.comap B hM, ?_⟩
  intro η
  let d := M (exteriorRestriction N a b η)
  -- Restrict joint measurability and the normalized formula to the actual data.
  have hm' := hm.comp ((show Measurable (fun _ : SegmentPaths a b => d) from measurable_const).prodMk measurable_id)
  have hf' := hf d
  rw [show C (exteriorRestriction N a b η) = B d from Kernel.comap_apply B hM _]
  apply minimal_kernel_certificate N a b ha hab W η (B d)
  · exact hV₀ d
  · exact hm'
  · exact hf'.1
  · exact hf'.2.1
  · exact hf'.2.2

-- Integrating a bounded test against a certified tilt gives the normalized ratio.
private theorem tilt_test_ratio (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (η : EnsemblePaths N)
    (ν : Measure (SegmentPaths a b)) [IsProbabilityMeasure ν]
    (hν : is_top_bridge_tilt N a b ha hab W η ν) (f : SegmentPaths a b →ᵇ ℝ) :
    let ρ := fun z => Real.exp (-(∫ s, topBondPotential N a b ha η z s
      ∂volume.comap (Subtype.val : Icc a b → ℝ)))
    let F := (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b))
    Integrable (fun z => ρ z * f z) F ∧ Integrable f ν ∧
      (∫ z, f z ∂ν) = (∫ z, ρ z * f z ∂F) / (∫ z, ρ z ∂F) := by
  -- The weight characterization identifies the density and makes it nonnegative.
  obtain ⟨ρ, hw, hm, hi, hp, heq⟩ := hν
  have hw' : ρ = fun z => Real.exp (-(∫ s, topBondPotential N a b ha η z s
      ∂volume.comap (Subtype.val : Icc a b → ℝ))) := funext fun z => (hw z).2
  have hρp : ∀ z, 0 ≤ ρ z := by
    intro z
    rw [hw']
    exact (Real.exp_pos _).le
  have hprod : Integrable (fun z => ρ z * f z)
      (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b)) := by
    have h := hi.bdd_mul (c := ‖f‖) f.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => f.norm_coe_le_norm z)
    simpa only [mul_comm] using h
  -- Integrate the normalized density, using boundedness of the test.
  have hf : Integrable f ((ENNReal.ofReal (∫ z, ρ z ∂(freeTopBridge N a b ha hab W η : Measure _)))⁻¹ •
      (freeTopBridge N a b ha hab W η : Measure _).withDensity (fun z => ENNReal.ofReal (ρ z))) := by
    rw [← heq]
    exact f.integrable _
  have hratio := (normalized_tilt_integral _ ρ f hm hρp hi hprod hp hf).2.2.2
  rw [← heq] at hratio
  exact ⟨by simpa only [hw'] using hprod, f.integrable _, by simpa only [hw'] using hratio⟩

/-- CH `NeilGibbsprop` and `RNFKeqn` on the corrected interval `[a,b]`: the
conditional top curve is the normalized first-bond bridge tilt. -/
theorem ocy_top_curve_gibbs_provider (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᵐ w ∂brownianInputLaw N W,
      is_top_bridge_tilt N a b ha hab W (T.1 w)
        (conditionalTopLaw N a b ha T W w) := by
  classical
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let μ := brownianInputLaw N W
  let O := fun w => exteriorRestriction N a b (T.1 w)
  let V := fun w => topSegment N a b ha (T.1 w)
  have hO : Measurable O := (continuous_exteriorRestriction N a b).measurable.comp
    (measurable_ocy_transform_provider N T)
  have hV : Measurable V := (continuous_topSegment N a b ha).measurable.comp
    (measurable_ocy_transform_provider N T)
  obtain ⟨C, hC, htilt⟩ := exists_exterior_kernel N a b ha hab W hW
  let : IsMarkovKernel C := hC
  -- The weighted test theorem identifies the joint law by product tests.
  have hjoint : μ.map (fun w => (O w, V w)) = (μ.map O) ⊗ₘ C := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro g f
    let G : (ExteriorPaths N a b × SegmentPaths a b) →ᵇ ℝ :=
      g.compContinuous ⟨Prod.fst, continuous_fst⟩
    let F : (ExteriorPaths N a b × SegmentPaths a b) →ᵇ ℝ :=
      f.compContinuous ⟨Prod.snd, continuous_snd⟩
    let J := G * F
    have hi : Integrable (fun p => g p.1 * f p.2) ((μ.map O) ⊗ₘ C) := J.integrable _
    rw [Measure.integral_compProd hi]
    simp_rw [integral_const_mul]
    have hm : AEStronglyMeasurable (fun o => g o * ∫ z, f z ∂C o) (μ.map O) := by
      simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply, integral_const_mul] using
        hi.aestronglyMeasurable.integral_kernel_compProd
    rw [integral_map hO.aemeasurable hm]
    change (∫ p, J p ∂μ.map (fun w => (O w, V w))) = _
    rw [integral_map (hO.prodMk hV).aemeasurable (J.continuous.aestronglyMeasurable)]
    have ht := (ocy_top_bridge_tilt_weighted_test N T W hW a b ha hab g f).2.2.2.2
    dsimp only at ht
    calc
      _ = _ := ht
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with w
        exact congrArg (g (O w) * ·)
          (tilt_test_ratio N a b ha hab W (T.1 w) (C (O w)) (htilt (T.1 w)) f).2.2.symm
  -- Disintegration supplies one common almost-everywhere equality of measures.
  have heq := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hV hjoint
  have hback := ae_of_ae_map hO.aemeasurable heq
  filter_upwards [hback] with w hw
  change is_top_bridge_tilt N a b ha hab W (T.1 w) (condDistrib V O μ (O w))
  rw [hw]
  exact htilt (T.1 w)

end PathLaws.Polymer.OCY
