module

public import KPZInvariance.Mollified.DirectionalAux

/-! Reference starts and product polymer densities, [BI-3.2]–[BI-3.4]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- Two translated reference path integrals preserve joint measurability;
this supplies the two-replica representatives in [BI-3.3]. -/
theorem measurable_pair_reference_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : StandardWienerLaw) (T : ℝ≥0)
    (F : (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) × Ω → ℝ)
    (mF : Measurable F) :
    Measurable (fun q : (ℝ × ℝ) × Ω => ∫ X₁, ∫ X₂, F ((X₁, X₂), q.2)
      ∂referencePathLaw ν T q.1.2 ∂referencePathLaw ν T q.1.1) := by
  have mh := integral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) ×
      (C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω) => F ((q.2.1, q.1), q.2.2))
    (mF.comp ((measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd))
  have mg := integral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (ℝ × Ω) =>
      ∫ X₂, F ((q.1, X₂), q.2.2) ∂referencePathLaw ν T q.2.1)
    (mh.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)))
  exact mg.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The product polymer law is the normalized product reference density;
[BI-3.3] uses this identity only on the two positive finite domains. -/
theorem polymerLaw_prod_density {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x₁ x₂ : ℝ) (ω : Ω)
    (h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁)
    (h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂) :
    (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
      (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩) =
    ((referencePathLaw ν T x₁).prod (referencePathLaw ν T x₂)).withDensity
      (fun p => ENNReal.ofReal (pathWeight S b φ ε s T p.1 ω * pathWeight S b φ ε s T p.2 ω) /
        (mollifiedPartition S b φ ε s T ν x₁ ω * mollifiedPartition S b φ ε s T ν x₂ ω)) := by
  have : IsProbabilityMeasure (referencePathLaw ν T x₁) := by unfold referencePathLaw; infer_instance
  have : IsProbabilityMeasure (referencePathLaw ν T x₂) := by unfold referencePathLaw; infer_instance
  have hw := pathWeight_joint_provider P S b φ ε s T
  have ml : Measurable (fun X => pathWeight S b φ ε s T X ω) := hw.2.2.2.1.comp (f := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => (X, ω)) measurable_prodMk_right
  rw [polymerLaw, polymerLaw, prod_withDensity (ml.ennreal_ofReal.div_const _)
    (ml.ennreal_ofReal.div_const _)]
  congr 1
  funext p
  rw [ENNReal.ofReal_mul (hw.2.2.2.2 p.1 ω).2.1.le]
  exact (ENNReal.mul_div_mul_comm (Or.inl h₁.1.ne') (Or.inl h₁.2.ne)).symm

/-- Reference paths start at the prescribed point almost surely, as used
when freezing the first path in [BI-5.2]. -/
theorem referencePathLaw_start_ae (ν : StandardWienerLaw) (T : ℝ≥0) (x : ℝ) :
    ∀ᵐ X ∂referencePathLaw ν T x, X ⟨0, le_rfl, T.2⟩ = x := by
  have ms : MeasurableSet {X : C(Icc (0 : ℝ) (T : ℝ), ℝ) | X ⟨0, le_rfl, T.2⟩ = x} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  apply (ae_map_iff (PathLaws.measurable_segment T x).aemeasurable ms).mpr
  filter_upwards [ν.2.eval_zero_ae_eq_zero] with w hw
  change x + w 0 = x
  rw [hw, add_zero]

/-- Absolute continuity preserves the prescribed start under each polymer law;
[BI-3.2]–[BI-3.4]. The positive finite domain and its witness stay fixed. -/
theorem polymerLaw_start_ae {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x) :
    ∀ᵐ X ∂polymerLaw S b φ ε s T ν x ω, X ⟨0, le_rfl, T.2⟩ = x := by
  exact (show polymerLaw S b φ ε s T ν x ω ≪ referencePathLaw ν T x from
    withDensity_absolutelyContinuous _ _).ae_le (referencePathLaw_start_ae ν T x)

/-- Integrating a jointly measurable insertion against a fixed reference law
and dividing by a measurable normalizer preserves measurability; [BI-5.2]. -/
theorem measurable_normalized_path_mean {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] (ρ : Measure A) [SFinite ρ]
    (G : A × A → ℝ) (mG : Measurable G) (L : A × Ω → ℝ) (mL : Measurable L)
    (z : Ω → ℝ) (mz : Measurable z) :
    Measurable (fun q : A × Ω => (∫ X, G (q.1, X) * L (X, q.2) ∂ρ) / z q.2) := by
  have mg : Measurable (fun q : A × (A × Ω) => G (q.2.1, q.1)) :=
    mG.comp (measurable_snd.fst.prodMk measurable_fst)
  have ml : Measurable (fun q : A × (A × Ω) => L (q.1, q.2.2)) :=
    mL.comp (measurable_fst.prodMk measurable_snd.snd)
  exact ((mg.mul ml).stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable.div
    (mz.comp measurable_snd)

/-- An integrable polymer insertion equals its normalized reference integral;
[BI-3.2]–[BI-3.4]. All terms use the same positive finite domain witness. -/
theorem integral_polymerLaw {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ)
    (ω : polymerDomain S b φ ε s T ν x)
    (F : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (hF : Integrable F (polymerLaw S b φ ε s T ν x ω)) :
    (∫ X, F X ∂polymerLaw S b φ ε s T ν x ω) =
      (∫ X, pathWeight S b φ ε s T X ω.1 * F X ∂referencePathLaw ν T x) /
        (mollifiedPartition S b φ ε s T ν x ω.1).toReal := by
  have hw := pathWeight_joint_provider P S b φ ε s T
  exact (integral_withDensity_normalized (referencePathLaw ν T x)
    (fun X => pathWeight S b φ ε s T X ω.1) F hw.2.2.2.1.of_uncurry_right
    (fun X => (hw.2.2.2.2 X ω.1).2.1.le) _ ω.2.1 ω.2.2 hF).2

/-- Transport an integrable endpoint insertion from the product endpoint laws
back to the same two path laws; [BI-3.3]. -/
theorem integral_pair_endpoints (T : ℝ≥0)
    (μ₁ μ₂ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) [SFinite μ₁] [SFinite μ₂]
    (F : ℝ × ℝ → ℝ)
    (hF : Integrable F ((μ₁.map (fun X => X ⟨T, T.2, le_rfl⟩)).prod
      (μ₂.map (fun X => X ⟨T, T.2, le_rfl⟩)))) :
    (∫ p, F p ∂(μ₁.map (fun X => X ⟨T, T.2, le_rfl⟩)).prod
      (μ₂.map (fun X => X ⟨T, T.2, le_rfl⟩))) =
    ∫ p, F (p.1 ⟨T, T.2, le_rfl⟩, p.2 ⟨T, T.2, le_rfl⟩) ∂μ₁.prod μ₂ := by
  have me : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => X ⟨T, T.2, le_rfl⟩) :=
    ContinuousMap.measurable_eval _
  rw [Measure.map_prod_map μ₁ μ₂ me me] at hF ⊢
  exact integral_map (me.prodMap me).aemeasurable hF.aestronglyMeasurable

end KPZInvariance
