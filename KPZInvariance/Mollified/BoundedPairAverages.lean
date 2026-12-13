module

public import KPZInvariance.Mollified.DirectionalSectionsAux
public import KPZInvariance.Mollified.PolymerLawIntegrals

/-! Bounded two-path polymer averages, [BI-3.2]–[BI-3.4]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- Bounded measurable environment-dependent insertions have bounded jointly
measurable polymer means; this supplies the iterated path average in [BI-3.2]. -/
theorem exists_bounded_environment_path_mean {J Ω ι : Type*}
    [MeasurableSpace J] [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal)
    (H : J × C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ) (mH : Measurable H)
    (M : ℝ) (hM : 0 ≤ M) (bH : ∀ j X ω, |H (j, X, ω)| ≤ M) :
    ∃ A : J × ℝ × Ω → ℝ, Measurable A ∧ (∀ j x ω, |A (j, x, ω)| ≤ M) ∧
      ∀ j x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
        Integrable (fun X => H (j, X, ω)) (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
        A (j, x, ω) = ∫ X, H (j, X, ω) ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩ := by
  have hw := pathWeight_joint_provider P S b φ ε s T
  let N := fun q : J × ℝ × Ω =>
    (∫ X, pathWeight S b φ ε s T X q.2.2 * H (q.1, X, q.2.2)
      ∂referencePathLaw ν T q.2.1) / (Z q.2.2).1 q.2.1
  have mn₀ := integral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (J × Ω) =>
      pathWeight S b φ ε s T q.1 q.2.2 * H (q.2.1, q.1, q.2.2))
    ((hw.2.2.2.1.comp (measurable_fst.prodMk measurable_snd.snd)).mul
      (mH.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))))
  have mz : Measurable (fun q : J × ℝ × Ω => (Z q.2.2).1 q.2.1) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp mZ).comp measurable_snd.snd).prodMk measurable_snd.fst)
  have mn : Measurable N := (mn₀.comp
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).div mz
  let A := fun q => max (-M) (min M (N q))
  refine ⟨A, measurable_const.max (measurable_const.min mn), ?_, ?_⟩
  · intro j x ω
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hM]) (min_le_left _ _)⟩
  · intro j x
    filter_upwards [hZ x] with ω hz
    intro hω
    have : IsProbabilityMeasure (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) :=
      (polymerLaw_probability_provider P S b φ ε s T ν x ⟨ω, hω⟩).2.2
    have mh : Measurable (fun X => H (j, X, ω)) :=
      mH.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hi : Integrable (fun X => H (j, X, ω))
        (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) := Integrable.of_bound mh.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using bH j X ω)
    have he := (integral_withDensity_normalized (referencePathLaw ν T x)
      (fun X => pathWeight S b φ ε s T X ω) (fun X => H (j, X, ω))
      (hw.2.2.2.1.comp (f := fun X => (X, ω)) measurable_prodMk_right)
      (fun X => (hw.2.2.2.2 X ω).2.1.le) _ hω.1 hω.2 hi).2
    have hb : |∫ X, H (j, X, ω) ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩| ≤ M := by
      simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := polymerLaw S b φ ε s T ν x ⟨ω, hω⟩)
          (Filter.Eventually.of_forall fun X =>
          show ‖H (j, X, ω)‖ ≤ M from by simpa only [Real.norm_eq_abs] using bH j X ω)
    have hn : N (j, x, ω) = ∫ X, H (j, X, ω) ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩ := by
      change _ / (Z ω).1 x = _
      rw [hz.2]
      exact he.symm
    refine ⟨hi, ?_⟩
    change max (-M) (min M (N (j, x, ω))) = _
    rw [hn, min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]


/-- A bounded continuous two-path insertion has a jointly measurable polymer mean
and a shared first-path mean; [BI-3.2]–[BI-3.4]. At each fixed pair of starts,
the formulas use the same partition profile, domains and domain witnesses. -/
theorem exists_bounded_polymer_pair_mean {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (I : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (hI : Continuous I) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ X₁ X₂, |I (X₁, X₂)| ≤ C)
    (hZ : ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
      (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal) :
    ∃ B : (ℝ × ℝ) × Ω → ℝ,
      (Measurable B ∧ ∀ x₁ x₂ : ℝ, ∀ᵐ ω ∂P,
        ω ∈ polymerDomain S b φ ε s T ν x₁ ∧
        ω ∈ polymerDomain S b φ ε s T ν x₂ ∧
        ∀ (h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁)
          (h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂),
          Integrable I ((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
            (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩)) ∧
          B ((x₁, x₂), ω) = ∫ q, I q ∂((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
            (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩))) ∧
      (∀ x₁ x₂ ω, |B ((x₁, x₂), ω)| ≤ C) ∧
      ∃ U : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ,
        Measurable U ∧ (∀ X x ω, |U (X, x, ω)| ≤ C) ∧
        (∀ X₁ x₂, ∀ᵐ ω ∂P,
          Integrable (fun X₂ => I (X₁, X₂) *
            pathWeight S b φ ε s T X₂ ω) (referencePathLaw ν T x₂) ∧
          U (X₁, x₂, ω) = (∫ X₂, I (X₁, X₂) *
            pathWeight S b φ ε s T X₂ ω ∂referencePathLaw ν T x₂) / (Z ω).1 x₂) ∧
        ∀ x₁ x₂, ∀ᵐ ω ∂P, ∀ h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁,
          Integrable (fun X₁ => U (X₁, x₂, ω)) (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) ∧
          B ((x₁, x₂), ω) = ∫ X₁, U (X₁, x₂, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩ := by
  have mI : Measurable I := hI.measurable
  have hw := pathWeight_joint_provider P S b φ ε s T
  have mL : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T q.1 q.2) := hw.2.2.2.1
  have hz (x) : ∀ᵐ ω ∂P, Integrable (fun X => pathWeight S b φ ε s T X ω)
      (referencePathLaw ν T x) ∧ (Z ω).1 x = ∫ X, pathWeight S b φ ε s T X ω ∂referencePathLaw ν T x :=
    (hZ x).mono fun ω hω => ⟨(polymerLaw_probability_provider P S b φ ε s T ν x ⟨ω, hω.1⟩).1,
      hω.2.trans (polymerLaw_probability_provider P S b φ ε s T ν x ⟨ω, hω.1⟩).2.1.symm⟩
  -- First average over the second path, retaining its bounded version.
  obtain ⟨U, mU, bU, hU⟩ := exists_bounded_path_mean P ν T
    (fun X ω => pathWeight S b φ ε s T X ω) hw.2.2.2.1
    (fun X ω => (hw.2.2.2.2 X ω).2.1) Z mZ hz
    (fun X₁ X₂ => I (X₁, X₂)) hI.measurable C hC (fun X₁ X₂ => hb X₁ X₂)
  have mH : Measurable (fun q : ℝ × C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      U (q.2.1, q.1, q.2.2)) :=
    mU.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  -- Then average that version over the first path.
  obtain ⟨V, mV, bV, hV⟩ := exists_bounded_environment_path_mean P S b φ ε s T ν Z mZ hZ
    (fun q : ℝ × C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => U (q.2.1, q.1, q.2.2)) mH C hC
    (fun x X ω => bU X x ω)
  let B := fun q : (ℝ × ℝ) × Ω => V (q.1.2, q.1.1, q.2)
  have mB : Measurable B := mV.comp
    (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  refine ⟨B, ⟨mB, ?_⟩, (fun x₁ x₂ ω => bV x₂ x₁ ω),
    U, mU, bU, hU, (fun x₁ x₂ => hV x₂ x₁)⟩
  intro x₁ x₂
  have hp (x : ℝ) : IsProbabilityMeasure (referencePathLaw ν T x) := by
    unfold referencePathLaw
    infer_instance
  -- Compare the measurable first mean with its literal normalized integral.
  let R := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    (∫ X₂, I (q.1, X₂) * pathWeight S b φ ε s T X₂ q.2 ∂referencePathLaw ν T x₂) /
      (Z q.2).1 x₂
  have mr : Measurable R := measurable_normalized_path_mean (referencePathLaw ν T x₂)
    I mI (fun q => pathWeight S b φ ε s T q.1 q.2) mL
    (fun ω => (Z ω).1 x₂)
    ((ContinuousMap.measurable_eval x₂).comp (measurable_subtype_coe.comp mZ))
  have mu : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => U (q.1, x₂, q.2)) :=
    mU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hur : ∀ᵐ ω ∂P, ∀ᵐ X₁ ∂referencePathLaw ν T x₁, U (X₁, x₂, ω) = R (X₁, ω) := by
    apply (Measure.ae_ae_comm (μ := referencePathLaw ν T x₁) (ν := P)
      (show MeasurableSet {q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω | U (q.1, x₂, q.2) = R q}
        from measurableSet_eq_fun mu mr)).mp
    exact Filter.Eventually.of_forall fun X => (hU X x₂).mono fun ω hω => hω.2
  filter_upwards [hZ x₁, hZ x₂, hV x₂ x₁, hur] with ω hz₁ hz₂ hv hur
  refine ⟨hz₁.1, hz₂.1, fun h₁ h₂ => ?_⟩
  let μ₁ := polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩
  let μ₂ := polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩
  have : IsProbabilityMeasure μ₁ := (polymerLaw_probability_provider P S b φ ε s T ν x₁ ⟨ω, h₁⟩).2.2
  have : IsProbabilityMeasure μ₂ := (polymerLaw_probability_provider P S b φ ε s T ν x₂ ⟨ω, h₂⟩).2.2
  have hi : Integrable I (μ₁.prod μ₂) := Integrable.of_bound hI.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hb q.1 q.2)
  have hr : ∀ X₁, R (X₁, ω) = ∫ X₂, I (X₁, X₂) ∂μ₂ := by
    intro X₁
    have hi₂ : Integrable (fun X₂ => I (X₁, X₂)) μ₂ :=
      Integrable.of_bound (hI.measurable.comp measurable_prodMk_left).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun X₂ => by simpa only [Real.norm_eq_abs] using hb X₁ X₂)
    have he := (integral_withDensity_normalized (referencePathLaw ν T x₂)
      (fun X => pathWeight S b φ ε s T X ω) (fun X₂ => I (X₁, X₂))
      (hw.2.2.2.1.comp (f := fun X => (X, ω)) measurable_prodMk_right)
      (fun X => (hw.2.2.2.2 X ω).2.1.le) _ h₂.1 h₂.2 hi₂).2
    change _ / (Z ω).1 x₂ = _
    rw [hz₂.2]
    calc
      _ = (∫ X₂, pathWeight S b φ ε s T X₂ ω * I (X₁, X₂) ∂referencePathLaw ν T x₂) /
          (mollifiedPartition S b φ ε s T ν x₂ ω).toReal := by simp only [mul_comm]
      _ = _ := he.symm
  have hac : μ₁ ≪ referencePathLaw ν T x₁ := withDensity_absolutelyContinuous _ _
  have hur' : ∀ᵐ X ∂μ₁, U (X, x₂, ω) = R (X, ω) := hac.ae_le hur
  have heq : (fun X₁ => U (X₁, x₂, ω)) =ᵐ[μ₁] fun X₁ => ∫ X₂, I (X₁, X₂) ∂μ₂ :=
    hur'.mono fun X hX => hX.trans (hr X)
  refine ⟨hi, ?_⟩
  change V (x₂, x₁, ω) = _
  rw [(hv h₁).2, integral_congr_ae heq, integral_prod _ hi]


end KPZInvariance
