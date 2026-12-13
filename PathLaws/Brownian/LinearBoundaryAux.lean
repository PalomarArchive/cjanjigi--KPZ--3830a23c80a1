module

public import PathLaws.Brownian.VectorFiltrationAux
public import Mathlib.Probability.Martingale.Basic
public import PathLaws.Measure.ProbabilityMartingaleTightness
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Exponential Brownian martingales for linear boundary estimates. -/

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- A centered Gaussian variable has an integrable compensated exponential with mean one.
This is the Gaussian moment step for the estimate used in `lm:bb535`. -/
theorem HasLaw.integrable_compensated_exp {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2)) μ ∧
      (∫ ω, Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2) ∂μ) = 1 := by
  -- Gaussian exponential moments remain integrable after deterministic compensation.
  have hi := hX.integrable_comp (integrable_exp_mul_gaussianReal θ)
  have hm := mgf_gaussianReal hX θ
  change (∫ ω, Real.exp (θ * X ω) ∂μ) = _ at hm
  have he (ω : Ω) : Real.exp (θ * X ω - θ ^ 2 * (v : ℝ) / 2) =
      Real.exp (θ * X ω) * Real.exp (-(θ ^ 2 * (v : ℝ) / 2)) := by
    rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  simp_rw [he]
  refine ⟨hi.mul_const _, ?_⟩
  rw [integral_mul_const, hm, ← Real.exp_add]
  simp only [zero_mul, zero_add, mul_comm (v : ℝ) (θ ^ 2), add_neg_cancel, Real.exp_zero]

/-- The compensated exponential of Brownian motion is a martingale in its natural filtration.
This is the exponential martingale step for the estimate used in `lm:bb535`. -/
theorem IsBrownianReal.martingale_exp {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ] (hB : IsBrownianReal B μ) (hm : ∀ t, StronglyMeasurable (B t)) (θ : ℝ) :
    Martingale (fun t ω => Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2))
      (Filtration.natural B hm) μ := by
  -- Adaptation follows from the natural filtration.
  let F := Filtration.natural B hm
  have had := Filtration.stronglyAdapted_natural hm
  have hi (t : ℝ≥0) :=
    HasLaw.integrable_compensated_exp (hB.toIsPreBrownianReal.hasLaw_eval t) θ
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · exact ((had t).measurable.const_mul θ |>.sub measurable_const).exp.stronglyMeasurable
  · -- Factor the future exponential into its past value and an independent increment.
    let Y : Ω → ℝ := fun ω => Real.exp (θ * (B t ω - B s ω) -
        θ ^ 2 * ((t : ℝ) - (s : ℝ)) / 2)
    let Z : Ω → ℝ := fun ω => Real.exp (θ * B s ω - θ ^ 2 * (s : ℝ) / 2)
    have hY := HasLaw.integrable_compensated_exp
      (VectorFiltrationAux.scalar_hasLaw_sub hB hst) θ
    rw [NNReal.coe_sub hst] at hY
    have hfactor : (fun ω => Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2)) = Z * Y := by
      funext ω
      dsimp [Z, Y]
      rw [← Real.exp_add]; congr 1; ring
    have hYm : Measurable Y := by dsimp [Y]; fun_prop
    have hind : Indep (MeasurableSpace.comap Y inferInstance) (F s) μ := by
      rw [Filtration.natural_eq_comap]
      exact (VectorFiltrationAux.scalar_indep_past hB hst).comp
        (by fun_prop : Measurable (fun x : ℝ => Real.exp (θ * x -
          θ ^ 2 * ((t : ℝ) - (s : ℝ)) / 2))) measurable_id
    -- Independence makes the conditional increment mean one; pull out the past factor.
    have hc := condExp_indep_eq hYm.comap_le (F.le s)
      (comap_measurable Y).stronglyMeasurable hind
    change μ[(fun ω => Real.exp (θ * B t ω - θ ^ 2 * (t : ℝ) / 2)) | F s] =ᵐ[μ] Z
    rw [hfactor]
    have hp := condExp_mul_of_stronglyMeasurable_left
      (((had s).measurable.const_mul θ |>.sub measurable_const).exp.stronglyMeasurable)
      (hfactor ▸ (hi t).1) hY.1
    change μ[Z * Y | F s] =ᵐ[μ] Z * μ[Y | F s] at hp
    filter_upwards [hp, hc] with ω hpω hcω
    change μ[Z * Y | F s] ω = Z ω * μ[Y | F s] ω at hpω
    rw [hpω, hcω, hY.2, mul_one]

/-- Doob's inequality bounds a nonnegative mean-one martingale on any finite time mesh.
This is the finite-horizon step for the estimate used in `lm:bb535`. -/
theorem martingale_finite_mesh_bound [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hpos : ∀ t ω, 0 ≤ M t ω)
    (hint : ∀ t, Integrable (M t) μ) (hmean : ∀ t, (∫ ω, M t ω ∂μ) = 1)
    (S : Finset ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ t ∈ S, (ε : ℝ) ≤ M t ω} ≤ 1 := by
  classical
  by_cases hS : S.Nonempty
  · -- Enumerate the finite mesh in increasing order and hold its last time fixed.
    have hcard : 0 < S.card := Finset.card_pos.mpr hS
    let τ : ℕ → ℝ≥0 := fun n => S.orderEmbOfFin rfl
      ⟨min n (S.card - 1), by omega⟩
    have hτ : Monotone τ := by
      intro n k hnk
      apply (S.orderEmbOfFin rfl).monotone
      exact min_le_min_right _ hnk
    let G : Filtration ℕ mΩ :=
      { seq := fun n => F (τ n)
        mono' := fun _ _ h => F.mono (hτ h)
        le' := fun n => F.le (τ n) }
    have hMG : Martingale (fun n => M (τ n)) G μ :=
      ⟨fun n => hM.1 (τ n), fun n k hnk => hM.2 _ _ (hτ hnk)⟩
    have hsubset : {ω | ∃ t ∈ S, (ε : ℝ) ≤ M t ω} ⊆
        {ω | ∃ n, (ε : ℝ) ≤ M (τ n) ω} := by
      rintro ω ⟨t, ht, hε⟩
      let i : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨t, ht⟩
      have hi : τ i = t := by
        dsimp [τ]
        have hidx : (⟨min (i : ℕ) (S.card - 1), by omega⟩ : Fin S.card) = i :=
          Fin.ext (min_eq_left (by omega))
        rw [hidx]
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
      exact ⟨i, hi ▸ hε⟩
    -- Reuse the maximal inequality for crossings at all sampled natural times.
    have hmax := martingale_measure_exists_le μ G (fun n => M (τ n)) hMG
      (fun n ω => hpos (τ n) ω) ε 1 (fun n => ⟨hint (τ n), hmean (τ n)⟩)
    exact (mul_le_mul' le_rfl (measure_mono hsubset)).trans
      (by simpa only [ENNReal.ofReal_one] using hmax)
  · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [this, Finset.notMem_empty, false_and, exists_false, Set.ofPred_false,
      measure_empty, mul_zero, zero_le]


/-- Exhausting finite meshes gives the maximal bound on any countable set of times.
This is the increasing-mesh and horizon step for the estimate used in `lm:bb535`. -/
theorem martingale_countable_mesh_bound [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hpos : ∀ t ω, 0 ≤ M t ω)
    (hint : ∀ t, Integrable (M t) μ) (hmean : ∀ t, (∫ ω, M t ω ∂μ) = 1)
    {I : Type*} [Countable I] (τ : I → ℝ≥0) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ i, (ε : ℝ) ≤ M (τ i) ω} ≤ 1 := by
  classical
  -- All finite subsets form a directed exhaustion of the countable mesh.
  let E : Finset I → Set Ω := fun S => {ω | ∃ i ∈ S, (ε : ℝ) ≤ M (τ i) ω}
  have hdir : Directed (· ⊆ ·) E := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · rintro ω ⟨i, hi, hε⟩
      exact ⟨i, Finset.mem_union_left T hi, hε⟩
    · rintro ω ⟨i, hi, hε⟩
      exact ⟨i, Finset.mem_union_right S hi, hε⟩
  have heq : {ω | ∃ i, (ε : ℝ) ≤ M (τ i) ω} = ⋃ S, E S := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, E]
    exact ⟨fun ⟨i, hi⟩ => ⟨{i}, i, Finset.mem_singleton_self i, hi⟩,
      fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
  rw [heq, hdir.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro S
  have hE : E S = {ω | ∃ t ∈ S.image τ, (ε : ℝ) ≤ M t ω} := by
    ext ω
    simp only [E, mem_ofPred_eq, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hε⟩
      exact ⟨τ i, ⟨i, hi, rfl⟩, hε⟩
    · rintro ⟨t, ⟨i, hi, rfl⟩, hε⟩
      exact ⟨i, hi, hε⟩
  rw [hE]
  exact martingale_finite_mesh_bound hM hpos hint hmean _ ε

/-- Continuity extends the countable-mesh maximal bound to strict crossings at all real times.
This is the dense-time step for the estimate used in `lm:bb535`. -/
theorem martingale_continuous_maximal_bound [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M F μ) (hpos : ∀ t ω, 0 ≤ M t ω)
    (hint : ∀ t, Integrable (M t) μ) (hmean : ∀ t, (∫ ω, M t ω ∂μ) = 1)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω)) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * μ {ω | ∃ t, (ε : ℝ) < M t ω} ≤ 1 := by
  -- Every strict crossing by a continuous path is witnessed on a countable dense set.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let : Countable D := hDc.to_subtype
  have hsub : {ω | ∃ t, (ε : ℝ) < M t ω} ≤ᵐ[μ]
      {ω | ∃ t : D, (ε : ℝ) ≤ M t ω} := by
    filter_upwards [hc] with ω hω
    rintro ⟨t, ht⟩
    obtain ⟨s, hsD, hs⟩ := hDd.exists_mem_open (isOpen_lt continuous_const hω) ⟨t, ht⟩
    exact ⟨⟨s, hsD⟩, hs.le⟩
  exact (mul_le_mul' le_rfl (measure_mono_ae hsub)).trans
    (martingale_countable_mesh_bound hM hpos hint hmean (fun t : D => t.val) ε)

end PathLaws
