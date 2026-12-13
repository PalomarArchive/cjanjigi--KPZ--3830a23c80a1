module

public import ExtremeDecomposition.Proofs.InvariantPastTailVersionsAux
public import ExtremeDecomposition.Frozen.Core.Sufficiency.AreMEquivalentFields
public import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryTailFieldShiftStable
public import ExtremeDecomposition.Provider.ReverseMartingale.TendstoAeCondExpOfAntitone
public import ErgodicTheory.InvariantVersions
public import Mathlib.Order.Filter.AtTopBot.CompleteLattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

private theorem integer_past_mono {E : Type*} [MeasurableSpace E] {r s : ℤ} (hrs : r ≤ s) :
    pastLE (fun _ : ℤ => E) r ≤ pastLE (fun _ : ℤ => E) s := by
  apply iSup_le
  intro u
  exact le_iSup_of_le (⟨u.val, le_trans u.property hrs⟩ : Set.Iic s) le_rfl

private theorem integer_past_le_ambient {E : Type*} [MeasurableSpace E] (r : ℤ) :
    pastLE (fun _ : ℤ => E) r ≤ (inferInstance : MeasurableSpace (ℤ → E)) := by
  apply iSup_le
  intro u
  exact measurable_iff_comap_le.mp (measurable_pi_apply u.val)

private theorem invariant_under_integerShifts {E : Type*} (A : Set (ℤ → E))
    (hA : integerShift 1 ⁻¹' A = A) : ∀ k : ℤ, integerShift k ⁻¹' A = A := by
  have hcomp (k l : ℤ) (B : Set (ℤ → E)) :
      integerShift k ⁻¹' (integerShift l ⁻¹' B) = integerShift (k + l) ⁻¹' B := by
    have hfun : (integerShift l ∘ integerShift k : (ℤ → E) → (ℤ → E)) =
        integerShift (k + l) := by
      funext ω s
      simp only [Function.comp_apply, integerShift]
      congr 1
      omega
    rw [← Set.preimage_comp, hfun]
  have hzero : (integerShift (0 : ℤ) : (ℤ → E) → (ℤ → E)) = id := by
    funext ω s
    exact congrArg ω (add_zero s)
  -- Unit invariance implies inverse invariance, and hence all integer iterates.
  have hinverse : integerShift (-1) ⁻¹' A = A := by
    have h := congrArg (fun B => integerShift (-1) ⁻¹' B) hA
    rw [hcomp, neg_add_cancel, hzero, Set.preimage_id_eq] at h
    exact h.symm
  intro k
  induction k using Int.induction_on with
  | zero => exact hzero ▸ rfl
  | succ n ih => rw [← hcomp, hA, ih]
  | pred n ih => rw [sub_eq_add_neg, ← hcomp, hinverse, ih]

private theorem invariant_indicator_tail_version {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℤ → E))
    (hP : ∀ k : ℤ, MeasurePreserving (integerShift k) (P : Measure (ℤ → E))
      (P : Measure (ℤ → E)))
    (A : Set (ℤ → E)) (hA : MeasurableSet A)
    (hinv : ∀ k : ℤ, integerShift k ⁻¹' A = A) :
    ∃ g : (ℤ → E) → ℝ, Measurable[stationaryTailField E] g ∧
      g =ᵐ[(P : Measure (ℤ → E))] A.indicator (fun _ => (1 : ℝ)) := by
  let ℱ : ℕ → MeasurableSpace (ℤ → E) := fun n => pastLE (fun _ : ℤ => E) (-(n : ℤ))
  have hℱ : Antitone ℱ := fun i j hij => integer_past_mono (by omega)
  have hℱ_le (n : ℕ) : ℱ n ≤ (inferInstance : MeasurableSpace (ℤ → E)) :=
    integer_past_le_ambient _
  -- The negative natural cutoffs are coinitial among integer cutoffs.
  have hfields : (⨅ n, ℱ n) = stationaryTailField E := by
    have hmono : Monotone (pastLE (fun _ : ℤ => E)) := fun _ _ h => integer_past_mono h
    exact hmono.iInf_comp_tendsto_atBot
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  let f : (ℤ → E) → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f (P : Measure (ℤ → E)) := (integrable_const (1 : ℝ)).indicator hA
  -- The L¹ approximation gives a version in every past, so each conditional is f.
  have hce (n : ℕ) : (P : Measure (ℤ → E))[f | ℱ n] =ᵐ[(P : Measure (ℤ → E))] f :=
    condExp_of_aestronglyMeasurable' (hℱ_le n)
      (invariant_indicator_aestronglyMeasurable_past P hP A hA hinv (-(n : ℤ))) hf
  -- Reverse convergence identifies the conditional expectation on the raw tail.
  have hlim := tendsto_ae_condExp_of_antitone_provider (P : Measure (ℤ → E))
    ℱ hℱ hℱ_le f hf
  refine ⟨(P : Measure (ℤ → E))[f | ⨅ n, ℱ n], ?_, ?_⟩
  · rw [hfields]
    exact stronglyMeasurable_condExp.measurable
  · filter_upwards [hlim, ae_all_iff.mpr hce] with ω hω heq
    have hc : Tendsto (fun _ : ℕ => f ω) atTop
        (𝓝 ((P : Measure (ℤ → E))[f | ⨅ n, ℱ n] ω)) := by
      simpa only [heq] using hω
    exact tendsto_nhds_unique hc tendsto_const_nhds

/-- Dynkin §12, discrete invariant-field comparison: under each stationary law,
the full invariant field and the invariant past tail have the same events modulo null sets. -/
theorem invariants_equivalent_stationaryInvariantTail {E : Type*} [MeasurableSpace E]
    (P : ProbabilityMeasure (ℤ → E))
    (hP : ∀ k : ℤ, MeasurePreserving (integerShift k) (P : Measure (ℤ → E))
      (P : Measure (ℤ → E))) :
    AreMEquivalentFields ({P} : Set (ProbabilityMeasure (ℤ → E)))
      (MeasurableSpace.invariants (integerShift 1)) (stationaryInvariantTailField E) := by
  classical
  let m : MeasurableSpace (ℤ → E) := inferInstance
  let μ : Measure (ℤ → E) := P
  have htail : stationaryTailField E ≤ m :=
    (iInf_le _ (0 : ℤ)).trans (integer_past_le_ambient 0)
  have hsub : stationaryInvariantTailField E ≤ MeasurableSpace.invariants (integerShift 1) :=
    fun A hA => ⟨htail A hA.1, hA.2⟩
  refine ⟨MeasurableSpace.invariants_le _, hsub.trans (MeasurableSpace.invariants_le _), ?_⟩
  intro Q hQ
  have hQP : Q = P := Set.mem_singleton_iff.mp hQ
  subst Q
  constructor
  · intro A hA
    have hAm : MeasurableSet A := hA.1
    have hAi := invariant_under_integerShifts A hA.2
    -- First obtain a representative measurable for the literal raw past tail.
    obtain ⟨g, hgm, hgf⟩ := invariant_indicator_tail_version P hP A hAm hAi
    let μ₀ : @Measure (ℤ → E) (stationaryTailField E) := μ.trim htail
    -- Restrict the group action and stationary law to the tail field.
    let : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
    let T : Multiplicative ℤ → @MeasurableEquiv (ℤ → E) (ℤ → E)
        (stationaryTailField E) (stationaryTailField E) := fun k => by
      let : MeasurableSpace (ℤ → E) := stationaryTailField E
      exact
        { toFun := integerShift k.toAdd
          invFun := integerShift (-k.toAdd)
          left_inv := by intro ω; funext s; simp only [integerShift]; congr 1; omega
          right_inv := by intro ω; funext s; simp only [integerShift]; congr 1; omega
          measurable_toFun := integerShift_measurable_stationaryTail k.toAdd
          measurable_invFun := integerShift_measurable_stationaryTail (-k.toAdd) }
    have hT (k : Multiplicative ℤ) :
        @MeasurePreserving (ℤ → E) (ℤ → E) (stationaryTailField E)
          (stationaryTailField E) (T k) μ₀ μ₀ := by
      let : MeasurableSpace (ℤ → E) := stationaryTailField E
      change MeasurePreserving (integerShift k.toAdd) μ₀ μ₀
      refine ⟨integerShift_measurable_stationaryTail k.toAdd, ?_⟩
      apply Measure.ext
      intro B hB
      rw [Measure.map_apply (integerShift_measurable_stationaryTail k.toAdd) hB]
      have hpre : μ (integerShift k.toAdd ⁻¹' B) = μ B :=
        @MeasurePreserving.measure_preimage (ℤ → E) (ℤ → E) m m μ μ
          (integerShift k.toAdd) (hP k.toAdd) B
          (@MeasurableSet.nullMeasurableSet _ m μ B (htail B hB))
      exact (trim_measurableSet_eq htail
        (integerShift_measurable_stationaryTail k.toAdd hB)).trans
        (hpre.trans (trim_measurableSet_eq htail hB).symm)
    have hginv (k : Multiplicative ℤ) :
        (fun ω => g (T k ω)) =ᵐ[μ₀] g := by
      -- The tail version inherits almost-sure invariance from the invariant indicator.
      apply StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable htail
        (hgm.comp (integerShift_measurable_stationaryTail k.toAdd)).stronglyMeasurable
        hgm.stronglyMeasurable
      filter_upwards [(hP k.toAdd).quasiMeasurePreserving.ae_eq_comp hgf, hgf] with ω hω hω'
      change g (integerShift k.toAdd ω) = _ at hω
      change g (integerShift k.toAdd ω) = g ω
      rw [hω, hω']
      have hmem : integerShift k.toAdd ω ∈ A ↔ ω ∈ A := by
        change ω ∈ integerShift k.toAdd ⁻¹' A ↔ ω ∈ A
        rw [hAi]
      simp only [Function.comp_apply, Set.indicator, hmem]
    -- The countable-group invariant-version theorem removes the exceptional set within the tail.
    obtain ⟨v, hvm, hvg⟩ := @ErgodicTheory.invariant_version (ℤ → E)
      (stationaryTailField E) μ₀ (Multiplicative ℤ) inferInstance inferInstance T
      (by intro ω; funext s; change ω (s + 0) = ω s; rw [add_zero])
      (by intro k l ω; funext s
          change ω (s + (k.toAdd + l.toAdd)) = ω ((s + k.toAdd) + l.toAdd)
          rw [add_assoc])
      hT g hgm hginv
    let B : Set (ℤ → E) := v ⁻¹' Set.Ioi (1 / 2 : ℝ)
    have hBm : MeasurableSet[stationaryInvariantTailField E] B := by
      have hB (k : ℤ) : MeasurableSet[stationaryTailField E] B ∧
          integerShift k ⁻¹' B = B :=
        MeasurableSpace.measurableSet_iInf.mp (hvm measurableSet_Ioi) (Multiplicative.ofAdd k)
      exact ((stationaryTailField_shift_stable_provider (E := E)).2 B).mpr
        ⟨(hB 0).1, fun k => (hB k).2⟩
    have hvf : v =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) :=
      (ae_eq_of_ae_eq_trim hvg).trans hgf
    refine ⟨B, hBm, hAm, htail B hBm.1, ?_⟩
    -- Thresholding at one half recovers the original indicator almost surely.
    filter_upwards [hvf] with ω hω
    by_cases hωA : ω ∈ A <;> norm_num [Set.indicator, B, hω, hωA]
  · intro B hB
    exact ⟨B, hsub B hB, (hsub.trans (MeasurableSpace.invariants_le _)) B hB,
      (hsub.trans (MeasurableSpace.invariants_le _)) B hB, Filter.EventuallyEq.rfl⟩

end ExtremeDecomposition

end
