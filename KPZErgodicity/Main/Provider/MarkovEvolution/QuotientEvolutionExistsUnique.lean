module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution

/-! The representative evolution descends to positive scaling classes, in `Sst`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

private theorem sheEvolution_smul (z : GreensCDRP.NormalizedGreenFunction)
    (st : ForwardTimes) (c : ℝ≥0) (μ : Measure ℝ) :
    sheEvolution z st.1.2 st.1.1 st.2 (c • μ) =
      c • sheEvolution z st.1.2 st.1.1 st.2 μ := by
  -- At strictly increasing times, superposition is homogeneous in its measure.
  by_cases hst : st.1.1 < st.1.2
  · have hsuper (x : ℝ) :
        GreensCDRP.superposition z 1 st.1.1 st.1.2 x hst (c • μ) =
          c • GreensCDRP.superposition z 1 st.1.1 st.1.2 x hst μ := by
      exact lintegral_smul_measure c _
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hst]
    simp_rw [hsuper]
    exact withDensity_smul' (μ := volume) (c : ℝ≥0∞) _ ENNReal.coe_ne_top
  · -- The equal-time branch is the identity on measures.
    have hequal : st.1.1 = st.1.2 := le_antisymm st.2 (le_of_not_gt hst)
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, hequal,
      lt_self_iff_false, dite_false]

private theorem support_smul_pos (c : ℝ≥0) (hc : 0 < c) (μ : Measure ℝ) :
    (c • μ).support = μ.support := by
  -- Every neighborhood has positive mass after scaling exactly when it did before.
  ext x
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  change (∀ U ∈ nhds x, 0 < (c : ℝ≥0∞) * μ U) ↔
    ∀ U ∈ nhds x, 0 < μ U
  constructor
  · intro h U hU
    by_contra hn
    have hzero : μ U = 0 := le_antisymm (le_of_not_gt hn) bot_le
    have hpositive := h U hU
    rw [hzero, mul_zero] at hpositive
    exact (lt_irrefl 0) hpositive
  · intro h U hU
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.coe_pos.mpr hc)) (ne_of_gt (h U hU))

private theorem radonState_test_smul (c : ℝ≥0) (hc : 0 < c) (μ : Measure ℝ) :
    (IsFiniteMeasureOnCompacts (c • μ) ∧ (c • μ).support = Set.univ) ↔
      (IsFiniteMeasureOnCompacts μ ∧ μ.support = Set.univ) := by
  -- Finite scaling preserves compact finiteness; inverse scaling reflects it.
  have hforward (d : ℝ≥0) (hd : 0 < d) (ν : Measure ℝ)
      (hν : IsFiniteMeasureOnCompacts ν ∧ ν.support = Set.univ) :
      IsFiniteMeasureOnCompacts (d • ν) ∧ (d • ν).support = Set.univ := by
    let : IsFiniteMeasureOnCompacts ν := hν.1
    exact ⟨inferInstance, (support_smul_pos d hd ν).trans hν.2⟩
  constructor
  · intro h
    have hinverse : c⁻¹ • (c • μ) = μ := by
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hinverse ▸ hforward c⁻¹ (inv_pos.mpr hc) (c • μ) h
  · exact hforward c hc μ

private theorem radonState_smul (c : ℝ≥0) (hc : 0 < c) (μ : Measure ℝ) :
    AppendixD.radonScaling (radonState (c • μ)) (radonState μ) := by
  classical
  have htest := radonState_test_smul c hc μ
  -- Both tests succeed together, or both states are the cemetery.
  by_cases h : IsFiniteMeasureOnCompacts μ ∧ μ.support = Set.univ
  · simp only [radonState, dite_eq_left h, dite_eq_left (htest.mpr h)]
    exact ⟨c, hc, rfl⟩
  · have hscaled := mt htest.mp h
    simp only [radonState, dite_eq_right h, dite_eq_right hscaled]
    trivial

private theorem radonEvolution_respects_scaling (z : GreensCDRP.NormalizedGreenFunction)
    (st : ForwardTimes) (f g : AppendixD.Radon)
    (h : AppendixD.radonScaling f g) :
    AppendixD.radonScaling (radonEvolution z st f) (radonEvolution z st g) := by
  cases f with
  | inl μ =>
    cases g with
    | inl ν =>
      obtain ⟨c, hc, hμν⟩ := h
      -- Homogeneity and the identical state tests give equivalent outputs.
      change AppendixD.radonScaling
        (radonState (sheEvolution z st.1.2 st.1.1 st.2 μ.1.1))
        (radonState (sheEvolution z st.1.2 st.1.1 st.2 ν.1.1))
      rw [hμν, sheEvolution_smul]
      exact radonState_smul c hc _
    | inr _ => cases h
  | inr _ =>
    cases g with
    | inl _ => cases h
    | inr _ =>
      -- The cemetery is absorbing and has a singleton scaling class.
      trivial

/-- `Sst`: Green superposition defines a unique evolution on the positive scaling
classes of full-support Radon measures, with the cemetery fixed. -/
theorem quotient_evolution_existsUnique_provider (z : GreensCDRP.NormalizedGreenFunction) :
    ∃! S : ForwardTimes → AppendixD.RadonQuotient → AppendixD.RadonQuotient,
      ∀ st q q', is_quotient_evolution z st q q' ↔ S st q = q' := by
  -- Lift the representative action using its invariance under positive scaling.
  let S : ForwardTimes → AppendixD.RadonQuotient → AppendixD.RadonQuotient :=
    fun st => Quotient.lift
      (fun f => AppendixD.quotientProjection (radonEvolution z st f))
      (fun f g h => Quotient.sound (radonEvolution_respects_scaling z st f g h))
  have hgraph : ∀ st q q', is_quotient_evolution z st q q' ↔ S st q = q' := by
    intro st q q'
    -- Every quotient class has a representative, so its graph is the given relation.
    refine Quotient.inductionOn q (fun f => ?_)
    constructor
    · rintro ⟨g, hgf, hg⟩
      have hscale : AppendixD.radonScaling g f := Quotient.exact hgf
      have hout : AppendixD.quotientProjection (radonEvolution z st g) =
          AppendixD.quotientProjection (radonEvolution z st f) :=
        Quotient.sound (radonEvolution_respects_scaling z st g f hscale)
      exact hout.symm.trans hg
    · intro h
      exact ⟨f, rfl, h⟩
  refine ⟨S, hgraph, ?_⟩
  -- Any function with this graph agrees on every time and every quotient class.
  intro T hT
  funext st q
  exact (hT st q (S st q)).mp ((hgraph st q (S st q)).mpr rfl)

end KPZErgodicity

end
