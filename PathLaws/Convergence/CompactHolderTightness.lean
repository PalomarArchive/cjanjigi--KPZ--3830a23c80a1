module

public import PathLaws.Convergence.IntervalCompactContainment
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Compact containment from Hölder bounds

The compact containment step in DOV, section 11. -/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

/-- DOV, section 11: a bound at one point and a uniform Hölder bound give a
compact set of continuous functions on a compact metric space. -/
theorem isCompact_holder_set {K : Type*} [MetricSpace K] [CompactSpace K]
    (x₀ : K) (M L α : ℝ) (hL : 0 ≤ L) (hα : 0 < α) :
    IsCompact {f : C(K, ℝ) | |f x₀| ≤ M ∧
      ∀ x y, dist (f x) (f y) ≤ L * dist x y ^ α} := by
  let A : Set C(K, ℝ) := {f | |f x₀| ≤ M ∧
    ∀ x y, dist (f x) (f y) ≤ L * dist x y ^ α}
  -- Fixed evaluation inequalities are closed.
  have hclosed : IsClosed A := by
    have heq : A = {f : C(K, ℝ) | |f x₀| ≤ M} ∩
        ⋂ (x : K) (y : K), {f : C(K, ℝ) | dist (f x) (f y) ≤ L * dist x y ^ α} := by
      ext f
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [heq]
    exact (isClosed_le (Continuous.abs (continuous_eval_const _)) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const)
  -- The diameter bound includes the case of diameter zero.
  let B := M + L * (Metric.diam (univ : Set K)) ^ α
  have hbound (f : C(K, ℝ)) (hf : f ∈ A) (x : K) : |f x| ≤ B := by
    have hd : dist x x₀ ≤ Metric.diam (univ : Set K) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    have hp : dist x x₀ ^ α ≤ (Metric.diam (univ : Set K)) ^ α :=
      Real.rpow_le_rpow (dist_nonneg) hd hα.le
    have ht := dist_triangle (f x) (f x₀) 0
    have hf' := hf.2 x x₀
    rw [Real.dist_eq] at hf'
    have hm := mul_le_mul_of_nonneg_left hp hL
    dsimp only [B]
    simp only [Real.dist_eq, sub_zero] at ht
    linarith only [ht, hf.1, hf', hm]
  -- Continuity of the Hölder modulus at zero yields a common modulus.
  have hequi : UniformEquicontinuous (fun f : A => (f.1 : K → ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have hc : Continuous (fun r : ℝ => L * r ^ α) :=
      continuous_const.mul (Real.continuous_rpow_const hα.le)
    have hz : L * (0 : ℝ) ^ α = 0 := by simp [Real.zero_rpow hα.ne']
    obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : ℝ))) ε hε
    refine ⟨δ, hδ, fun x y hxy f => ?_⟩
    have hmod := hδprop (x := dist x y) (by simpa using hxy)
    rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL (Real.rpow_nonneg dist_nonneg _))] at hmod
    exact (f.2.2 x y).trans_lt hmod
  -- Apply Arzelà–Ascoli to bounded continuous maps and transfer back.
  let T : Set (K →ᵇ ℝ) := BoundedContinuousFunction.toContinuousMap ⁻¹' A
  have hto : Continuous (BoundedContinuousFunction.toContinuousMap : (K →ᵇ ℝ) → C(K, ℝ)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact K ℝ).symm.continuous
  have hT : IsCompact T :=
    BoundedContinuousFunction.arzela_ascoli₂ (Icc (-B) B) isCompact_Icc T
      (hclosed.preimage hto)
      (fun f x hf => abs_le.mp (hbound f.toContinuousMap hf x))
      (hequi.equicontinuous.comp (fun f : T => (⟨f.1.toContinuousMap, f.2⟩ : A)))
  have himage : BoundedContinuousFunction.toContinuousMap '' T = A := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro f hf
    exact ⟨BoundedContinuousFunction.mkOfCompact f, hf, rfl⟩
  change IsCompact A
  rw [← himage]
  exact hT.image hto

/-- DOV, section 11: uniformly tight point values and Hölder bounds imply
uniform tightness of the continuous-path laws. -/
theorem isTightMeasureSet_of_holder_tails {K : Type*} [MetricSpace K] [CompactSpace K]
    (x₀ : K) (α : ℝ) (hα : 0 < α) (S : Set (ProbabilityMeasure C(K, ℝ)))
    (hpoint : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧ ∀ P ∈ S,
      (P : Measure C(K, ℝ)) {f | M < |f x₀|} ≤ ρ)
    (hholder : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ L : ℝ, 0 ≤ L ∧ ∀ P ∈ S,
      (P : Measure C(K, ℝ)) {f | ∃ x y, L * dist x y ^ α < dist (f x) (f y)} ≤ ρ) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(K, ℝ) => (P : Measure C(K, ℝ))) '' S) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ρ hρ
  -- Reserve half the budget for each tail.
  obtain ⟨M, _, hM⟩ := hpoint (ρ / 2) (ENNReal.half_pos hρ.ne')
  obtain ⟨L, hL, hLtail⟩ := hholder (ρ / 2) (ENNReal.half_pos hρ.ne')
  let A : Set C(K, ℝ) := {f | |f x₀| ≤ M ∧
    ∀ x y, dist (f x) (f y) ≤ L * dist x y ^ α}
  refine ⟨A, isCompact_holder_set x₀ M L α hL hα, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  -- A function outside the compact set fails one of the two bounds.
  have hcover : Aᶜ ⊆ {f | M < |f x₀|} ∪
      {f | ∃ x y, L * dist x y ^ α < dist (f x) (f y)} := by
    intro f hf
    simpa only [A, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le,
      not_forall, mem_union] using hf
  calc
    (P : Measure C(K, ℝ)) Aᶜ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ ρ / 2 + ρ / 2 := add_le_add (hM P hP) (hLtail P hP)
    _ = ρ := ENNReal.add_halves ρ

end PathLaws
