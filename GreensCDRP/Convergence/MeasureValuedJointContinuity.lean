module

public import GreensCDRP.Topology.ICM.Nonzero

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TerminalMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Constructions
import GreensCDRP.Convergence.DiagonalTestLimits
import GreensCDRP.Convergence.InitialDataContinuity
import GreensCDRP.Convergence.StrictGapTestLimits
import GreensCDRP.InitialConditions.PreservationICM
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.Topology.ICM.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Measure-valued joint continuity

This is the `thm:jcont`(i) clause of arXiv:2208.11255v3, lines 399–402 and 1543–1554.
A positive limiting gap gives a strict tail; the diagonal uses D7. The Gaussian test
argument and the positive and negative parts of compact tests give the ICM coordinates.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal

universe u

private theorem compact_test_gaussian_bound (f : ℝ → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, |f x| ≤ A * Real.exp (-(1 * x ^ 2)) := by
  let F : C_c(ℝ, ℝ) := ⟨⟨f, hf⟩, hs⟩
  let C := ‖F.toBoundedContinuousFunction‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨m, hm⟩ := exists_nat_subset_Icc_succ hs.isCompact
  let R : ℝ := m + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨C * Real.exp (R ^ 2), by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have hn : |f x| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact (F.toBoundedContinuousFunction.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
    have hexp : 1 ≤ Real.exp (R ^ 2) * Real.exp (-(1 * x ^ 2)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, one_mul]
      linarith
    exact hn.trans (by rw [mul_assoc]; exact le_mul_of_one_le_right hC.le hexp)
  · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hm h))
    rw [hz, abs_zero]
    positivity

private theorem gaussian_bound_pos_neg (f : ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, 0 ≤ max (f x) 0 ∧ max (f x) 0 ≤ A * Real.exp (-(a * x ^ 2))) ∧
    (∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, 0 ≤ max (-f x) 0 ∧ max (-f x) 0 ≤ A * Real.exp (-(a * x ^ 2))) := by
  obtain ⟨A, hA, hbound⟩ := compact_test_gaussian_bound f hf hs
  constructor
  · refine ⟨A, 1, hA, one_pos, fun x => ⟨le_max_right _ _, ?_⟩⟩
    exact max_le (le_abs_self _ |>.trans (hbound x)) (by positivity)
  · refine ⟨A, 1, hA, one_pos, fun x => ⟨le_max_right _ _, ?_⟩⟩
    exact max_le (neg_le_abs _ |>.trans (hbound x)) (by positivity)

/-- `thm:jcont`: the forward and terminal measure evolutions are jointly continuous. -/
theorem Convergence.superposition_measure_joint_continuous_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    let tM : TopologicalSpace ↥icm := icmNonzeroTopology
      ∀ᵐ ω ∂P,
        (∃ F G : (ℝ × ↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2})) → ↥icm,
          (∀ q, (F q).1 = initialMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2 ∧
            (G q).1 = terminalMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2) ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 ≤ q.2}) tM
            inferInstance)) tM F ∧
          @Continuous _ _ (@instTopologicalSpaceProd ℝ (↥icm × ({q : ℝ × ℝ // q.1 ≤ q.2}))
            inferInstance (@instTopologicalSpaceProd ↥icm ({q : ℝ × ℝ // q.1 ≤ q.2}) tM
            inferInstance)) tM G) := by
  intro Ω _ P _ W hW Z hZ
  dsimp only
  filter_upwards [isRnField_superposition_withDensity_mem_icm Ω P W hW Z hZ,
    measureEvolution_gaussian_test_tendsto_strict_ae Ω P W hW Z hZ,
    measureEvolution_gaussian_test_tendsto_diagonal_ae Ω P W hW Z hZ] with ω hPres hStrict hDiag
  let tM : TopologicalSpace ↥icm := icmNonzeroTopology
  let _ : TopologicalSpace ↥icm := tM
  have : FirstCountableTopology ↥icm := firstCountableTopology_icm_subspace
  let X := ℝ × ↥icm × {q : ℝ × ℝ // q.1 ≤ q.2}
  have hMem (q : X) : initialMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2 ∈ icm ∧
      terminalMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2 ∈ icm := by
    by_cases hq : q.2.2.1.1 < q.2.2.1.2
    · simpa only [initialMeasureEvolution, terminalMeasureEvolution, dite_eq_left hq] using
        hPres q.2.1.1 q.2.1.1 q.2.1.2 q.2.1.2 q.2.2.1.1 q.2.2.1.2 q.1 hq
    · simpa only [initialMeasureEvolution, terminalMeasureEvolution, dite_eq_right hq] using
        And.intro q.2.1.2 q.2.1.2
  let F (q : X) : ↥icm := ⟨initialMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2, (hMem q).1⟩
  let G (q : X) : ↥icm := ⟨terminalMeasureEvolution (Z ω) q.1 q.2.1.1 q.2.2, (hMem q).2⟩
  have hBoth (qn : ℕ → X) (q : X) (hqn : Tendsto qn atTop (𝓝 q)) :
      Tendsto (fun n => F (qn n)) atTop (𝓝 (F q)) ∧ Tendsto (fun n => G (qn n)) atTop (𝓝 (G q)) := by
    let sn (n : ℕ) : ℝ := (qn n).2.2.1.1
    let tn (n : ℕ) : ℝ := (qn n).2.2.1.2
    let βn (n : ℕ) : ℝ := (qn n).1
    let μn (n : ℕ) : ↥icm := (qn n).2.1
    let s := q.2.2.1.1
    let t := q.2.2.1.2
    let β := q.1
    let μ := q.2.1
    have hμ : Tendsto μn atTop (𝓝 μ) :=
      (continuous_fst.comp continuous_snd : Continuous (fun p : X => p.2.1)).continuousAt.tendsto.comp hqn
    have hβ : Tendsto βn atTop (𝓝 β) :=
      (continuous_fst : Continuous (fun p : X => p.1)).continuousAt.tendsto.comp hqn
    have hst : Tendsto (fun n => (qn n).2.2.1) atTop (𝓝 q.2.2.1) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd) :
        Continuous (fun p : X => p.2.2.1)).continuousAt.tendsto.comp hqn
    have hs : Tendsto sn atTop (𝓝 s) := continuous_fst.continuousAt.tendsto.comp hst
    have ht : Tendsto tn atTop (𝓝 t) := continuous_snd.continuousAt.tendsto.comp hst
    have hq_le : s ≤ t := q.2.2.2
    have hn_le (n : ℕ) : sn n ≤ tn n := (qn n).2.2.2
    have hTest (f : ℝ → ℝ) (hf : Continuous f)
        (hfG : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) :
        Tendsto (fun n => ∫ x, f x ∂(F (qn n)).1) atTop (𝓝 (∫ x, f x ∂(F q).1)) ∧
        Tendsto (fun n => ∫ x, f x ∂(G (qn n)).1) atTop (𝓝 (∫ x, f x ∂(G q).1)) := by
      by_cases hlt : s < t
      · have hGap := ht.sub hs
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hGap.eventually_const_lt (sub_pos.mpr hlt))
        have hpos (n : ℕ) : sn (n + N) < tn (n + N) := sub_pos.mp (hN _ (Nat.le_add_left N n))
        have hshift := tendsto_add_atTop_nat N
        obtain ⟨hF, hG⟩ := hStrict s t β hlt
          (fun n => sn (n + N)) (fun n => tn (n + N)) (fun n => βn (n + N)) hpos
          (hs.comp hshift) (ht.comp hshift) (hβ.comp hshift)
          (fun n => μn (n + N)) μ (hμ.comp hshift) f hf hfG
        exact ⟨(tendsto_add_atTop_iff_nat N).mp hF, (tendsto_add_atTop_iff_nat N).mp hG⟩
      · have heq : s = t := le_antisymm hq_le (le_of_not_gt hlt)
        have ht' : Tendsto tn atTop (𝓝 s) := heq.symm ▸ ht
        have hF0 : (F q).1 = μ.1 := by dsimp [F, μ]; rw [initialMeasureEvolution, dite_eq_right hlt]
        have hG0 : (G q).1 = μ.1 := by dsimp [G, μ]; rw [terminalMeasureEvolution, dite_eq_right hlt]
        simpa only [hF0, hG0] using hDiag s β sn tn βn hn_le hs ht' hβ μn μ hμ f hf hfG
    have hGaussian (a : ℝ) (ha : 0 < a) :=
      hTest (fun x => Real.exp (-(a * x ^ 2))) (by fun_prop)
        ⟨1, a, one_pos, ha, fun x => ⟨(Real.exp_pos _).le, by rw [one_mul]⟩⟩
    have hCompact (f : ℝ → ℝ) (hf : Continuous f) (hsupp : HasCompactSupport f) :
        Tendsto (fun n => ∫ x, f x ∂(F (qn n)).1) atTop (𝓝 (∫ x, f x ∂(F q).1)) ∧
        Tendsto (fun n => ∫ x, f x ∂(G (qn n)).1) atTop (𝓝 (∫ x, f x ∂(G q).1)) := by
      obtain ⟨hPos, hNeg⟩ := gaussian_bound_pos_neg f hf hsupp
      have hP := hTest (fun x => max (f x) 0) (hf.max continuous_const) hPos
      have hN := hTest (fun x => max (-f x) 0) (hf.neg.max continuous_const) hNeg
      have he (ν : ↥icm) : (∫ x, f x ∂ν.1) =
          (∫ x, max (f x) 0 ∂ν.1) - ∫ x, max (-f x) 0 ∂ν.1 := by
        simpa only [Real.coe_toNNReal'] using
          integral_eq_integral_pos_part_sub_integral_neg_part
            (integrable_of_mem_icm_union_zero (Or.inl ν.2) hf hsupp)
      simp_rw [he]
      exact ⟨hP.1.sub hN.1, hP.2.sub hN.2⟩
    exact ⟨tendsto_icm_subspace_iff.mpr ⟨fun f hf hsupp => (hCompact f hf hsupp).1,
        fun a ha => (hGaussian a ha).1⟩,
      tendsto_icm_subspace_iff.mpr ⟨fun f hf hsupp => (hCompact f hf hsupp).2,
        fun a ha => (hGaussian a ha).2⟩⟩
  refine ⟨F, G, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact continuous_iff_seqContinuous.mpr fun qn q hqn => (hBoth qn q hqn).1
  · exact continuous_iff_seqContinuous.mpr fun qn q hqn => (hBoth qn q hqn).2

end GreensCDRP
end
