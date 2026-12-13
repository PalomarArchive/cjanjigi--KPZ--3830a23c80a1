module

public import PathLaws.Provider.KM.OCYGibbs.ExistsUniqueTopBridgeTilt
public import PathLaws.Frozen.KM.OCYGibbs.IsStochasticallyDominated
public import PathLaws.BrownianBridgeGibbs.Association

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- `ocy-top-tilt-bridge-domination`: the normalized top-bond tilt dominates
its free bridge. This combines `existsUnique_top_bridge_tilt_provider` with
`PathLaws.integral_mul_ge_mul_integral_brownianBridgeLaw`. -/
theorem existsUnique_top_bridge_tilt_dominates_free_bridge
    (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (η : EnsemblePaths N) :
    ∃! ν : ProbabilityMeasure (SegmentPaths a b),
      is_top_bridge_tilt N a b ha hab W η (ν : Measure (SegmentPaths a b)) ∧
      PathLaws.is_stochastically_dominated
        (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b))
        (ν : Measure (SegmentPaths a b)) := by
  classical
  obtain ⟨ν, hν, hunique⟩ := existsUnique_top_bridge_tilt_provider N a b ha hab W η
  refine ⟨ν, ⟨hν, ?_⟩, fun ν' hν' => hunique ν' hν'.1⟩
  obtain ⟨ρ, hw, hm, _, hz, heq⟩ := hν
  -- Each bond is nonnegative, so its exponential weight is in (0,1].
  have hp (p : SegmentPaths a b) : 0 < ρ p := by
    rw [(hw p).2]
    exact Real.exp_pos _
  have hb (p : SegmentPaths a b) : ρ p ≤ 1 := by
    rw [(hw p).2]
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    apply integral_nonneg
    intro s
    unfold topBondPotential
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  -- Increasing the path decreases every bond, including the empty sum at N = 0.
  have hmono : Monotone ρ := by
    intro p q hpq
    rw [(hw p).2, (hw q).2]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply integral_mono (hw q).1 (hw p).1
    intro s
    unfold topBondPotential
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact Real.exp_le_exp.mpr (sub_le_sub_left (hpq s) _)
    · exact le_rfl
  -- Association and division by the positive normalizer compare each test.
  intro f hf hfb hfm
  let F : Measure (SegmentPaths a b) := freeTopBridge N a b ha hab W η
  let Z := ∫ p, ρ p ∂F
  change 0 < Z at hz
  change (ν : Measure (SegmentPaths a b)) = (ENNReal.ofReal Z)⁻¹ •
    F.withDensity (fun p => ENNReal.ofReal (ρ p)) at heq
  have hassoc := PathLaws.integral_mul_ge_mul_integral_brownianBridgeLaw
    hab (η 0 ⟨a, ha⟩) (η 0 ⟨b, ha.trans hab⟩) W hW ρ f hm hf
    (fun p q hpq => hmono hpq) (fun p q hpq => hfm hpq)
    ⟨1, fun p => (abs_of_pos (hp p)).trans_le (hb p)⟩ hfb
  have hint : (∫ p, f p ∂(ν : Measure (SegmentPaths a b))) =
      Z⁻¹ * ∫ p, ρ p * f p ∂F := by
    rw [heq, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hz.le, smul_eq_mul]
    apply congrArg (fun z : ℝ => Z⁻¹ * z)
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change (ENNReal.ofReal (ρ p)).toReal * f p = ρ p * f p
      rw [ENNReal.toReal_ofReal (hp p).le]
  have hfi : Integrable f (ν : Measure (SegmentPaths a b)) := by
    obtain ⟨c, hc⟩ := hfb
    exact (integrable_const c).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun p => (Real.norm_eq_abs (f p)).symm ▸ hc p)
  refine ⟨hassoc.2.1, hfi, ?_⟩
  calc
    (∫ p, f p ∂F) ≤ (∫ p, ρ p * f p ∂F) / Z :=
      (le_div_iff₀ hz).mpr (by simpa only [Z, F, freeTopBridge, mul_comm] using hassoc.2.2.2)
    _ = ∫ p, f p ∂(ν : Measure (SegmentPaths a b)) := by rw [hint, div_eq_inv_mul]

end PathLaws.Polymer.OCY
