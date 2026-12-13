module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.Topology.UniformSpace.UniformConvergence
import GreensCDRP.GaussianAdapters.HeatKernel
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic
import GaussianAnalysis.HeatKernel.VarianceGapBound

/-!
# Kernel estimates for the two-measure superposition

At positive time gaps the Green kernel varies locally uniformly with the times and temperature.
A fixed lower time-gap bound controls the Gaussian prefactor. The contribution of the normalized
field to the weight on an escaping spatial pair follows from `cor:growth`(iii) with D5.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped ENNReal

private theorem continuous_uncurry_heat_mul_rnField (z : NormalizedGreenFunction) :
    Continuous (fun q : (({st : ℝ × ℝ // st.1 < st.2} × ℝ) × (ℝ × ℝ)) =>
      heat (q.1.1.1.2 - q.1.1.1.1) (q.2.1 - q.2.2) *
        z (⟨(q.1.1.1.1, q.2.2, q.1.1.1.2, q.2.1), q.1.1.2.le⟩, q.1.2)) := by
  have heq (q : (({st : ℝ × ℝ // st.1 < st.2} × ℝ) × (ℝ × ℝ))) :
      heat (q.1.1.1.2 - q.1.1.1.1) (q.2.1 - q.2.2) =
        (Real.sqrt (2 * Real.pi * (q.1.1.1.2 - q.1.1.1.1)))⁻¹ *
          Real.exp (-((q.2.1 - q.2.2) ^ 2) / (2 * (q.1.1.1.2 - q.1.1.1.1))) :=
    HeatKernel.heat_eq_of_pos (sub_pos.mpr q.1.1.2) _
  simp only [heq]
  refine Continuous.mul ?_ (z.continuous.comp ?_)
  · refine Continuous.mul (Continuous.inv₀ ?_ ?_) ?_
    · fun_prop
    · intro q
      exact (Real.sqrt_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (sub_pos.mpr q.1.1.2))).ne'
    · refine Real.continuous_exp.comp (Continuous.div ?_ ?_ ?_)
      · fun_prop
      · fun_prop
      · intro q
        exact mul_ne_zero (by norm_num) (sub_pos.mpr q.1.1.2).ne'
  · exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)

/-- `thm:rnreg` (vi): at strictly ordered times the Green kernel is continuous in both endpoints. -/
theorem continuous_heat_mul_rnField_space (z : NormalizedGreenFunction) (s t β : ℝ) (h : s < t) :
    Continuous (fun p : ℝ × ℝ => heat (t - s) (p.1 - p.2) *
      z (⟨(s, p.2, t, p.1), h.le⟩, β)) := by
  -- Keep the expanded export for callers that simplify constant normalized fields.
  change Continuous (fun p : ℝ × ℝ => greenFunction z β s p.2 t p.1 h)
  let q : {st : ℝ × ℝ // st.1 < st.2} × ℝ := (⟨(s, t), h⟩, β)
  have hc : Continuous (fun p : ℝ × ℝ => (q, p)) := continuous_const.prodMk continuous_id
  exact (continuous_uncurry_heat_mul_rnField z).comp hc

/-- `thm:rnreg` (vi): convergence of strict time and temperature parameters is uniform on compact endpoint sets. -/
theorem tendstoUniformlyOn_heat_mul_rnField (z : NormalizedGreenFunction) (s t β : ℝ) (h : s < t)
    (sn tn βn : ℕ → ℝ) (hn : ∀ n, sn n < tn n)
    (hs : Tendsto sn atTop (𝓝 s)) (ht : Tendsto tn atTop (𝓝 t))
    (hβ : Tendsto βn atTop (𝓝 β)) (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => greenFunction z (βn n) (sn n) p.2 (tn n) p.1 (hn n))
      (fun p => greenFunction z β s p.2 t p.1 h)
      atTop K := by
  let G : C((({st : ℝ × ℝ // st.1 < st.2} × ℝ) × (ℝ × ℝ)), ℝ) :=
    ⟨_, continuous_uncurry_heat_mul_rnField z⟩
  let q : {st : ℝ × ℝ // st.1 < st.2} × ℝ := (⟨(s, t), h⟩, β)
  let qn (n : ℕ) : {st : ℝ × ℝ // st.1 < st.2} × ℝ := (⟨(sn n, tn n), hn n⟩, βn n)
  have hq : Tendsto qn atTop (𝓝 q) := (tendsto_subtype_rng.mpr (hs.prodMk_nhds ht)).prodMk_nhds hβ
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (G.curry.continuous.continuousAt.tendsto.comp hq) K hK

/-- `thm:jcont`: a positive lower time gap controls the Gaussian kernel prefactor. -/
theorem heat_le_gaussian_weight_of_gap {d τ a : ℝ} (hd : 0 < d) (hdτ : d ≤ τ)
    (ha : a ≤ 1 / (2 * τ)) (ξ : ℝ) :
    heat τ ξ ≤ (Real.sqrt (2 * Real.pi * d))⁻¹ * Real.exp (-(a * ξ ^ 2)) := by
  simpa only [HeatKernel.heat_eq_of_pos (hd.trans_le hdτ) _,
    ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_mk, sub_zero] using
      GaussianAnalysis.gaussianPDFReal_le_of_variance_gap hd hdτ ha 0 ξ

/-- `cor:growth` (iii): the normalized field is small relative to the quartic weight outside a large box. -/
theorem rnField_abs_le_small_poly_outside_box (z : NormalizedGreenFunction) (T B : ℝ)
    (hg : Tendsto (fun K : ℝ => ENNReal.ofReal (K ^ (-4 : ℝ)) *
      (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)|)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ s y t x β : ℝ, ∀ h : s ≤ t,
      s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T → β ∈ Set.Icc (-B) B →
      M ≤ max |x| |y| →
      |normalizedGreen z β s y t x h| ≤
        ε * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (hg.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨M, hM, ?_⟩
  intro s y t x β h hs ht hβ hlarge
  let K := max |x| |y|
  have hK : 0 < K := hM.trans_le hlarge
  have hpt : ((s, y, t, x), β) ∈ timeSpaceBox T K ×ˢ Set.Icc (-B) B :=
    ⟨⟨h, hs, ht, abs_le.mp (le_max_right _ _), abs_le.mp (le_max_left _ _)⟩, hβ⟩
  let q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) := ⟨_, hpt⟩
  obtain hl := hM₀ K ((le_max_left _ _).trans hlarge)
  have hkneg := Real.rpow_pos_of_pos hK (-4 : ℝ)
  have hp : ENNReal.ofReal (K ^ (-4 : ℝ) * |normalizedGreen z β s y t x h|) <
      ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul hkneg.le]
    exact lt_of_le_of_lt (mul_le_mul_right (le_iSup (fun q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) =>
      ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)|) q) _) hl
  have hreal := (ENNReal.ofReal_lt_ofReal_iff hε).mp hp
  rw [Real.rpow_neg hK.le] at hreal
  have hx := mul_lt_mul_of_pos_left hreal (Real.rpow_pos_of_pos hK 4)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hK 4).ne', one_mul, mul_comm _ ε] at hx
  apply hx.le.trans
  apply mul_le_mul_of_nonneg_left _ hε.le
  dsimp only [K]
  rcases max_cases |x| |y| with ⟨he, -⟩ | ⟨he, -⟩
  · rw [he]
    linarith [Real.rpow_nonneg (abs_nonneg y) (4 : ℝ)]
  · rw [he]
    linarith [Real.rpow_nonneg (abs_nonneg x) (4 : ℝ)]

end GreensCDRP
end
