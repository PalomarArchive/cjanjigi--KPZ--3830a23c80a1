module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.Distance
import GreensCDRP.Topology.ICM.Convergence
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Distance

/-! H28: radii depend on the selected Gaussian moment and compact set (L9/L10). -/
public section
namespace GreensCDRP
open MeasureTheory

open Filter Topology in
theorem icm_gaussian_moment_bounded_near
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (μ : ↥icm)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ζ : ↥icm,
      icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δ →
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂ζ.1) <
          ENNReal.ofReal C := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
  set b : ℝ := 1 / ((m : ℝ) + 1) with hb_def
  have hb : 0 < b := by positivity
  have hIμ : 0 ≤ ∫ y, Real.exp (-(b * y ^ 2)) ∂μ.1 :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(2 : ℝ) ^ (-(m + 1 : ℤ)), (∫ y, Real.exp (-(b * y ^ 2)) ∂μ.1) + 1,
    two_zpow_neg_succ_pos m, by linarith, fun ζ hζ => ?_⟩
  have hterm := icm_gauss_term_le φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ m
  have hmin : min 1 |(∫ y, Real.exp (-(b * y ^ 2)) ∂μ.1) -
      ∫ y, Real.exp (-(b * y ^ 2)) ∂ζ.1| < 1 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc (two_zpow_neg_succ_pos m).le
    simp only [mul_one] at this
    linarith
  have habs : |(∫ y, Real.exp (-(b * y ^ 2)) ∂μ.1) -
      ∫ y, Real.exp (-(b * y ^ 2)) ∂ζ.1| < 1 := by
    rcases min_lt_iff.1 hmin with h | h
    · exact absurd h (lt_irrefl 1)
    · exact h
  have hζint : Integrable (fun y => Real.exp (-(b * y ^ 2))) ζ.1 :=
    integrable_exp_of_mem_icm_union_zero (Or.inl ζ.2) hb
  calc (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂ζ.1)
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(b * y ^ 2))) ∂ζ.1 :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (by nlinarith [sq_nonneg y]))
    _ = ENNReal.ofReal (∫ y, Real.exp (-(b * y ^ 2)) ∂ζ.1) :=
        (ofReal_integral_eq_lintegral_ofReal hζint
          (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    _ < ENNReal.ofReal ((∫ y, Real.exp (-(b * y ^ 2)) ∂μ.1) + 1) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        have := (abs_lt.1 habs).1
        linarith

open Filter Topology in
theorem cicm_uniform_on_compact_near (f : ↥cicm) (K ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ↥cicm, cicmDistance f g < δ →
      ∀ x ∈ Set.Icc (-K) K, |g.1 x - f.1 x| < ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge K
  have hw := two_zpow_neg_succ_pos m
  refine ⟨(2 : ℝ) ^ (-(m + 1 : ℤ)) * min 1 ε, mul_pos hw (lt_min one_pos hε),
    fun g hg x hx => ?_⟩
  set S := sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
    Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) with hS
  have hterm := cicm_sup_term_le f g m
  have hmin : min 1 S < min 1 ε := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hw.le
    linarith
  have hSε : S < ε := by
    by_contra hc
    push Not at hc
    exact absurd (min_le_min_left 1 hc) (not_le.2 hmin)
  have hx' : x ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpt := abs_sub_add_abs_one_div_sub_le_cicmSup f g m hx'
  rw [abs_sub_comm]
  linarith [abs_nonneg (1 / f.1 x - 1 / g.1 x)]

open Filter Topology in
theorem cicm_gaussian_moment_bounded_near (f : ↥cicm) (a : ℝ) (ha : 0 < a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ g : ↥cicm, cicmDistance f g < δ →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2)) * g.1 y)) <
        ENNReal.ofReal C := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
  set b : ℝ := 1 / ((m : ℝ) + 1) with hb_def
  have hb : 0 < b := by positivity
  have hIf : 0 ≤ ∫ y, Real.exp (-(b * y ^ 2)) * f.1 y :=
    integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (f.2.2.1 y).le
  refine ⟨(2 : ℝ) ^ (-(m + 1 : ℤ)), (∫ y, Real.exp (-(b * y ^ 2)) * f.1 y) + 1,
    two_zpow_neg_succ_pos m, by linarith, fun g hg => ?_⟩
  have hterm := cicm_gauss_term_le f g m
  have hmin : min 1 |(∫ y, Real.exp (-(b * y ^ 2)) * f.1 y) -
      ∫ y, Real.exp (-(b * y ^ 2)) * g.1 y| < 1 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc (two_zpow_neg_succ_pos m).le
    simp only [mul_one] at this
    linarith
  have habs : |(∫ y, Real.exp (-(b * y ^ 2)) * f.1 y) -
      ∫ y, Real.exp (-(b * y ^ 2)) * g.1 y| < 1 := by
    rcases min_lt_iff.1 hmin with h | h
    · exact absurd h (lt_irrefl 1)
    · exact h
  calc (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2)) * g.1 y))
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(b * y ^ 2)) * g.1 y) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [sq_nonneg y]))
            (g.2.2.1 y).le)
    _ = ENNReal.ofReal (∫ y, Real.exp (-(b * y ^ 2)) * g.1 y) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_cicm g hb)
          (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (g.2.2.1 y).le)).symm
    _ < ENNReal.ofReal ((∫ y, Real.exp (-(b * y ^ 2)) * f.1 y) + 1) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        have := (abs_lt.1 habs).1
        linarith

open Filter Topology in
/-- Vague convergence with a uniform bound on a smaller Gaussian moment gives convergence of the
integrals of a continuous test with a Gaussian bound (the argument of
`tendsto_integral_exp_of_vague`, for a signed test). -/
private theorem tendsto_integral_of_gaussian_bound {μn : ℕ → Measure ℝ} {ν : Measure ℝ}
    {f : ℝ → ℝ} (hf : Continuous f) {A a b : ℝ} (hA : 0 ≤ A) (hba : b < a)
    (hfb : ∀ x, |f x| ≤ A * Real.exp (-(a * x ^ 2)))
    (hvague : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x ∂μn n) atTop (𝓝 (∫ x, ψ x ∂ν)))
    (hint : ∀ n, Integrable (fun y => Real.exp (-(b * y ^ 2))) (μn n))
    (hintν : Integrable (fun y => Real.exp (-(b * y ^ 2))) ν)
    (hbound : ∃ B, ∀ n, ∫ y, Real.exp (-(b * y ^ 2)) ∂μn n ≤ B) :
    Tendsto (fun n => ∫ y, f y ∂μn n) atTop (𝓝 (∫ y, f y ∂ν)) := by
  obtain ⟨B, hB⟩ := hbound
  have key : ∀ ρ : Measure ℝ, Integrable (fun y => Real.exp (-(b * y ^ 2))) ρ → ∀ K : ℕ,
      |∫ y, f y ∂ρ - ∫ y, f y * max 0 (min 1 ((K : ℝ) + 1 - |y|)) ∂ρ| ≤
        A * Real.exp (-((a - b) * (K : ℝ) ^ 2)) * ∫ y, Real.exp (-(b * y ^ 2)) ∂ρ := by
    intro ρ hρ K
    have hea : ∀ y : ℝ, Real.exp (-(a * y ^ 2)) ≤ Real.exp (-(b * y ^ 2)) := fun y =>
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])
    have hIf : Integrable f ρ :=
      (hρ.const_mul A).mono' hf.aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact (hfb y).trans (mul_le_mul_of_nonneg_left (hea y) hA))
    have hIψ : Integrable (fun y => f y * max 0 (min 1 ((K : ℝ) + 1 - |y|))) ρ :=
      hIf.norm.mono' (hf.mul (continuous_cutoff (K : ℝ))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one _ _))
    rw [← integral_sub hIf hIψ, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hρ.const_mul _) (ae_of_all _ fun y => ?_)
    have h1 := cutoff_le_one (K : ℝ) y
    have h0 : 0 ≤ 1 - max 0 (min 1 ((K : ℝ) + 1 - |y|)) := by linarith
    rw [Real.norm_eq_abs, ← mul_one_sub, abs_mul, abs_of_nonneg h0]
    calc |f y| * (1 - max 0 (min 1 ((K : ℝ) + 1 - |y|)))
        ≤ A * Real.exp (-(a * y ^ 2)) * (1 - max 0 (min 1 ((K : ℝ) + 1 - |y|))) :=
          mul_le_mul_of_nonneg_right (hfb y) h0
      _ = A * (Real.exp (-(a * y ^ 2)) * (1 - max 0 (min 1 ((K : ℝ) + 1 - |y|)))) := by ring
      _ ≤ A * (Real.exp (-((a - b) * (K : ℝ) ^ 2)) * Real.exp (-(b * y ^ 2))) :=
          mul_le_mul_of_nonneg_left (exp_mul_one_sub_cutoff_le hba.le (Nat.cast_nonneg K)) hA
      _ = A * Real.exp (-((a - b) * (K : ℝ) ^ 2)) * Real.exp (-(b * y ^ 2)) := by ring
  have hc : Tendsto (fun K : ℕ => A * Real.exp (-((a - b) * (K : ℝ) ^ 2))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop (sub_pos.2 hba)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))).const_mul A
    simpa using this
  refine tendsto_of_forall_approx fun ε hε => ?_
  obtain ⟨K, hK⟩ := ((tendsto_order.1 (hc.mul_const
    (max B 0 + |∫ y, Real.exp (-(b * y ^ 2)) ∂ν|))).2 ε (by simpa using hε)).exists
  have hcK : 0 ≤ A * Real.exp (-((a - b) * (K : ℝ) ^ 2)) :=
    mul_nonneg hA (Real.exp_pos _).le
  refine ⟨fun n => ∫ y, f y * max 0 (min 1 ((K : ℝ) + 1 - |y|)) ∂μn n,
    ∫ y, f y * max 0 (min 1 ((K : ℝ) + 1 - |y|)) ∂ν,
    hvague _ (hf.mul (continuous_cutoff (K : ℝ))) (hasCompactSupport_cutoff (K : ℝ)).mul_left,
    fun n => ?_, ?_⟩
  · refine (key (μn n) (hint n) K).trans (le_trans ?_ hK.le)
    refine mul_le_mul_of_nonneg_left ?_ hcK
    have := hB n
    have := le_max_left B 0
    have := abs_nonneg (∫ y, Real.exp (-(b * y ^ 2)) ∂ν)
    linarith
  · refine (key ν hintν K).trans (le_trans ?_ hK.le)
    refine mul_le_mul_of_nonneg_left ?_ hcK
    have := le_abs_self (∫ y, Real.exp (-(b * y ^ 2)) ∂ν)
    have := le_max_right B 0
    linarith

open Filter Topology in
theorem icm_gaussian_test_integral_near
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (μ : ↥icm)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ x : ℝ, |f x| ≤ A * Real.exp (-(a * x ^ 2))) :
    (∀ ζ : ↥icm, Integrable f ζ.1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ζ : ↥icm,
      icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δ →
        |(∫ x : ℝ, f x ∂ζ.1) - ∫ x : ℝ, f x ∂μ.1| < ε := by
  obtain ⟨A, a, hA, ha, hfb⟩ := hbound
  have hint : ∀ ν : Measure ℝ, ν ∈ icm ∪ {0} → Integrable f ν := fun ν hν =>
    ((integrable_exp_of_mem_icm_union_zero hν ha).const_mul A).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfb x)
  refine ⟨fun ζ => hint ζ.1 (Or.inl ζ.2), fun ε hε => ?_⟩
  by_contra hcon
  push Not at hcon
  choose ζ hζd hζε using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hd : Tendsto (fun n => icmDistanceFamily φ ⟨(ζ n).1, Or.inl (ζ n).2⟩
      ⟨μ.1, Or.inl μ.2⟩) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => icmDistanceFamily_nonneg φ _ _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [icmDistanceFamily_comm]
    exact (hζd n).le
  obtain ⟨hC, hG⟩ := icm_coord_tendsto_of_dist φ hd
  obtain ⟨hvague, hgauss⟩ := icm_tendsto_of_coord φ hC hG
  have hb : 0 < a / 2 := by positivity
  have hlim : Tendsto (fun n => ∫ x, f x ∂(ζ n).1) atTop (𝓝 (∫ x, f x ∂μ.1)) :=
    tendsto_integral_of_gaussian_bound hf hA.le (by linarith : a / 2 < a) hfb hvague
      (fun n => integrable_exp_of_mem_icm_union_zero (Or.inl (ζ n).2) hb)
      (integrable_exp_of_mem_icm_union_zero (Or.inl μ.2) hb)
      (exists_forall_le_of_cauchySeq (hgauss (a / 2) hb).cauchySeq)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  have hNN := hN N le_rfl
  rw [Real.dist_eq] at hNN
  linarith [hζε N]

end GreensCDRP
end
