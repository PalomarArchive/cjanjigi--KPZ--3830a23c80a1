module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import GreensCDRP.Continuity.RnGrowth
import GreensCDRP.Continuity.RnPolynomialFromGrowth
import GreensCDRP.Convergence.PartitionWeightedLimit
import GreensCDRP.InitialConditions.PartitionFinite
import Mathlib.Tactic

/-!
# Partition convergence under vague convergence

Proof of arXiv:2208.11255v3, `prop:conv`(i). The prelimit values are finite by `prop:IC`(i).
On a tail with a uniform positive gap, D5 and Prokhorov identify the weak limit of the
weighted product measures, whose total mass is the two-measure superposition.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped ENNReal

universe u

private theorem tendstoVaguely_nat_add {μn : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hμ : TendstoVaguely μn μ) (N : ℕ) :
    TendstoVaguely (fun n => μn (n + N)) μ := by
  refine ⟨hμ.1, fun n => hμ.2.1 (n + N), fun f hfc hfs => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hμ.2.2 f hfc hfs
  exact ⟨fun n => h₁ (n + N), h₂, h₃.comp (tendsto_add_atTop_nat N)⟩

/-- `prop:conv`: the partition functions converge under vague convergence and the Gaussian bound. -/
theorem Convergence.measureToMeasurePartitionFunction_tendsto_of_tendstoVaguely :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t)
        (sn tn βn : ℕ → ℝ) (hn : ∀ n, sn n < tn n)
        (μn ζn : ℕ → Measure ℝ) (μ ζ : Measure ℝ),
        Tendsto βn atTop (𝓝 β) → Tendsto sn atTop (𝓝 s) →
        Tendsto tn atTop (𝓝 t) → (∀ n, (μn n, ζn n) ∈ icmm 4) →
        (∃ a : ℝ, a < 1 / (2 * (t - s)) ∧
          (⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
            ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
              Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n) < ∞) →
        TendstoVaguely ζn ζ → TendstoVaguely μn μ →
        (∀ n, measureToMeasurePartitionFunction (Z ω) (βn n) (sn n) (tn n) (hn n)
          (μn n) (ζn n) < ∞) ∧
        measureToMeasurePartitionFunction (Z ω) β s t h μ ζ < ∞ ∧
        Tendsto (fun n => (measureToMeasurePartitionFunction (Z ω) (βn n) (sn n) (tn n) (hn n)
          (μn n) (ζn n)).toReal) atTop
          (𝓝 (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ).toReal) :=
  by
    intro Ω _ P _ W hW Z hZ
    filter_upwards [isRnField_growth_ae Ω P W hW Z hZ,
      isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ] with ω hGrowth hFinite
    intro s t β h sn tn βn hn μn ζn μ ζ hβ hs ht hmem hWeight hζ hμ
    refine ⟨fun n => (hFinite (μn n) (ζn n) (hmem n) (sn n) (tn n) (βn n) (hn n)).2, ?_⟩
    obtain ⟨a, ha, hWeight⟩ := hWeight
    let T : ℝ := |s| + |t| + 1
    let B : ℝ := |β| + 1
    let d : ℝ := (t - s) / 2
    have hT : 0 < T := by dsimp [T]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hsl : s ∈ Ioo (-T) T := by
      dsimp [T]; constructor <;> linarith [le_abs_self s, neg_le_abs s, abs_nonneg t]
    have htl : t ∈ Ioo (-T) T := by
      dsimp [T]; constructor <;> linarith [le_abs_self t, neg_le_abs t, abs_nonneg s]
    have hβl : β ∈ Ioo (-B) B := by
      dsimp [B]; constructor <;> linarith [le_abs_self β, neg_le_abs β]
    have hGap := ht.sub hs
    have hdlim : d < t - s := by dsimp [d]; linarith
    have hExpo : Tendsto (fun n => 1 / (2 * (tn n - sn n))) atTop (𝓝 (1 / (2 * (t - s)))) :=
      tendsto_const_nhds.div (hGap.const_mul 2) (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.ne'))
    have hev : ∀ᶠ n in atTop, sn n ∈ Icc (-T) T ∧ tn n ∈ Icc (-T) T ∧ βn n ∈ Icc (-B) B ∧
        d ≤ tn n - sn n ∧ a ≤ 1 / (2 * (tn n - sn n)) := by
      filter_upwards [hs.eventually (Ioo_mem_nhds hsl.1 hsl.2),
        ht.eventually (Ioo_mem_nhds htl.1 htl.2), hβ.eventually (Ioo_mem_nhds hβl.1 hβl.2),
        hGap.eventually_const_lt hdlim, hExpo.eventually_const_lt ha] with n hsn htn hβn hdn han
      exact ⟨Ioo_subset_Icc_self hsn, Ioo_subset_Icc_self htn,
        Ioo_subset_Icc_self hβn, hdn.le, han.le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
    obtain ⟨hG, hiG, -⟩ := hGrowth T B hT hB
    obtain ⟨C, hC, hPoly⟩ := exists_poly_bounds_of_box_growth (Z ω) T B hG hiG
    let D := ⨆ n : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
        Real.exp (-(a * (x - y) ^ 2))) ∂μn n ∂ζn n
    have hD : D < ∞ := hWeight
    obtain ⟨hlfin, hlim⟩ := measurePartition_tendsto_of_uniform_gap (Z ω) s t β h
      (fun n => sn (n + N)) (fun n => tn (n + N)) (fun n => βn (n + N)) (fun n => hn (n + N))
      (hs.comp (tendsto_add_atTop_nat N)) (ht.comp (tendsto_add_atTop_nat N))
      (hβ.comp (tendsto_add_atTop_nat N))
      (fun n => μn (n + N)) (fun n => ζn (n + N)) μ ζ
      (tendstoVaguely_nat_add hμ N) (tendstoVaguely_nat_add hζ N) T B d a hd
      (fun n => ⟨(hN' n).1, (hN' n).2.1, (hN' n).2.2.1⟩)
      (fun n => (hN' n).2.2.2) hG C hC
      (fun n x y => (hPoly _ y _ x _ (hn (n + N)).le
        (hN' n).1 (hN' n).2.1 (hN' n).2.2.1).2) D hD
      (fun n => le_iSup (fun k : ℕ => ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
          Real.exp (-(a * (x - y) ^ 2))) ∂μn k ∂ζn k) (n + N))
    exact ⟨hlfin, (tendsto_add_atTop_iff_nat N).mp hlim⟩

end GreensCDRP
end
