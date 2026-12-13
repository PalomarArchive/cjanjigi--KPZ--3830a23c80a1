module

public import GreensCDRP.Analysis.MomentMildTail
import GreensCDRP.WalshChaos.RhoKSnoc
public import GreensCDRP.MeasureTheory.MomentNorm
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Elementary approximation of the CDRP mild integrand

The elementary approximants used by the Walsh moment estimate in `lem:xymoment`
and `lem:thmoment`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

@[expose] public section

namespace GreensCDRP

/-- `‖c Y‖²_{M,p} = |c|² ‖Y‖²_{M,p}`. -/
private lemma walshMNormSq_const_smul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ℝ≥0∞) (c : ℝ) (Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p (c • Y) = ‖c‖ₑ ^ 2 * walshMNormSq P p Y := by
  rw [walshMNormSq_congr_ae P p (c • Y) (fun z => c * (Y : Ω × (ℝ × ℝ) → ℝ) z)
    (by filter_upwards [Lp.coeFn_smul c Y] with z hz; rw [hz, Pi.smul_apply, smul_eq_mul]),
    walshMNormSq_eq, ← lintegral_const_mul' (‖c‖ₑ ^ 2) _ (ENNReal.pow_ne_top enorm_ne_top)]
  refine lintegral_congr fun q => ?_
  rw [show (fun ω => c * (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q)) =
      c • fun ω => (Y : Ω × (ℝ × ℝ) → ℝ) (ω, q) from rfl, eLpNorm_const_smul, mul_pow]

/-- `‖c Y‖_{M,p} = |c| ‖Y‖_{M,p}`. -/
private lemma walshMNormSq_const_smul_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ℝ≥0∞) (c : ℝ) (Y : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P p (c • Y) ^ (1 / 2 : ℝ) = ‖c‖ₑ * walshMNormSq P p Y ^ (1 / 2 : ℝ) := by
  rw [walshMNormSq_const_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖∑ Y_j‖_{M,p} ≤ ∑ ‖Y_j‖_{M,p}`. -/
private lemma walshMNormSq_sum_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (p : ℝ) (hp : 1 ≤ p) (n : ℕ)
    (Y : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) :
    walshMNormSq P (ENNReal.ofReal p) (∑ j ∈ Finset.range n, Y j) ^ (1 / 2 : ℝ) ≤
      ∑ j ∈ Finset.range n, walshMNormSq P (ENNReal.ofReal p) (Y j) ^ (1 / 2 : ℝ) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero]
    rw [walshMNormSq_congr_ae P _ 0 (fun _ => 0) (Lp.coeFn_zero _ _ _)]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (walshMNormSq_add_rpow_le P p hp _ _).trans (add_le_add_left ih _)

/-- Elementary Lp-coefficient approximants for the full mild integrand
(`lem:xymoment`, `lem:thmoment`). -/
theorem exists_normalized_mild_integrand_elementary_approximation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ)
    (G : (r : ℝ) → s ≤ r → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (J : walshDomain P s G →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : IsWalshIntegral P W s G J)
    (I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k)) (p y β : ℝ) (hp : 2 ≤ p)
    (V : ℝ → ℝ → Lp ℝ 2 P)
    (hV : ∀ r z, s < r → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y r z q / heat (r - s) (z - y)) (V r z))
    (t x : ℝ) (hst : s < t) :
    ∃ X : walshDomain P s G,
      (∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
        (fun ω => ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) (ω, q))
          =ᵐ[P] fun ω => (Set.Ioo s t).indicator (fun _ => (1 : ℝ)) q.1 *
            (heat (t - q.1) (x - q.2) * heat (q.1 - s) (q.2 - y) /
              heat (t - s) (x - y)) * (1 + V q.1 q.2 ω)) ∧
      β • J X = V t x ∧
      ∃ A : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
        (∀ n, A n ∈ Submodule.span ℝ
          (walshElementaryIntegrands P s G (ENNReal.ofReal p))) ∧
        Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
          (A n - (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
          atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hp1 : (1 : ℝ) ≤ p := by linarith
  obtain ⟨X, Φ, g, hg, hΦ, hX, hJX, -, -, hconv⟩ :=
    exists_normalized_mild_integrand_lp_tail P W hW s G hG J hJ I hI p y β hp V hV t x hst
      (t - s) le_rfl
  refine ⟨X, hX, hJX, ?_⟩
  -- Each terminal kernel vanishes off the chronological set.
  have hFj : ∀ j : ℕ, ∀ᵐ q ∂(volume : Measure (Fin (j + 1) → ℝ × ℝ)),
      ¬ (s < (q 0).1 ∧ StrictMono fun i => (q i).1) →
        (g (j + 1) : (Fin (j + 1) → ℝ × ℝ) → ℝ) q = 0 := by
    intro j
    filter_upwards [hg (j + 1) (Nat.le_add_left 1 j)] with q hq hnot
    rw [hq]
    have hz : rhoK (j + 1) s y t x q = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => hnot ?_) (rhoK_nonneg _ s y t x q)
      obtain ⟨-, hmono, hmem⟩ := (rhoK_pos_iff _ s y t x q).1 hpos
      exact ⟨(hmem 0).1, hmono⟩
    rw [hz, zero_div]
  -- X4b(3): elementary approximants of every chaos component.
  have happ : ∀ j : ℕ, ∃ Xn : ℕ → Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))),
      (∀ n, Xn n ∈ Submodule.span ℝ (walshElementaryIntegrands P s G (ENNReal.ofReal p))) ∧
      Tendsto (fun n => walshMNormSq P (ENNReal.ofReal p)
        (Xn n - ((Φ j : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
        atTop (𝓝 0) := fun j =>
    exists_tendsto_walshMNormSq_sub_of_ae_section_eq_multipleWienerIntegral P W hW s G hG I hI
      p hp j (g (j + 1)) (hFj j) ((Φ j : walshDomain P s G) :
        Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (hΦ j).1
  choose Xn hXn hXnc using happ
  -- Approximants of every finite head.
  have hhead : ∀ N : ℕ, Tendsto (fun m => walshMNormSq P (ENNReal.ofReal p)
      ((∑ j ∈ Finset.range (N + 1), β ^ j • Xn j m) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))) atTop (𝓝 0) := by
    intro N
    rw [← tendsto_rpow_half_zero_iff]
    have hsub : ∀ m, (∑ j ∈ Finset.range (N + 1), β ^ j • Xn j m) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
        ∑ j ∈ Finset.range (N + 1), β ^ j • (Xn j m -
          ((Φ j : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) := by
      intro m
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_sub, Finset.sum_sub_distrib]
    have hup : Tendsto (fun m => ∑ j ∈ Finset.range (N + 1), ‖β ^ j‖ₑ *
        walshMNormSq P (ENNReal.ofReal p) (Xn j m -
          ((Φ j : walshDomain P s G) : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) ^
            (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.range (N + 1)) fun j _ =>
        ENNReal.Tendsto.const_mul (a := ‖β ^ j‖ₑ)
          ((tendsto_rpow_half_zero_iff).2 (hXnc j)) (Or.inr enorm_ne_top)
      simpa only [mul_zero, Finset.sum_const_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => zero_le) fun m => ?_
    rw [hsub m]
    refine (walshMNormSq_sum_rpow_le P p hp1 (N + 1) _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => walshMNormSq_const_smul_rpow P _ _ _
  -- A diagonal choice.
  have hchoose : ∀ N : ℕ, ∃ m : ℕ, walshMNormSq P (ENNReal.ofReal p)
      ((∑ j ∈ Finset.range (N + 1), β ^ j • Xn j m) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) < (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    intro N
    have hε : (0 : ℝ≥0∞) < (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ :=
      ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
    exact ((hhead N).eventually (gt_mem_nhds hε)).exists
  choose m hm using hchoose
  refine ⟨fun N => ∑ j ∈ Finset.range (N + 1), β ^ j • Xn j (m N), fun N =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hXn j (m N)), ?_⟩
  rw [← tendsto_rpow_half_zero_iff]
  have hdiag : Tendsto (fun N => walshMNormSq P (ENNReal.ofReal p)
      ((∑ j ∈ Finset.range (N + 1), β ^ j • Xn j (m N)) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_rpow_half_zero_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ => zero_le) fun N => (hm N).le
  have htail : Tendsto (fun N => walshMNormSq P (ENNReal.ofReal p)
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_rpow_half_zero_iff]
    refine hconv.congr fun N => ?_
    rw [Submodule.coe_sub]
  have hsum := hdiag.add htail
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun N => ?_
  have hsplit : (∑ j ∈ Finset.range (N + 1), β ^ j • Xn j (m N)) -
      (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) =
      ((∑ j ∈ Finset.range (N + 1), β ^ j • Xn j (m N)) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) +
      (-1 : ℝ) • ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) -
        ((∑ j ∈ Finset.range (N + 1), β ^ j • Φ j : walshDomain P s G) :
          Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))) := by
    rw [neg_one_smul]
    abel
  rw [hsplit]
  refine (walshMNormSq_add_rpow_le P p hp1 _ _).trans (le_of_eq ?_)
  rw [walshMNormSq_const_smul_rpow]
  simp

end GreensCDRP

end
