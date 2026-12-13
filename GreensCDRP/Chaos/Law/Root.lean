module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.Probability.IdentDistrib

import GreensCDRP.Chaos.Law.Covariance
import GreensCDRP.WalshChaos.ChaosSumConventions
import GreensCDRP.WalshChaos.PointwiseChaosSum
import GaussianAnalysis.MultipleIntegral.Zero
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Root laws of normalized chaos sums

Normalized chaos sums have the root laws used in `lem:mombd`; the normalized zero-temperature
and diagonal values equal one.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

/-- A chaos-series relation depends on its kernels only through their values. -/
private theorem hasChaosSeriesSum_congr_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P} {β : ℝ}
    {f f' : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ} {V : Lp ℝ 2 P}
    (h : ∀ k q, f k q = f' k q) (hV : HasChaosSeriesSum P I β f V) :
    HasChaosSeriesSum P I β f' V := by
  have hf : f = f' := funext fun k => funext fun q => h k q
  exact hf ▸ hV

/-- A chaos-series relation uses the integrals of positive order only. -/
private theorem hasChaosSeriesSum_of_eq_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I I' : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P} {β : ℝ}
    {f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ} {V : Lp ℝ 2 P}
    (hII : ∀ k, 1 ≤ k → I' k = I k) (hV : HasChaosSeriesSum P I' β f V) :
    HasChaosSeriesSum P I β f V := by
  obtain ⟨g, hg, hlim⟩ := hV
  refine ⟨g, hg, Filter.Tendsto.congr (fun N => Finset.sum_congr rfl fun k hk => ?_) hlim⟩
  rw [hII k (Finset.mem_Icc.1 hk).1]

/-- A normalized chaos sum at strict endpoints exists for a family characterized at positive
orders; the order-zero integral is supplied by the constant rule. -/
private theorem exists_normalized_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (s y t x β : ℝ) (hst : s < t) :
    ∃ V : Lp ℝ 2 P,
      HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V := by
  have := hW.2.1.isProbabilityMeasure
  obtain ⟨I0, hI0⟩ :=
    GaussianAnalysis.exists_isOffDiagonalMultipleWienerIntegral_zero
      (volume : Measure (ℝ × ℝ)) P W
  let I' : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P :=
    fun k => match k with
      | 0 => I0
      | m + 1 => I (m + 1)
  have hI' : ∀ k, IsMultipleWienerIntegral P W k (I' k) := by
    intro k
    cases k with
    | zero => exact hI0
    | succ m => exact hI (m + 1) (Nat.succ_pos m)
  have hII : ∀ k, 1 ≤ k → I' k = I k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m => rfl
  obtain ⟨V, -, hV, -⟩ :=
    exists_pointwise_normalized_chaos_noise_version P W hW I' hI' s y t x β hst
  exact ⟨V, hasChaosSeriesSum_of_eq_pos hII hV⟩

/-- Joint root law of a vector of normalized sums at common strict endpoints. -/
private theorem root_vector_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (n : ℕ) (s y t x : ℝ) (β : Fin n → ℝ) (V V₀ : Fin n → Lp ℝ 2 P)
    (hW : IsWhiteNoise P W)
    (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (hst : s < t)
    (hV : ∀ j, HasChaosSeriesSum P I (β j)
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V j))
    (hV₀ : ∀ j, HasChaosSeriesSum P I (β j)
      (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0) (V₀ j)) :
    IdentDistrib (fun ω j => 1 + (V j : Ω → ℝ) ω)
      (fun ω j => 1 + (V₀ j : Ω → ℝ) ω) P P := by
  have hts : 0 < t - s := sub_pos.2 hst
  choose Vm hVm using fun j => exists_normalized_sum P W hW I hI 0 0 (t - s) (x - y) (β j) hts
  have hA := (normalized_chaos_shift_joint_identDistrib P W I n (fun _ => s) (fun _ => y)
    (fun _ => t) (fun _ => x) β (-s) (-y) V Vm hW hI (fun _ => hst) hV
    (fun j => hasChaosSeriesSum_congr_kernel (fun k q => by
      rw [show s + -s = 0 by ring, show y + -y = 0 by ring, show t + -s = t - s by ring,
        show x + -y = x - y by ring]) (hVm j))).1
  have hν : (x - y) + -(x - y) / (t - s) * ((t - s) - 0) = 0 := by
    rw [sub_zero, div_mul_cancel₀ _ hts.ne']
    ring
  have hB := (normalized_chaos_shear_joint_identDistrib P W I n (fun _ => 0) (fun _ => 0)
    (fun _ => t - s) (fun _ => x - y) β 0 (-(x - y) / (t - s)) Vm V₀ hW hI (fun _ => hts)
    hVm (fun j => hasChaosSeriesSum_congr_kernel (fun k q => by
      rw [hν, show (0 : ℝ) + -(x - y) / (t - s) * (0 - 0) = 0 by ring, sub_zero, sub_zero])
      (hV₀ j))).1
  exact hA.symm.trans hB.symm

/-- A normalized chaos sum has the law of the corresponding root sum. Source: `lem:mombd`. -/
theorem normalized_chaos_root_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (s y t x β : ℝ) (V V₀ : Lp ℝ 2 P)
    (hW : IsWhiteNoise P W)
    (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (hst : s < t)
    (hV : HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V)
    (hV₀ : HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0) V₀) :
    IdentDistrib (fun ω => 1 + (V : Ω → ℝ) ω)
      (fun ω => 1 + (V₀ : Ω → ℝ) ω) P P :=
  (root_vector_identDistrib P W I 1 s y t x (fun _ => β) (fun _ => V) (fun _ => V₀) hW hI hst
    (fun _ => hV) (fun _ => hV₀)).comp (measurable_pi_apply (0 : Fin 1))

/-- The difference of two chaos sums has the law of the corresponding root difference
(`lem:mombd`). -/
theorem normalized_chaos_pair_root_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (s y t x : ℝ) (β : Fin 2 → ℝ) (V V₀ : Fin 2 → Lp ℝ 2 P)
    (hW : IsWhiteNoise P W)
    (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (hst : s < t)
    (hV : ∀ j, HasChaosSeriesSum P I (β j)
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V j))
    (hV₀ : ∀ j, HasChaosSeriesSum P I (β j)
      (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0) (V₀ j)) :
    IdentDistrib (fun ω j => 1 + (V j : Ω → ℝ) ω)
      (fun ω j => 1 + (V₀ j : Ω → ℝ) ω) P P ∧
    IdentDistrib (fun ω => (V 0 : Ω → ℝ) ω - (V 1 : Ω → ℝ) ω)
      (fun ω => (V₀ 0 : Ω → ℝ) ω - (V₀ 1 : Ω → ℝ) ω) P P := by
  have h := root_vector_identDistrib P W I 2 s y t x β V V₀ hW hI hst hV hV₀
  refine ⟨h, ?_⟩
  have hd := h.comp ((measurable_pi_apply (0 : Fin 2)).sub (measurable_pi_apply (1 : Fin 2)))
  have e1 : (fun ω => (V 0 : Ω → ℝ) ω - (V 1 : Ω → ℝ) ω) =
      (fun v : Fin 2 → ℝ => v 0 - v 1) ∘ (fun ω j => 1 + (V j : Ω → ℝ) ω) := by
    funext ω
    simp only [Function.comp_apply]
    ring
  have e2 : (fun ω => (V₀ 0 : Ω → ℝ) ω - (V₀ 1 : Ω → ℝ) ω) =
      (fun v : Fin 2 → ℝ => v 0 - v 1) ∘ (fun ω j => 1 + (V₀ j : Ω → ℝ) ω) := by
    funext ω
    simp only [Function.comp_apply]
    ring
  rw [e1, e2]
  exact hd

/-- A nonzero-temperature normalized sum has the law of a unit-temperature root sum at
the scaled duration (`lem:mombd`). -/
theorem normalized_chaos_temperature_root_identDistrib {Ω : Type*}
    [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (s y t x β : ℝ) (V V₁ : Lp ℝ 2 P)
    (hW : IsWhiteNoise P W)
    (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (hst : s < t) (hβ : β ≠ 0)
    (hV : HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V)
    (hV₁ : HasChaosSeriesSum P I 1
      (fun k q => rhoK k 0 0 (β ^ 4 * (t - s)) 0 q /
        heat (β ^ 4 * (t - s)) 0) V₁) :
    IdentDistrib (fun ω => 1 + (V : Ω → ℝ) ω)
      (fun ω => 1 + (V₁ : Ω → ℝ) ω) P P := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hl : 0 < β ^ 2 := pow_pos (abs_pos.2 hβ) 2 |>.trans_eq (sq_abs β)
  have h4 : 0 < β ^ 4 * (t - s) := mul_pos (by positivity) hts
  -- the root sum at duration `t - s`
  obtain ⟨V₀, hV₀⟩ := exists_normalized_sum P W hW I hI 0 0 (t - s) 0 β hts
  have hroot := normalized_chaos_root_identDistrib P W I s y t x β V V₀ hW hI hst hV
    (hasChaosSeriesSum_congr_kernel (fun k q => by rw [sub_zero, sub_zero]) hV₀)
  -- the kernel at duration `β ^ 4 (t - s)` in the form produced by parabolic scaling
  have hker : ∀ (k : ℕ) (q : Fin k → ℝ × ℝ),
      rhoK k 0 0 (β ^ 4 * (t - s)) 0 q / heat (β ^ 4 * (t - s)) 0 =
        rhoK k ((β ^ 2) ^ 2 * 0) (β ^ 2 * 0) ((β ^ 2) ^ 2 * (t - s)) (β ^ 2 * 0) q /
          heat ((β ^ 2) ^ 2 * (t - s) - (β ^ 2) ^ 2 * 0) (β ^ 2 * 0 - β ^ 2 * 0) := by
    intro k q
    rw [show (β ^ 2) ^ 2 = β ^ 4 by ring]
    simp only [mul_zero, sub_zero, sub_self]
  have hsq : Real.sqrt (β ^ 2) = |β| := Real.sqrt_sq_eq_abs β
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · -- negative temperature: dilation by `β ^ 2` gives temperature `-1`, then negation
    obtain ⟨Vm, hVm⟩ := exists_normalized_sum P W hW I hI 0 0 (β ^ 4 * (t - s)) 0 (-1) h4
    have hsign : β / Real.sqrt (β ^ 2) = -1 := by
      rw [hsq, abs_of_neg hneg, div_neg, div_self hβ]
    have hdil := (normalized_chaos_parabolic_joint_identDistrib P W I 1 (fun _ => 0)
      (fun _ => 0) (fun _ => t - s) (fun _ => 0) (fun _ => β) (β ^ 2) (fun _ => V₀)
      (fun _ => Vm) hW hI (fun _ => hts) hl (fun _ => hV₀) (fun _ => by
        rw [hsign]
        exact hasChaosSeriesSum_congr_kernel (fun k q => by
          rw [← hker k q, sub_zero, sub_zero]) hVm)).1.comp (measurable_pi_apply (0 : Fin 1))
    have hneg' := (normalized_chaos_negation_joint_identDistrib P W I 1 (fun _ => 0)
      (fun _ => 0) (fun _ => β ^ 4 * (t - s)) (fun _ => 0) (fun _ => 1) (fun _ => V₁)
      (fun _ => Vm) hW hI (fun _ => h4)
      (fun _ => hasChaosSeriesSum_congr_kernel (fun k q => by rw [sub_zero, sub_zero]) hV₁)
      (fun _ => hVm)).1.comp (measurable_pi_apply (0 : Fin 1))
    exact hroot.trans (hdil.symm.trans hneg')
  · -- positive temperature: dilation by `β ^ 2` gives temperature `1`
    have hsign : β / Real.sqrt (β ^ 2) = 1 := by
      rw [hsq, abs_of_pos hpos, div_self hβ]
    have hdil := (normalized_chaos_parabolic_joint_identDistrib P W I 1 (fun _ => 0)
      (fun _ => 0) (fun _ => t - s) (fun _ => 0) (fun _ => β) (β ^ 2) (fun _ => V₀)
      (fun _ => V₁) hW hI (fun _ => hts) hl (fun _ => hV₀) (fun _ => by
        rw [hsign]
        exact hasChaosSeriesSum_congr_kernel hker hV₁)).1.comp
      (measurable_pi_apply (0 : Fin 1))
    exact hroot.trans hdil.symm

/-- At zero temperature, a chaos-series sum vanishes almost surely. Source: `lem:mombd`. -/
theorem chaosSeriesSum_zero_temperature {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P)
    (hV : HasChaosSeriesSum P I 0 f V) :
    V = 0 ∧ (fun ω => 1 + (V : Ω → ℝ) ω) =ᵐ[P] (fun _ => 1) := by
  have h0 := chaosSeriesSum_eq_zero_of_beta_eq_zero P I f V hV
  refine ⟨h0, ?_⟩
  rw [h0]
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  simp only [hω, Pi.zero_apply, add_zero]

/-- At duration zero, the normalized chaos sum equals one almost surely. Source: `lem:mombd`. -/
theorem normalized_chaos_diagonal_ae_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (t y x β : ℝ) (V : Lp ℝ 2 P)
    (hV : HasChaosSeriesSum P I β
      (fun k q => rhoK k t y t x q / heat (t - t) (x - y)) V) :
    V = 0 ∧ (fun ω => 1 + (V : Ω → ℝ) ω) =ᵐ[P] (fun _ => 1) := by
  have h0 := hasChaosSeriesSum_unique P I β
    (fun k q => rhoK k t y t x q / heat (t - t) (x - y)) V 0 hV
    (hasChaosSeriesSum_normalized_diagonal P I t y x β)
  refine ⟨h0, ?_⟩
  rw [h0]
  filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
  simp only [hω, Pi.zero_apply, add_zero]

end GreensCDRP

end
