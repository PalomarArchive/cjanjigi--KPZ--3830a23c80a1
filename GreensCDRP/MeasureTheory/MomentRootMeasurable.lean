module

public import GreensCDRP.MeasureTheory.MomentKernelFibers
public import GreensCDRP.MeasureTheory.MomentLowerSemicontinuous
public import GreensCDRP.Analysis.MomentKernelNorm
public import GreensCDRP.WalshChaos.ChaosSumConventions
public import GreensCDRP.Analysis.HeatMeasurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Run 071 item mom_M4c: measurability of the normalized root moments

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 074 intake audit IMb
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

/-- The root normalized kernels are jointly measurable in time and the space-time points. -/
private theorem measurable_root_kernel_calib (k : ℕ) :
    Measurable fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) =>
      rhoK k 0 0 x.1 0 x.2 / heat x.1 0 := by
  have hT : Measurable fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) => ((x.1 : ℝ), (0 : ℝ)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_const
  have hq : ∀ j : Fin (k + 2), Measurable (fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) =>
      (Fin.cons (α := fun _ => ℝ × ℝ) ((0 : ℝ), (0 : ℝ))
        (Fin.snoc (α := fun _ => ℝ × ℝ) x.2 ((x.1 : ℝ), (0 : ℝ)))) j) := by
    intro j
    induction j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using
        (measurable_const : Measurable
          (fun _ : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) => ((0 : ℝ), (0 : ℝ))))
    | succ j =>
      simp only [Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hT
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_snd
  have hrho : Measurable fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) =>
      rhoK k 0 0 x.1 0 x.2 := by
    delta rhoK
    apply Finset.measurable_prod
    intro i _
    exact measurable_heat.comp (f := fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) =>
      (((Fin.cons (α := fun _ => ℝ × ℝ) ((0 : ℝ), (0 : ℝ))
          (Fin.snoc (α := fun _ => ℝ × ℝ) x.2 ((x.1 : ℝ), (0 : ℝ)))) i.succ).1 -
        ((Fin.cons (α := fun _ => ℝ × ℝ) ((0 : ℝ), (0 : ℝ))
          (Fin.snoc (α := fun _ => ℝ × ℝ) x.2 ((x.1 : ℝ), (0 : ℝ)))) i.castSucc).1,
      ((Fin.cons (α := fun _ => ℝ × ℝ) ((0 : ℝ), (0 : ℝ))
          (Fin.snoc (α := fun _ => ℝ × ℝ) x.2 ((x.1 : ℝ), (0 : ℝ)))) i.succ).2 -
        ((Fin.cons (α := fun _ => ℝ × ℝ) ((0 : ℝ), (0 : ℝ))
          (Fin.snoc (α := fun _ => ℝ × ℝ) x.2 ((x.1 : ℝ), (0 : ℝ)))) i.castSucc).2))
      (((hq i.succ).fst.sub (hq i.castSucc).fst).prodMk
        ((hq i.succ).snd.sub (hq i.castSucc).snd))
  exact hrho.div (measurable_heat.comp (f := fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) =>
    ((x.1 : ℝ), (0 : ℝ))) hT)

/-- Every root normalized kernel is square integrable, including at duration zero. -/
private theorem memLp_root_kernel_calib (k : ℕ) (r : Set.Ici (0 : ℝ)) :
    MemLp (fun q : Fin k → ℝ × ℝ => rhoK k 0 0 r 0 q / heat r 0) 2 volume := by
  have hr0 : (0 : ℝ) ≤ r := r.2
  rcases hr0.eq_or_lt with h0 | hpos
  · have hheat : heat (r : ℝ) 0 = 0 := by
      rw [← h0]
      delta heat
      simp only [mul_zero, Real.sqrt_zero, inv_zero, zero_mul]
    simp only [hheat, div_zero]
    exact MemLp.zero
  · simpa only [sub_zero] using (memLp_eLpNorm_normalized_rhoK k 0 0 r 0 hpos).1

/-- Root chaos sums are measurable as L2 classes, including at duration zero. -/
theorem stronglyMeasurable_normalized_root_chaos_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (V : Set.Ici (0 : ℝ) → Lp ℝ 2 P) (hV : ∀ r : Set.Ici (0 : ℝ), HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V r)) :
    StronglyMeasurable V := by
  have hK : ∀ k : ℕ, StronglyMeasurable fun r : Set.Ici (0 : ℝ) =>
      (memLp_root_kernel_calib k r).toLp (fun q => rhoK k 0 0 r 0 q / heat r 0) := by
    intro k
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    exact stronglyMeasurable_toLp_fibers (volume : Measure (Fin k → ℝ × ℝ))
      (fun x : Set.Ici (0 : ℝ) × (Fin k → ℝ × ℝ) => rhoK k 0 0 x.1 0 x.2 / heat x.1 0)
      (measurable_root_kernel_calib k) (fun r => memLp_root_kernel_calib k r)
  have hS : ∀ n : ℕ, StronglyMeasurable fun r : Set.Ici (0 : ℝ) =>
      ∑ k ∈ Finset.Icc 1 n, β ^ k • I k
        ((memLp_root_kernel_calib k r).toLp (fun q => rhoK k 0 0 r 0 q / heat r 0)) :=
    fun n => Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      ((I k).continuous.comp_stronglyMeasurable (hK k)).const_smul (β ^ k)
  refine stronglyMeasurable_of_tendsto Filter.atTop hS (tendsto_pi_nhds.mpr fun r => ?_)
  obtain ⟨g, hg, hlim⟩ := hV r
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) =
      ∑ k ∈ Finset.Icc 1 n, β ^ k • I k
        ((memLp_root_kernel_calib k r).toLp (fun q => rhoK k 0 0 r 0 q / heat r 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Lp.ext ((hg k (Finset.mem_Icc.mp hk).1).trans
      (memLp_root_kernel_calib k r).coeFn_toLp.symm)]
  simpa only [hsum] using hlim

/-- Time moments and the real square seminorm are measurable before continuity is proved. -/
theorem measurable_normalized_root_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β p : ℝ) (hp : 0 < p) (V : Set.Ici (0 : ℝ) → Lp ℝ 2 P)
    (hV : ∀ r : Set.Ici (0 : ℝ), HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V r)) :
    Measurable (fun r => ∫⁻ ω, ENNReal.ofReal |1 + V r ω| ^ p ∂P) ∧
    Measurable (fun r => (eLpNorm (fun ω => 1 + V r ω)
      (ENNReal.ofReal p) P).toReal ^ 2) := by
  have hSM := stronglyMeasurable_normalized_root_chaos_sum P I β V hV
  borelize ↥(Lp ℝ 2 P)
  have h1 : Measurable (fun r => ∫⁻ ω, ENNReal.ofReal |1 + V r ω| ^ p ∂P) :=
    (lowerSemicontinuous_lintegral_abs_const_add_rpow_L2 P 1 p).1.measurable.comp
      hSM.measurable
  refine ⟨h1, ?_⟩
  have heq : (fun r => (eLpNorm (fun ω => 1 + V r ω) (ENNReal.ofReal p) P).toReal ^ 2) =
      fun r => (((∫⁻ ω, ENNReal.ofReal |1 + V r ω| ^ p ∂P) ^ (1 / p)).toReal) ^ 2 := by
    funext r
    have hsm : AEStronglyMeasurable (fun ω => 1 + V r ω) P :=
      aestronglyMeasurable_const.add (Lp.aestronglyMeasurable (V r))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hp.le]
    simp only [Real.enorm_eq_ofReal_abs]
  rw [heq]
  exact ((h1.pow_const _).ennreal_toReal).pow_const 2

/-- Both temperatures use the same family of integrals; no joint representative is chosen. -/
theorem measurable_normalized_root_difference_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β₁ β₂ p : ℝ) (hp : 0 < p)
    (V₁ V₂ : Set.Ici (0 : ℝ) → Lp ℝ 2 P)
    (hV₁ : ∀ r : Set.Ici (0 : ℝ), HasChaosSeriesSum P I β₁
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V₁ r))
    (hV₂ : ∀ r : Set.Ici (0 : ℝ), HasChaosSeriesSum P I β₂
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V₂ r)) :
    Measurable (fun r => ∫⁻ ω, ENNReal.ofReal |V₁ r ω - V₂ r ω| ^ p ∂P) ∧
    Measurable (fun r => (eLpNorm (fun ω => V₁ r ω - V₂ r ω)
      (ENNReal.ofReal p) P).toReal ^ 2) := by
  have hD : StronglyMeasurable fun r => V₁ r - V₂ r :=
    (stronglyMeasurable_normalized_root_chaos_sum P I β₁ V₁ hV₁).sub
      (stronglyMeasurable_normalized_root_chaos_sum P I β₂ V₂ hV₂)
  borelize ↥(Lp ℝ 2 P)
  have heq1 : (fun r => ∫⁻ ω, ENNReal.ofReal |V₁ r ω - V₂ r ω| ^ p ∂P) =
      fun r => ∫⁻ ω, ENNReal.ofReal |0 + (V₁ r - V₂ r) ω| ^ p ∂P := by
    funext r
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (V₁ r) (V₂ r)] with ω hω
    rw [zero_add, hω, Pi.sub_apply]
  have h1 : Measurable (fun r => ∫⁻ ω, ENNReal.ofReal |V₁ r ω - V₂ r ω| ^ p ∂P) := by
    rw [heq1]
    exact (lowerSemicontinuous_lintegral_abs_const_add_rpow_L2 P 0 p).1.measurable.comp
      hD.measurable
  refine ⟨h1, ?_⟩
  have heq : (fun r => (eLpNorm (fun ω => V₁ r ω - V₂ r ω) (ENNReal.ofReal p) P).toReal ^ 2) =
      fun r => (((∫⁻ ω, ENNReal.ofReal |V₁ r ω - V₂ r ω| ^ p ∂P) ^ (1 / p)).toReal) ^ 2 := by
    funext r
    have hsm : AEStronglyMeasurable (fun ω => V₁ r ω - V₂ r ω) P :=
      (Lp.aestronglyMeasurable (V₁ r)).sub (Lp.aestronglyMeasurable (V₂ r))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hsm, ENNReal.toReal_ofReal hp.le]
    simp only [Real.enorm_eq_ofReal_abs]
  rw [heq]
  exact ((h1.pow_const _).ennreal_toReal).pow_const 2

end GreensCDRP

end
