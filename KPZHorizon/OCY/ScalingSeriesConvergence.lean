module

public import KPZHorizon.OCY.ScaledChaosDifference
public import KPZHorizon.OCY.FixedOrderTransport
public import KPZHorizon.OCY.ScaledChaosUniformTails
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # L² convergence of the common OCY and Green series

H, L2diffWN and L2decomp, with KH-E28 and KH-E48.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon.ScalingConvergence

private theorem integral_sq_norm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Lp ℝ 2 P) : (∫ ω, f ω ^ 2 ∂P) = ‖f‖ ^ 2 := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using
    (real_inner_self_eq_norm_sq f)

/-- H, L2diffWN: the factorial Wiener bound transfers the deterministic
fixed-order squared-kernel limit to the chaos terms, including order zero. -/
theorem fixed_order_sq_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W k I)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hK : ∀ N : ℕ+, MemLp (scaledChaosKernel k N p) 2 volume)
    (hR : MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume) :
    (∀ N : ℕ+, Integrable (fun ω =>
      ((scaledChaosTerm P k I N p (hK N) - greenChaosTerm P k I p hR : Lp ℝ 2 P) ω) ^ 2) P) ∧
    Tendsto (fun N : ℕ+ => ∫ ω,
      ((scaledChaosTerm P k I N p (hK N) - greenChaosTerm P k I p hR : Lp ℝ 2 P) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hbound (N : ℕ+) := scaled_chaos_difference_bound_impl P W hW k I hI N p
  refine ⟨fun N => (Lp.memLp _).integrable_sq, ?_⟩
  -- KH-E28: multiply the deterministic limit by the fixed factorial.
  have hdet := (FixedOrder.scaled_chaos_kernel_l2_tendsto_impl k p).2.2.2
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun N => ?_) (by simpa only [mul_zero] using hdet.const_mul (k.factorial : ℝ))
  obtain ⟨_, _, _, _, hb⟩ := hbound N
  exact hb

/-- H, L2diffWN: the square-integral identity turns the fixed-order limit
into convergence in the L² space. -/
theorem fixed_order_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W k I)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hK : ∀ N : ℕ+, MemLp (scaledChaosKernel k N p) 2 volume)
    (hR : MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume) :
    Tendsto (fun N : ℕ+ => scaledChaosTerm P k I N p (hK N)) atTop
      (𝓝 (greenChaosTerm P k I p hR)) := by
  have hsq := (fixed_order_sq_tendsto P W hW k I hI p hK hR).2
  have hn := hsq.sqrt
  simp only [integral_sq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

/-- H, L2decomp: convergence of the finitely many coefficients and chaos
terms, together with the shared small tails, gives convergence of the full series. -/
theorem series_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β))
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hK : ∀ (k : ℕ) (N : ℕ+), MemLp (scaledChaosKernel k N p) 2 volume)
    (hR : ∀ k : ℕ,
      MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume)
    (ZN : ℕ+ → Lp ℝ 2 P) (Z : Lp ℝ 2 P)
    (hZN : ∀ N : ℕ+, HasSum (fun k =>
      ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
        scaledChaosTerm P k (I k) N p (hK k N)) (ZN N))
    (hZ : HasSum (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k)) Z) :
    Tendsto ZN atTop (𝓝 Z) := by
  let u (N : ℕ+) (k : ℕ) := ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
    scaledChaosTerm P k (I k) N p (hK k N)
  let v (k : ℕ) := β ^ k • greenChaosTerm P k (I k) p (hR k)
  -- Each fixed coefficient converges by continuity of powers and scalar multiplication.
  have hterm (k : ℕ) : Tendsto (fun N => u N k) atTop (𝓝 (v k)) :=
    (hβN.pow k).smul (fixed_order_tendsto P W hW k (I k) (hI k) p (hK k) (hR k))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_, _, htails⟩ := ScaledChaos.uniform_tails_impl P W hW I hI β hβ βN hβN p
  obtain ⟨K, N₀, htail⟩ := htails (ε / 3) (by positivity)
  -- Sum the fixed finite collection of differences before choosing the N cutoff.
  have hfinite : Tendsto (fun N : ℕ+ =>
      ∑ k ∈ Finset.range (K + 1), (u N k - v k)) atTop (𝓝 0) := by
    simpa only [sub_self, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (K + 1)) (fun k _ => (hterm k).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => v k) atTop (𝓝 (v k))))
  have hnorm : Tendsto (fun N : ℕ+ =>
      ‖∑ k ∈ Finset.range (K + 1), (u N k - v k)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hfinite.norm
  have hsmall := hnorm.eventually_lt_const (show 0 < ε / 3 by positivity)
  filter_upwards [eventually_ge_atTop N₀, hsmall] with N hN hfin
  obtain ⟨_, _, U, V, hU, hV, _, _, hUi, hVi⟩ := htail N hN
  have hUn : ‖U‖ < ε / 3 := by
    rw [integral_sq_norm] at hUi
    exact (sq_lt_sq₀ (norm_nonneg U) (by positivity)).mp hUi
  have hVn : ‖V‖ < ε / 3 := by
    rw [integral_sq_norm] at hVi
    exact (sq_lt_sq₀ (norm_nonneg V) (by positivity)).mp hVi
  -- Uniqueness of HasSum identifies the provided shifted tails with the actual series.
  have hUs : HasSum (fun j : ℕ => u N (j + (K + 1))) U := by
    simpa only [Nat.add_comm _ (K + 1)] using hU
  have hVs : HasSum (fun j : ℕ => v (j + (K + 1))) V := by
    simpa only [Nat.add_comm _ (K + 1)] using hV
  have hpre : ZN N = (∑ k ∈ Finset.range (K + 1), u N k) + U :=
    (hZN N).unique hUs.sum_range_add
  have hgreen : Z = (∑ k ∈ Finset.range (K + 1), v k) + V :=
    hZ.unique hVs.sum_range_add
  -- L2decomp: one triangle inequality for the finite difference and the two tails.
  have heq : ZN N - Z =
      (∑ k ∈ Finset.range (K + 1), (u N k - v k)) + (U - V) := by
    rw [hpre, hgreen, Finset.sum_sub_distrib]
    abel
  rw [dist_eq_norm, heq]
  calc
    _ ≤ ‖∑ k ∈ Finset.range (K + 1), (u N k - v k)‖ + (‖U‖ + ‖V‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le U V))
    _ < ε := by linarith only [hfin, hUn, hVn]

/-- H, thm:OCYtoSHE: convergence of the L² classes gives squared-integral
convergence and convergence in distribution of their actual measurable versions. -/
theorem readout_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ+ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ N, MemLp (f N) 2 P) (hg : MemLp g 2 P)
    (h : Tendsto (fun N => (hf N).toLp (f N)) atTop (𝓝 (hg.toLp g))) :
    (∀ N, Integrable (fun ω => |f N ω - g ω| ^ 2) P) ∧
    Tendsto (fun N => ∫ ω, |f N ω - g ω| ^ 2 ∂P) atTop (𝓝 0) ∧
    TendstoInDistribution f atTop g (fun _ => P) P := by
  -- The a.e. representatives preserve both integrability and the squared integral.
  have heq (N : ℕ+) :
      (∫ ω, |f N ω - g ω| ^ 2 ∂P) = ‖(hf N).toLp (f N) - hg.toLp g‖ ^ 2 := by
    rw [← integral_sq_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf N).toLp _) (hg.toLp _),
      (hf N).coeFn_toLp, hg.coeFn_toLp] with ω hsub hfω hgω
    rw [hsub, Pi.sub_apply, hfω, hgω, sq_abs]
  refine ⟨fun N => ?_, ?_, ?_⟩
  · simpa only [sq_abs, Pi.sub_apply] using ((hf N).sub hg).integrable_sq
  · simp_rw [heq]
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((h.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ+ => hg.toLp g) atTop (𝓝 (hg.toLp g)))).norm.pow 2)
  · -- L² convergence implies convergence in measure, hence in distribution.
    have hm := (tendstoInMeasure_of_tendsto_Lp h).congr
      (fun N => (hf N).coeFn_toLp) hg.coeFn_toLp
    exact hm.tendstoInDistribution (fun N => (hf N).aestronglyMeasurable.aemeasurable)

end KPZHorizon.ScalingConvergence

end
