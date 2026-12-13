module

public import KPZHorizon.OCY.ScaledChaosTransport
public import KPZHorizon.Frozen.OCY.ScalingLimit.GreenChaosTerm
public import GreensCDRP.WalshChaos.RhoKNorm
public import GreensCDRP.GaussianAdapters.Predicates
public import GreensCDRP.GaussianAdapters.PlaneSplitting
public import GaussianAnalysis.MultipleIntegral.OrderedNorm

@[expose] public section

open MeasureTheory

namespace KPZHorizon

/-- The fixed-order chaos difference obeys the factorial L² bound in H, L2diffWN, with KH-E28. -/
theorem scaled_chaos_difference_bound_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W k I)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ hK : MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume,
      Integrable (fun ω => ((scaledChaosTerm P k I N p hK -
        greenChaosTerm P k I p hR : Lp ℝ 2 P) ω) ^ 2) P ∧
      Integrable (fun z => (scaledChaosKernel k N p z -
        GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume ∧
      (∫ ω, ((scaledChaosTerm P k I N p hK -
        greenChaosTerm P k I p hR : Lp ℝ 2 P) ω) ^ 2 ∂P) ≤
        (k.factorial : ℝ) * ∫ z, (scaledChaosKernel k N p z -
          GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2 :=
by
  -- Both kernels belong to L² at every scale, including order zero.
  have hK := ScaledChaos.kernel_memLp k N p
  have hh := GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.2)
    (p.1.2.2.2 - p.1.2.1)
  have hR : MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume := by
    have hm := (GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq k
      p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2).1
    convert hm.mul_const (GreensCDRP.heat (p.1.2.2.1 - p.1.1)
      (p.1.2.2.2 - p.1.2.1)) using 1
    funext z
    exact (div_mul_cancel₀ _ hh.ne').symm
  refine ⟨hK, hR, (Lp.memLp _).integrable_sq, (hK.sub hR).integrable_sq, ?_⟩
  -- Linearity identifies the stochastic difference with the integral of the L² difference.
  let f := hK.toLp (scaledChaosKernel k N p) -
    hR.toLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
  have hout : I f = scaledChaosTerm P k I N p hK - greenChaosTerm P k I p hR := by
    exact map_sub I _ _
  have hrep : (f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume] fun z =>
      scaledChaosKernel k N p z -
        GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z := by
    filter_upwards [Lp.coeFn_sub (hK.toLp _) (hR.toLp _),
      hK.coeFn_toLp, hR.coeFn_toLp] with z hz hKz hRz
    exact hz.trans (congrArg₂ (· - ·) hKz hRz)
  -- KH-E28 requires the general factorial bound because the orderings differ.
  have hb := GaussianAnalysis.MultipleIntegral.integral_sq_le_factorial_mul_integral_sq_core
    (volume : Measure (ℝ × ℝ)) GreensCDRP.GaussianAdapters.volume_plane_splits
    P W ((GreensCDRP.GaussianAdapters.isWhiteNoise_iff P W).mp hW) k I
    ((GreensCDRP.GaussianAdapters.isMultipleWienerIntegral_iff P W k I).mp hI) f
  rw [hout] at hb
  refine hb.2.2.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hrep] with z hz
  rw [hz]

end KPZHorizon

end
