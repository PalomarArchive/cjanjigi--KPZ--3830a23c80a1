module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.GaussianAdapters.HeatKernel

/-!
# Constant multiplication of a chaos sum

Multiplying every kernel in `eq:SHEchaos` by a constant `c` multiplies the sum by `c`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- Constant multiplication commutes with the chaos sum in `eq:SHEchaos`. -/
theorem hasChaosSeriesSum_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β c : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P)
    (hV : HasChaosSeriesSum P I β f V) :
    HasChaosSeriesSum P I β (fun k q => c * f k q) (c • V) := by
  obtain ⟨g, hg, hlim⟩ := hV
  refine ⟨fun k => c • g k, fun k hk => ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c (g k), hg k hk] with q hq hq'
    rw [hq, Pi.smul_apply, smul_eq_mul, hq']
  · have heq : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (c • g k)) =
        (fun n : ℕ => c • ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) := by
      funext n
      simp only [map_smul, Finset.smul_sum, smul_comm (β ^ _) c]
    rw [heq]
    exact hlim.const_smul c

end GreensCDRP

end
