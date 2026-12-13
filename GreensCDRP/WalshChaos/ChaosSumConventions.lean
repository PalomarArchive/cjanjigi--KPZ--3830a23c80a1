module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.RhoK

/-!
# Run 057 item CS: conventions for chaos series sums

The chaos sum is `0` at `β = 0`, zero kernels have sum `0`, the normalized kernels on the diagonal
have sum `0`, and a chaos sum, when it exists, is unique.

Origin: Run 054 (R2, conventions C1 to C3); intake audit F (Run 057), which added uniqueness.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- The frozen series excludes order zero, so beta zero has sum zero. -/
theorem chaosSeriesSum_eq_zero_of_beta_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V : Lp ℝ 2 P)
    (hV : HasChaosSeriesSum P I 0 f V) : V = 0 := by
  obtain ⟨g, _, hg⟩ := hV
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (0 : ℝ) ^ k • I k (g k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk).1
    simp [zero_pow (Nat.ne_of_gt hkpos)]
  simp only [hsum] at hg
  exact tendsto_nhds_unique hg tendsto_const_nhds

/-- Every beta admits the canonical zero series when every positive-order kernel is zero. -/
theorem hasChaosSeriesSum_zero_kernels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) : HasChaosSeriesSum P I β (fun _ _ => 0) 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro k _
    exact Lp.coeFn_zero ℝ 2 volume
  · simpa only [map_zero, smul_zero, Finset.sum_const_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 P)) atTop (𝓝 0))

/-- The diagonal convention can be supplied without a continuous field. -/
theorem hasChaosSeriesSum_normalized_diagonal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (t y x β : ℝ) :
    HasChaosSeriesSum P I β (fun k q => rhoK k t y t x q / heat (t - t) (x - y)) 0 := by
  have hheat : heat (t - t) (x - y) = 0 := by
    delta heat
    simp only [sub_self, mul_zero, Real.sqrt_zero, inv_zero, zero_mul]
  simpa only [hheat, div_zero] using hasChaosSeriesSum_zero_kernels P I β

/-- The sum of a chaos series is unique: the classes of the kernels of positive order are
determined, hence so are the partial sums and their limit. -/
theorem hasChaosSeriesSum_unique {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (β : ℝ) (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ) (V V' : Lp ℝ 2 P)
    (hV : HasChaosSeriesSum P I β f V) (hV' : HasChaosSeriesSum P I β f V') : V = V' := by
  obtain ⟨g, hg, hlim⟩ := hV
  obtain ⟨g', hg', hlim'⟩ := hV'
  have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) =
      ∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g' k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Lp.ext ((hg k hk1).trans (hg' k hk1).symm)]
  simp only [hsum] at hlim
  exact tendsto_nhds_unique hlim hlim'

end GreensCDRP

end
