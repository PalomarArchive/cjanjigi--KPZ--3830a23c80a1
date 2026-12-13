module

public import KPZHorizon.OCY.BoundaryLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Finite boundary observations on the same witnesses, H `lem:L1conv_bd`, KH-E51. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `lem:L1conv_bd`, KH-E51: finitely many boundary profiles and observations
converge jointly on fixed OCY and Green witnesses, including empty arrays. -/
theorem ocy_boundary_tuples_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : ℝ) (hβ : 0 < β)
    (βN : ℕ+ → InverseTemperature) (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ))
    (hBmeas : ∀ N r, Measurable (B N r))
    (hB : ∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P)
    (hBind : ∀ N, iIndepFun (B N) P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZm : Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      GreensCDRP.sheGreen (Z q.2) β q.1))
    (hBm : ∀ N : ℕ+, Measurable
      (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1))
    (hL2 : ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
      (∀ N : ℕ+, Integrable (fun ω =>
        |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
          GreensCDRP.sheGreen (Z ω) β p| ^ 2) P) ∧
      Tendsto (fun N : ℕ+ => ∫ ω,
        |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
          GreensCDRP.sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0))
    (k : ℕ) (f : Fin k → Ω → ℝ → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hfpos : ∀ i ω x, 0 < f i ω x) (hfg : ∀ i, boundary_mean_growth P (f i))
    (hindN : ∀ (i : Fin k) (N : ℕ+), IndepFun (f i) (fun ω p =>
      scaledOcyKernel (fun r => B N r ω) (βN N) N p) P)
    (hindZ : ∀ i : Fin k, IndepFun (f i) (fun ω => GreensCDRP.sheGreen (Z ω) β) P)
    (t : ℝ) (ht : 0 < t) (m : ℕ) (y : Fin m → ℝ) :
    ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → Fin k → Fin m → ℝ,
    ∃ V : Ω → Fin k → Fin m → ℝ,
      (∀ N : ℕ+, AEMeasurable (U N) P) ∧
      (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => V ω i j) P) ∧
      (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin m),
        GreensCDRP.she_solution_value (Z ω) β 0 t (y j) ht (f i ω) (V ω i j)) ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N → ∀ (i : Fin k) (j : Fin m),
        scaled_ocy_boundary_value (fun r => B N r ω) (βN N) N t (y j) ht
          (f i ω) (U N ω i j)) ∧
      (∀ N : ℕ+, N₀ ≤ N →
        (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => U N ω i j) P) ∧
        Integrable (fun ω => ∑ i : Fin k, ∑ j : Fin m,
          |U N ω i j - V ω i j|) P) ∧
      Tendsto (fun N : ℕ+ => ∫ ω,
        ∑ i : Fin k, ∑ j : Fin m, |U N ω i j - V ω i j| ∂P) atTop (𝓝 0) ∧
      TendstoInDistribution U atTop V (fun _ => P) P := by
  classical
  -- Apply the scalar result coordinatewise without changing B or Z.
  have hscalar (i : Fin k) (j : Fin m) :=
    ocy_boundary_l1_tendsto P W hW β hβ βN B hBmeas hB hBind Z hZ hZm hBm hL2
      (f i) (hf i) (hfpos i) (hfg i) (hindN i) (hindZ i) t (y j) ht
  choose n u v hum hvi hsol hval hint hlim using hscalar
  -- The bottom element of ℕ+ also handles either empty coordinate set.
  let N₀ : ℕ+ := Finset.univ.sup fun ij : Fin k × Fin m => n ij.1 ij.2
  have hthreshold (i : Fin k) (j : Fin m) : n i j ≤ N₀ :=
    Finset.le_sup (f := fun ij : Fin k × Fin m => n ij.1 ij.2) (Finset.mem_univ (i, j))
  let U (N : ℕ+) (ω : Ω) (i : Fin k) (j : Fin m) := u i j N ω
  let V (ω : Ω) (i : Fin k) (j : Fin m) := v i j ω
  let E (N : ℕ+) (ω : Ω) := ∑ i : Fin k, ∑ j : Fin m, |U N ω i j - V ω i j|
  have hUm (N : ℕ+) : AEMeasurable (U N) P :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => hum i j N
  have hEi (N : ℕ+) (hN : N₀ ≤ N) : Integrable (E N) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint i j N ((hthreshold i j).trans hN)).2
  have hE0 (N : ℕ+) (ω : Ω) : 0 ≤ E N ω :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Integrate finite sums only after every coordinate is integrable.
  have heq (N : ℕ+) (hN : N₀ ≤ N) :
      (∫ ω, E N ω ∂P) = ∑ i : Fin k, ∑ j : Fin m, ∫ ω, |u i j N ω - v i j ω| ∂P := by
    rw [show E N = (fun ω => ∑ i : Fin k, ∑ j : Fin m, |u i j N ω - v i j ω|) from rfl]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      (hint i j N ((hthreshold i j).trans hN)).2)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ fun j _ => (hint i j N ((hthreshold i j).trans hN)).2
  have hEt : Tendsto (fun N => ∫ ω, E N ω ∂P) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => hlim i j
    simp only [Finset.sum_const_zero] at hs
    exact hs.congr' ((eventually_ge_atTop N₀).mono fun N hN => (heq N hN).symm)
  have hnorm (N : ℕ+) (ω : Ω) : ‖U N ω - V ω‖ ≤ E N ω := by
    apply (pi_norm_le_iff_of_nonneg (hE0 N ω)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (hE0 N ω)).mpr
    intro j
    change |U N ω i j - V ω i j| ≤ E N ω
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (U N ω i j - V ω i j))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        abs_nonneg (U N ω i j - V ω i j)) (Finset.mem_univ i))
  -- The first-moment bound gives convergence in measure for the actual arrays.
  have hmeasure : TendstoInMeasure P U atTop V := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    intro ε hε
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (g := fun N => (∫ ω, E N ω ∂P) / ε) _
      (by simpa only [zero_div] using hEt.div_const ε)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    calc
      P.real {ω | ε ≤ dist (U N ω) (V ω)} ≤ P.real {ω | ε ≤ E N ω} := by
        exact measureReal_mono (fun ω hω =>
          hω.trans (by simpa only [dist_eq_norm] using hnorm N ω)) (measure_ne_top _ _)
      _ ≤ (∫ ω, E N ω ∂P) / ε :=
        (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hE0 N)) (hEi N hN) ε)
  refine ⟨N₀, U, V, hUm, hvi, ?_, ?_, ?_, hEt,
    hmeasure.tendstoInDistribution hUm⟩
  · -- All limiting coordinate relations hold on a common finite intersection.
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hsol i j
  · -- Each scalar event already contains all indices; intersect over coordinates.
    have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hval i j
    filter_upwards [hall] with ω hω N hN i j
    exact hω i j N ((hthreshold i j).trans hN)
  · intro N hN
    exact ⟨fun i j => (hint i j N ((hthreshold i j).trans hN)).1, hEi N hN⟩

end KPZHorizon

end
