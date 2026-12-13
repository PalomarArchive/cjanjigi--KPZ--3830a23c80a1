module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.LinearAlgebra.Matrix.Block
public import PathLaws.Integration.DirichletSimplex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Pi
public import PathLaws.Frozen.KH.FlooredSimplexLimit.FlooredDensity
public import PathLaws.Frozen.KH.FlooredSimplexLimit.EndpointOffset
public import PathLaws.Frozen.KH.FlooredSimplexLimit.InteriorSimplex
public import PathLaws.Frozen.KH.FlooredSimplexLimit.LimitDensity

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PathLaws.FlooredSimplex

private theorem measurable_flooredSimplex (k : ℕ) (N : ℕ+) (m : ℤ) :
    MeasurableSet (flooredSimplex k N m) := by
  have hf (i : Fin k) : Measurable (fun v : Fin k → ℝ => ⌊(N : ℝ) * v i⌋) :=
    (measurable_const.mul (measurable_pi_apply i)).floor
  have hp : MeasurableSet {v : Fin k → ℝ | ∀ i, 0 < v i} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter
      (fun i : Fin k => measurableSet_lt (measurable_const : Measurable (fun _ : Fin k → ℝ => (0 : ℝ)))
        (measurable_pi_apply i))
  exact hp.inter (measurableSet_le (Finset.measurable_sum Finset.univ
    (fun i _ => hf i)) (measurable_const : Measurable (fun _ : Fin k → ℝ => m)))

/-- H `prelimitint`: the floored integrand is integrable, since each factor is
bounded and its support lies in a finite box. -/
theorem floored_density_integrable_impl (k : ℕ) (N : ℕ+) (m : ℤ) :
    Integrable (flooredDensity k N m) volume := by
  classical
  let F : (Fin k → ℝ) → ℝ := fun v =>
    (∏ i : Fin k, Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v i⌋ 1 : ℤ))) *
      Real.sqrt ((N : ℝ) / (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v i⌋) 1 : ℤ))
  have hf (i : Fin k) : Measurable (fun v : Fin k → ℝ => ⌊(N : ℝ) * v i⌋) :=
    (measurable_const.mul (measurable_pi_apply i)).floor
  have hF : Measurable F := by
    dsimp only [F]
    fun_prop
  have hd : flooredDensity k N m = (flooredSimplex k N m).indicator F := by
    funext v
    by_cases hv : v ∈ flooredSimplex k N m
    · simp [flooredDensity, flooredWeight, hv, F]
    · simp [flooredDensity, hv]
  have hmeas : Measurable (flooredDensity k N m) := by
    rw [hd]
    exact hF.indicator (measurable_flooredSimplex k N m)
  -- Replacing every denominator by one bounds all square-root factors.
  have hs (a : ℤ) : Real.sqrt ((N : ℝ) / (max a 1 : ℤ)) ≤ Real.sqrt (N : ℝ) := by
    apply Real.sqrt_le_sqrt
    have ha : (1 : ℝ) ≤ (max a 1 : ℤ) := by exact_mod_cast le_max_right a 1
    exact div_le_self (by positivity) ha
  have hbound (v : Fin k → ℝ) : ‖flooredDensity k N m v‖ ≤ Real.sqrt (N : ℝ) ^ (k + 1) := by
    rw [hd]
    by_cases hv : v ∈ flooredSimplex k N m
    · rw [Set.indicator_of_mem hv]
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), pow_succ]
      apply mul_le_mul
      · simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => Real.sqrt_nonneg _)
          (fun i _ => hs ⌊(N : ℝ) * v i⌋)
      · exact hs _
      · positivity
      · positivity
    · rw [Set.indicator_of_notMem hv, norm_zero]
      positivity
  -- Positive coordinates make every floor nonnegative, hence no individual
  -- coordinate can exceed the terminal floor budget plus one.
  let B : Set (Fin k → ℝ) := Set.Icc (fun _ => 0) (fun _ => (|m| + 1 : ℤ))
  have hsupport : Function.support (flooredDensity k N m) ⊆ B := by
    intro v hv
    have hv' : v ∈ flooredSimplex k N m := by
      by_contra hn
      exact hv (by simp [flooredDensity, hn])
    refine ⟨fun i => (hv'.1 i).le, fun i => ?_⟩
    have hnonneg (j : Fin k) : 0 ≤ ⌊(N : ℝ) * v j⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hv'.1 j).le)
    have hi : ⌊(N : ℝ) * v i⌋ ≤ m :=
      (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hv'.2
    have hiR : (⌊(N : ℝ) * v i⌋ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
    have hi' : (N : ℝ) * v i < (m : ℝ) + 1 :=
      (Int.lt_floor_add_one _).trans_le (by linarith only [hiR])
    have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show (1 : ℕ) ≤ N from N.pos)
    have hmul : v i ≤ (N : ℝ) * v i := le_mul_of_one_le_left (hv'.1 i).le hN
    have hm : (m : ℝ) ≤ (|m| : ℤ) := by exact_mod_cast le_abs_self m
    change v i ≤ ((|m| + 1 : ℤ) : ℝ)
    exact hmul.trans (hi'.le.trans (by simpa only [Int.cast_add, Int.cast_one] using (show (m : ℝ) + 1 ≤ (|m| : ℤ) + 1 by linarith only [hm])))
  apply (integrableOn_iff_integrable_of_support_subset hsupport).mp
  exact IntegrableOn.of_bound (isCompact_Icc.measure_lt_top)
    hmeas.aestronglyMeasurable.restrict _ (Filter.Eventually.of_forall hbound)

private theorem sqrt_factor_le (N : ℕ+) (a : ℤ) (x : ℝ) (hx : 0 < x)
    (ha : (N : ℝ) * x / 2 ≤ (max a 1 : ℤ)) :
    Real.sqrt ((N : ℝ) / (max a 1 : ℤ)) ≤ Real.sqrt 2 / Real.sqrt x := by
  have hd : (0 : ℝ) < (max a 1 : ℤ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (le_max_right a 1)
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ hd hx).mpr
  linarith only [ha]

/-- H `tibd` and `cbd`: away from the boundary strips the floored density is
bounded by a fixed multiple of the limiting Dirichlet density. -/
theorem interior_density_le_impl (k : ℕ) (L : ℝ) (_hL : 0 < L)
    (N : ℕ+) (m : ℤ) (hm : |endpointOffset L N m| ≤ 1) :
    ∀ v : Fin k → ℝ,
      (interiorSimplex k L N).indicator (flooredDensity k N m) v ≤
        Real.sqrt 2 ^ (k + 1) * limitDensity k L v := by
  classical
  intro v
  have hN : (0 : ℝ) < (N : ℝ) := by positivity
  have hlim : 0 ≤ limitDensity k L v := by
    unfold limitDensity
    split
    · exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Real.sqrt_nonneg _)
    · exact le_rfl
  by_cases hv : v ∈ interiorSimplex k L N
  · rw [Set.indicator_of_mem hv]
    have hp (i : Fin k) : 0 < v i :=
      lt_trans (div_pos (by positivity) hN) (hv.1 i)
    have hr : 0 < L - ∑ i, v i := lt_trans (div_pos (by norm_num) hN) hv.2
    have hpos : v ∈ positiveSimplex k L := ⟨hp, sub_pos.mp hr⟩
    by_cases hf : v ∈ flooredSimplex k N m
    · rw [flooredDensity, dite_eq_left hf, limitDensity, dite_eq_left hpos]
      dsimp only [flooredWeight, limitWeight]
      have hcoord (i : Fin k) :
          Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v i⌋ 1 : ℤ)) ≤
            Real.sqrt 2 / Real.sqrt (v i) := by
        apply sqrt_factor_le N _ _ (hp i)
        have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun hk => by subst k; exact Fin.elim0 i)
        have htwo : (2 : ℝ) / N ≤ (k + 1 : ℕ) / (N : ℝ) := by
          apply (div_le_div_iff_of_pos_right hN).mpr
          exact_mod_cast (by omega : 2 ≤ k + 1)
        have hlarge := (div_lt_iff₀ hN).mp (htwo.trans_lt (hv.1 i))
        have hfloor := Int.lt_floor_add_one ((N : ℝ) * v i)
        have hmax : (⌊(N : ℝ) * v i⌋ : ℝ) ≤ (max ⌊(N : ℝ) * v i⌋ 1 : ℤ) :=
          by exact_mod_cast le_max_left ⌊(N : ℝ) * v i⌋ 1
        linarith only [hlarge, hfloor, hmax]
      have hlast : Real.sqrt ((N : ℝ) /
          (max (m - ∑ i, ⌊(N : ℝ) * v i⌋) 1 : ℤ)) ≤
            Real.sqrt 2 / Real.sqrt (L - ∑ i, v i) := by
        apply sqrt_factor_le N _ _ hr
        have hm' : (N : ℝ) * L - 1 ≤ m := by
          have hh := (abs_le.mp hm).1
          dsimp only [endpointOffset] at hh
          linarith only [hh]
        have hsum : (∑ i, (⌊(N : ℝ) * v i⌋ : ℝ)) ≤ (N : ℝ) * ∑ i, v i := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => Int.floor_le _
        have hmax : ((m - ∑ i, ⌊(N : ℝ) * v i⌋ : ℤ) : ℝ) ≤
            (max (m - ∑ i, ⌊(N : ℝ) * v i⌋) 1 : ℤ) := by
          exact_mod_cast le_max_left (m - ∑ i, ⌊(N : ℝ) * v i⌋) 1
        rw [Int.cast_sub, Int.cast_sum] at hmax
        have hlarge := (div_lt_iff₀ hN).mp hv.2
        nlinarith only [hm', hsum, hmax, hlarge]
      calc
        _ ≤ (∏ i : Fin k, Real.sqrt 2 / Real.sqrt (v i)) *
            (Real.sqrt 2 / Real.sqrt (L - ∑ i, v i)) :=
          mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
            (fun i _ => hcoord i)) hlast (Real.sqrt_nonneg _)
              (Finset.prod_nonneg fun _ _ => by positivity)
        _ = _ := by
          simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, one_div, Finset.prod_inv_distrib, pow_succ]
          ring
    · rw [flooredDensity, dite_eq_right hf]
      exact mul_nonneg (by positivity) hlim
  · rw [Set.indicator_of_notMem hv]
    exact mul_nonneg (by positivity) hlim

private theorem inv_pnat_tendsto :
    Filter.Tendsto (fun N : ℕ+ => (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop

private theorem floor_ratio_tendsto (x : ℝ) :
    Filter.Tendsto (fun N : ℕ+ => (⌊(N : ℝ) * x⌋ : ℝ) / N)
      Filter.atTop (nhds x) := by
  have hlo : Filter.Tendsto (fun N : ℕ+ => x - (N : ℝ)⁻¹) Filter.atTop (nhds x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub inv_pnat_tendsto
  apply hlo.squeeze tendsto_const_nhds
  · intro N
    have h := Int.lt_floor_add_one ((N : ℝ) * x)
    have hN : (0 : ℝ) < N := by positivity
    apply (le_div_iff₀ hN).mpr
    have hne := hN.ne'
    simp only [sub_mul, inv_mul_cancel₀ hne]
    nlinarith only [h]
  · intro N
    apply (div_le_iff₀ (show (0 : ℝ) < N by positivity)).mpr
    simpa only [mul_comm] using Int.floor_le ((N : ℝ) * x)

/-- H `892`: the interior density converges pointwise, hence almost everywhere. -/
theorem interior_density_tendsto_ae_impl (k : ℕ) (L : ℝ) (_hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    ∀ᵐ v : Fin k → ℝ ∂volume,
      Filter.Tendsto (fun N : ℕ+ =>
        (interiorSimplex k L N).indicator (flooredDensity k N (m N)) v)
        Filter.atTop (nhds (limitDensity k L v)) := by
  classical
  apply Filter.Eventually.of_forall
  intro v
  have hi (c : ℝ) : Filter.Tendsto (fun N : ℕ+ => c / (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul inv_pnat_tendsto
  by_cases hp : v ∈ positiveSimplex k L
  · have hrem : 0 < L - ∑ i, v i := sub_pos.mpr hp.2
    have hint : ∀ᶠ N : ℕ+ in Filter.atTop, v ∈ interiorSimplex k L N := by
      have hc : ∀ᶠ N : ℕ+ in Filter.atTop, ∀ i : Fin k,
          (k + 1 : ℕ) / (N : ℝ) < v i := by
        rw [Filter.eventually_all]
        intro i
        exact (hi ((k + 1 : ℕ) : ℝ)).eventually (gt_mem_nhds (hp.1 i))
      exact hc.and ((hi 2).eventually (gt_mem_nhds hrem))
    have hmrat : Filter.Tendsto (fun N : ℕ+ => (m N : ℝ) / N)
        Filter.atTop (nhds L) := by
      have hlo : Filter.Tendsto (fun N : ℕ+ => L - (N : ℝ)⁻¹)
          Filter.atTop (nhds L) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub inv_pnat_tendsto
      have hhi : Filter.Tendsto (fun N : ℕ+ => L + (N : ℝ)⁻¹)
          Filter.atTop (nhds L) := by
        simpa only [add_zero] using tendsto_const_nhds.add inv_pnat_tendsto
      apply hlo.squeeze hhi
      · intro N
        have h := (abs_le.mp (hm N)).1
        dsimp only [endpointOffset] at h
        apply (le_div_iff₀ (show (0 : ℝ) < N by positivity)).mpr
        field_simp
        nlinarith only [h]
      · intro N
        have h := (abs_le.mp (hm N)).2
        dsimp only [endpointOffset] at h
        apply (div_le_iff₀ (show (0 : ℝ) < N by positivity)).mpr
        field_simp
        nlinarith only [h]
    have hfloor (i : Fin k) := floor_ratio_tendsto (v i)
    have hlast : Filter.Tendsto (fun N : ℕ+ =>
        ((m N - ∑ i, ⌊(N : ℝ) * v i⌋ : ℤ) : ℝ) / N)
        Filter.atTop (nhds (L - ∑ i, v i)) := by
      simp only [Int.cast_sub, Int.cast_sum, sub_div, Finset.sum_div]
      exact hmrat.sub (tendsto_finsetSum _ (fun i _ => hfloor i))
    have hsupport : ∀ᶠ N : ℕ+ in Filter.atTop, v ∈ flooredSimplex k N (m N) := by
      filter_upwards [hlast.eventually (lt_mem_nhds hrem)] with N hN
      refine ⟨hp.1, ?_⟩
      have : (0 : ℝ) < ((m N - ∑ i, ⌊(N : ℝ) * v i⌋ : ℤ) : ℝ) :=
        (div_pos_iff_of_pos_right (show (0 : ℝ) < N by positivity)).mp hN
      have hz : 0 < m N - ∑ i, ⌊(N : ℝ) * v i⌋ := by exact_mod_cast this
      omega
    have hmax (a : ℕ+ → ℤ) (x : ℝ)
        (ha : Filter.Tendsto (fun N => (a N : ℝ) / N) Filter.atTop (nhds x)) (hx : 0 < x) :
        Filter.Tendsto (fun N : ℕ+ => Real.sqrt ((N : ℝ) / (max (a N) 1 : ℤ)))
          Filter.atTop (nhds (1 / Real.sqrt x)) := by
      have hmaxrat : Filter.Tendsto (fun N => (max (a N) 1 : ℤ) / (N : ℝ))
          Filter.atTop (nhds x) := by
        have ht := ha.max (hi 1)
        simp only [max_eq_left hx.le] at ht
        convert ht using 1
        funext N
        rw [Int.cast_max, Int.cast_one, max_div_div_right (show (0 : ℝ) ≤ N by positivity)]
      have ht := (hmaxrat.inv₀ hx.ne').sqrt
      simpa only [inv_div, Real.sqrt_inv, one_div] using ht
    have hprod := tendsto_finsetProd Finset.univ (fun i _ =>
      hmax (fun N => ⌊(N : ℝ) * v i⌋) (v i) (hfloor i) (hp.1 i))
    have ht := hprod.mul (hmax (fun N => m N - ∑ i, ⌊(N : ℝ) * v i⌋)
      (L - ∑ i, v i) hlast hrem)
    rw [limitDensity, dite_eq_left hp]
    dsimp only [limitWeight]
    apply Filter.Tendsto.congr' ?_ (by simpa only [div_eq_mul_inv, one_mul] using ht)
    filter_upwards [hint, hsupport] with N hn hs
    simp only [Set.indicator_of_mem hn, flooredDensity, dite_eq_left hs, flooredWeight, div_eq_mul_inv]
  · have hout (N : ℕ+) : v ∉ interiorSimplex k L N := by
      intro hv
      apply hp
      refine ⟨fun i => lt_trans (div_pos (by positivity) (by positivity)) (hv.1 i), ?_⟩
      exact sub_pos.mp (lt_trans (div_pos (by norm_num) (by positivity)) hv.2)
    simp only [Set.indicator_of_notMem (hout _), limitDensity, dite_eq_right hp]
    exact tendsto_const_nhds

private def cumulativeMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if j ≤ i then 1 else 0

private theorem cumulative_apply (k : ℕ) (v : Fin k → ℝ) (i : Fin k) :
    Matrix.toLin' (cumulativeMatrix k) v i = Fin.partialSum v i.succ := by
  classical
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cumulativeMatrix,
    Fin.partialSum, List.sum_take_ofFn, Fin.val_succ, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  congr 1

private theorem cumulative_endpoints (k : ℕ) (L : ℝ) (v : Fin k → ℝ)
    (i : Fin (k + 1)) :
    PathLaws.Simplex.withEndpoints k 0 L (Matrix.toLin' (cumulativeMatrix k) v) i.castSucc =
      Fin.partialSum v i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [PathLaws.Simplex.withEndpoints]
  · simp only [PathLaws.Simplex.withEndpoints, Fin.castSucc_succ, Fin.cons_succ,
      Fin.snoc_castSucc, cumulative_apply]

private theorem partialSum_last (k : ℕ) (v : Fin k → ℝ) :
    Fin.partialSum v (Fin.last k) = ∑ i, v i := by
  simp [Fin.partialSum, List.sum_take_ofFn]

private theorem cumulative_gaps (k : ℕ) (L : ℝ) (v : Fin k → ℝ) :
    (fun i : Fin (k + 1) =>
      PathLaws.Simplex.withEndpoints k 0 L (Matrix.toLin' (cumulativeMatrix k) v) i.succ -
      PathLaws.Simplex.withEndpoints k 0 L (Matrix.toLin' (cumulativeMatrix k) v) i.castSucc) =
      Fin.snoc v (L - ∑ i, v i) := by
  funext i
  rw [cumulative_endpoints]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [PathLaws.Simplex.withEndpoints, partialSum_last]
  · rw [Fin.succ_castSucc, cumulative_endpoints, Fin.snoc_castSucc, Fin.partialSum_succ]
    ring

private theorem cumulative_mem (k : ℕ) (L : ℝ) (v : Fin k → ℝ) :
    Matrix.toLin' (cumulativeMatrix k) v ∈ PathLaws.Simplex.orderedSimplex k 0 L ↔
      v ∈ positiveSimplex k L := by
  change StrictMono _ ↔ _
  rw [Fin.strictMono_iff_lt_succ]
  have hg := congrFun (cumulative_gaps k L v)
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hh := sub_pos.mpr (h i.castSucc)
      rw [hg, Fin.snoc_castSucc] at hh
      exact hh
    · have hh := sub_pos.mpr (h (Fin.last k))
      rw [hg, Fin.snoc_last] at hh
      exact sub_pos.mp hh
  · intro h i
    apply sub_pos.mp
    rw [hg i]
    exact Fin.lastCases (by simpa only [Fin.snoc_last] using sub_pos.mpr h.2)
      (fun j => by simpa only [Fin.snoc_castSucc] using h.1 j) i

private theorem cumulative_preserving (k : ℕ) :
    MeasurePreserving (Matrix.toLin' (cumulativeMatrix k)) volume volume := by
  classical
  have hd : (cumulativeMatrix k).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [cumulativeMatrix]
    · intro i j hij
      have hij' : i < j := hij
      simp [cumulativeMatrix, not_le.mpr hij']
  refine ⟨(Matrix.toLin' (cumulativeMatrix k)).continuous_on_pi.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num), hd]
  simp

private theorem measurable_orderedSimplex (k : ℕ) (L : ℝ) :
    MeasurableSet (PathLaws.Simplex.orderedSimplex k 0 L) := by
  simp only [PathLaws.Simplex.orderedSimplex, Fin.strictMono_iff_lt_succ, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hc (j : Fin (k + 2)) :
      Continuous (fun v : Fin k → ℝ => PathLaws.Simplex.withEndpoints k 0 L v j) := by
    refine Fin.cases continuous_const (fun j => ?_) j
    simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ]
    exact Fin.lastCases (by simpa only [Fin.snoc_last] using
      (continuous_const : Continuous (fun _ : Fin k → ℝ => L)))
      (fun j => by simpa only [Fin.snoc_castSucc] using
        (continuous_apply j : Continuous (fun v : Fin k → ℝ => v j))) j
  exact measurableSet_lt (hc i.castSucc).measurable (hc i.succ).measurable

/-- H `limit_int`: the gap-coordinate density is the ordered-simplex Dirichlet
weight after the cumulative-sum substitution, which has determinant one. -/
theorem limit_integral_eq_dirichlet_impl (k : ℕ) (L : ℝ) (hL : 0 < L) :
    Integrable (limitDensity k L) volume ∧
      Integrable (PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 : ℝ) / 2))
        (PathLaws.Simplex.simplexMeasure k 0 L) ∧
      (∫ v, limitDensity k L v) =
        ∫ v, PathLaws.Simplex.dirichletWeight k 0 L (fun _ => (1 : ℝ) / 2) v
          ∂PathLaws.Simplex.simplexMeasure k 0 L := by
  classical
  let S := PathLaws.Simplex.orderedSimplex k 0 L
  let F : (Fin k → ℝ) → ℝ := S.indicator (fun v =>
    ∏ i : Fin (k + 1),
      (PathLaws.Simplex.withEndpoints k 0 L v i.succ -
        PathLaws.Simplex.withEndpoints k 0 L v i.castSucc) ^ ((1 : ℝ) / 2 - 1))
  have hs := measurable_orderedSimplex k L
  -- Reuse the ordered-simplex Dirichlet integral, including integrability.
  have hd := PathLaws.Simplex.dirichlet_integral_impl k 0 L hL
    (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num)
  have hF : Integrable F volume := by
    apply (integrable_indicator_iff hs).mpr
    exact (integrableOn_iff_comap_subtypeVal hs).mpr hd.1
  -- Consecutive cumulative sums recover the original gap coordinates.
  have he : (fun v => F (Matrix.toLin' (cumulativeMatrix k) v)) = limitDensity k L := by
    funext v
    by_cases hv : v ∈ positiveSimplex k L
    · have hv' := (cumulative_mem k L v).mpr hv
      dsimp only [F]
      rw [Set.indicator_of_mem hv', limitDensity, dite_eq_left hv]
      dsimp only [limitWeight]
      simp_rw [congrFun (cumulative_gaps k L v)]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hr (x : ℝ) (hx : 0 < x) : x ^ ((1 : ℝ) / 2 - 1) = 1 / Real.sqrt x := by
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx.le,
          ← Real.sqrt_eq_rpow, one_div]
      simp_rw [hr _ (hv.1 _)]
      rw [hr _ (sub_pos.mpr hv.2)]
      ring
    · have hv' : Matrix.toLin' (cumulativeMatrix k) v ∉ S :=
        fun h => hv ((cumulative_mem k L v).mp h)
      simp only [F, Set.indicator_of_notMem hv', limitDensity, dite_eq_right hv]
  -- The triangular substitution has determinant one and preserves volume.
  have hmp := cumulative_preserving k
  have hint : Integrable (limitDensity k L) volume := by
    rw [← he]
    exact hmp.integrable_comp_of_integrable hF
  refine ⟨hint, hd.1, ?_⟩
  calc
    _ = ∫ v, F v := by
      rw [← he]
      have hfmap : AEStronglyMeasurable F (Measure.map (Matrix.toLin' (cumulativeMatrix k)) volume) := by
        rw [hmp.map_eq]
        exact hF.aestronglyMeasurable
      have hh := integral_map hmp.measurable.aemeasurable hfmap
      rw [hmp.map_eq] at hh
      exact hh.symm
    _ = _ := by
      rw [integral_indicator hs]
      exact (integral_subtype_comap hs _).symm

/-- H `lem:int_conv`, interior step: the Dirichlet majorant permits dominated
convergence on the simplex away from its boundary strips. -/
theorem interior_integral_tendsto_impl (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, IntegrableOn (flooredDensity k N (m N)) (interiorSimplex k L N)) ∧
      Integrable (limitDensity k L) volume ∧
      Filter.Tendsto (fun N : ℕ+ => ∫ v in interiorSimplex k L N, flooredDensity k N (m N) v)
        Filter.atTop (nhds (∫ v, limitDensity k L v)) := by
  classical
  have hs (N : ℕ+) : MeasurableSet (interiorSimplex k L N) := by
    have hc : MeasurableSet {v : Fin k → ℝ | ∀ i, (k + 1 : ℕ) / (N : ℝ) < v i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact hc.inter (measurableSet_lt measurable_const (measurable_const.sub
      (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))))
  have hpre (N : ℕ+) := floored_density_integrable_impl k N (m N)
  have hlim := (limit_integral_eq_dirichlet_impl k L hL).1
  have hbound (N : ℕ+) (v : Fin k → ℝ) :
      ‖(interiorSimplex k L N).indicator (flooredDensity k N (m N)) v‖ ≤
        Real.sqrt 2 ^ (k + 1) * limitDensity k L v := by
    have hn : 0 ≤ (interiorSimplex k L N).indicator (flooredDensity k N (m N)) v := by
      apply Set.indicator_nonneg
      intro v _
      unfold flooredDensity
      split
      · exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact interior_density_le_impl k L hL N (m N) (hm N) v
  refine ⟨fun N => (hpre N).integrableOn, hlim, ?_⟩
  -- Apply dominated convergence with the integrable Dirichlet majorant.
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun v => Real.sqrt 2 ^ (k + 1) * limitDensity k L v)
    (Filter.Eventually.of_forall fun N => ((hpre N).indicator (hs N)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall (hbound N))
    (hlim.const_mul _) (interior_density_tendsto_ae_impl k L hL m hm)
  simpa only [integral_indicator (hs _)] using ht

end PathLaws.FlooredSimplex

end
