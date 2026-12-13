module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.PNat
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundaryCell
public import PathLaws.Integration.FlooredSimplexInterior
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Boundary estimates for H `lem:int_conv`, with the corrections in KH-E50.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace PathLaws.FlooredSimplex

/-- H `impst`: when every coordinate is small, the terminal gap is eventually
larger than its boundary strip. -/
theorem all_small_cell_eventually_empty_impl (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℤ,
      boundaryCell k L N m Finset.univ true = ∅ := by
  have ht : Tendsto (fun N : ℕ+ => ((k : ℝ) * (k + 1) + 2) / (N : ℝ))
      atTop (nhds 0) := by
    have hi : Tendsto (fun N : ℕ+ => (N : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul hi
  filter_upwards [ht.eventually (gt_mem_nhds hL)] with N hN m
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  -- Sum the small-coordinate bounds, then add the terminal-strip bound.
  have hsmall : ∀ i : Fin k, v i ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
    fun i => (hv.2.1 i).mpr (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsmall i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlast := hv.2.2.mpr rfl
  have he : ((k : ℝ) * (k + 1) + 2) / (N : ℝ) =
      (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) + 2 / (N : ℝ) := by
    push_cast
    ring
  rw [he] at hN
  linarith only [hN, hsum, hlast]

/-- H `lem:int_conv`, Case 4, and KH-E50: in dimension one the sole small
coordinate and the terminal boundary strip cannot occur together eventually. -/
theorem boundary_case_four_one_eventually_empty_impl (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ+ in atTop, ∀ m : ℤ, ∀ A : Finset (Fin 1), A.card = 1 →
      boundaryCell 1 L N m A true = ∅ := by
  filter_upwards [all_small_cell_eventually_empty_impl 1 L hL] with N hN m A hA
  have hAu : A = Finset.univ := A.eq_univ_of_card (by simpa only [Fintype.card_fin] using hA)
  rw [hAu]
  exact hN m

namespace BoundaryEstimates

/-- H `lem:int_conv`, Cases 1 and 4: a constant on a coordinate strip has
mass equal to the constant times the strip length. -/
theorem constant_strip_integral (a c : ℝ) (ha : 0 < a) :
    Integrable ((Set.Ioc 0 a).indicator (fun _ : ℝ => c)) volume ∧
      (∫ x, (Set.Ioc 0 a).indicator (fun _ : ℝ => c) x) = c * a := by
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne), ?_⟩
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le ha.le]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- H `lem:int_conv`, Cases 1 and 4: each half-power factor has a finite
integral on a bounded positive interval. -/
theorem half_power_integral (R : ℝ) (hR : 0 < R) :
    Integrable ((Set.Ioc 0 R).indicator (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))) volume ∧
      (∫ x in Set.Ioc (0 : ℝ) R, x ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt R := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hi), ?_⟩
  rw [← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  norm_num [← Real.sqrt_eq_rpow]
  ring

/-- H `tibd`: above the small-coordinate strip, a floor factor has a half-power bound. -/
theorem sqrt_floor_le_half_power (N : ℕ+) (x : ℝ)
    (hx : 2 / (N : ℝ) < x) :
    Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * x⌋ 1 : ℤ)) ≤
      Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) := by
  have hN : (0 : ℝ) < N := by positivity
  have hx0 : 0 < x := (div_pos (by norm_num) hN).trans hx
  have hfloor := Int.lt_floor_add_one ((N : ℝ) * x)
  have hmax : (⌊(N : ℝ) * x⌋ : ℝ) ≤ (max ⌊(N : ℝ) * x⌋ 1 : ℤ) :=
    Int.cast_le.mpr (le_max_left _ _)
  have hd : (0 : ℝ) < (max ⌊(N : ℝ) * x⌋ 1 : ℤ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (le_max_right _ _)
  have hNx : 2 < (N : ℝ) * x := by
    have := (div_lt_iff₀ hN).mp hx
    simpa only [mul_comm] using this
  have hb : (N : ℝ) / (max ⌊(N : ℝ) * x⌋ 1 : ℤ) ≤ 2 / x := by
    apply (div_le_div_iff₀ hd hx0).mpr
    linarith only [hfloor, hmax, hNx]
  calc
    _ ≤ Real.sqrt (2 / x) := Real.sqrt_le_sqrt hb
    _ = Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]

/-- H `trivest`: replacing the positive integer denominator by one bounds a factor by sqrt N. -/
theorem sqrt_factor_le_sqrt (N : ℕ+) (a : ℤ) :
    Real.sqrt ((N : ℝ) / (max a 1 : ℤ)) ≤ Real.sqrt (N : ℝ) := by
  apply Real.sqrt_le_sqrt
  have ha : (1 : ℝ) ≤ (max a 1 : ℤ) := by exact_mod_cast le_max_right a 1
  exact div_le_self (by positivity) ha

/-- H `lem:int_conv`, Case 1: every positive coordinate is bounded by the length plus two. -/
theorem coordinate_lt_length_add_two (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ)
    (hm : |endpointOffset L N m| ≤ 1) (v : Fin k → ℝ)
    (hv : v ∈ flooredSimplex k N m) (i : Fin k) : v i < L + 2 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast N.pos
  have hnonneg (j : Fin k) : 0 ≤ ⌊(N : ℝ) * v j⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hv.1 j).le)
  have hi : ⌊(N : ℝ) * v i⌋ ≤ m :=
    (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hv.2
  have hi' : (⌊(N : ℝ) * v i⌋ : ℝ) ≤ m := Int.cast_le.mpr hi
  have hm' := (abs_le.mp hm).2
  unfold endpointOffset at hm'
  have hmul : (N : ℝ) * v i < (N : ℝ) * L + 2 := by
    linarith only [Int.lt_floor_add_one ((N : ℝ) * v i), hi', hm']
  have htwo : (2 : ℝ) ≤ (N : ℝ) * 2 := by linarith only [hN]
  apply (mul_lt_mul_iff_right₀ (show (0 : ℝ) < N by positivity)).mp
  nlinarith only [hmul, htwo]

/-- H `lem:int_conv`: each cell in the finite boundary partition is measurable. -/
theorem measurable_boundary_cell (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ)
    (A : Finset (Fin k)) (b : Bool) : MeasurableSet (boundaryCell k L N m A b) := by
  have hf (i : Fin k) : Measurable (fun v : Fin k → ℝ => ⌊(N : ℝ) * v i⌋) :=
    (measurable_const.mul (measurable_pi_apply i)).floor
  have hp : MeasurableSet {v : Fin k → ℝ | ∀ i, 0 < v i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hs : MeasurableSet (flooredSimplex k N m) := hp.inter
    (measurableSet_le (Finset.measurable_sum Finset.univ (fun i _ => hf i)) measurable_const)
  have hc : MeasurableSet {v : Fin k → ℝ |
      ∀ i, v i ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) ↔ i ∈ A} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ A
    · simpa only [hi, iff_true] using
        (measurableSet_le (measurable_pi_apply i) measurable_const :
          MeasurableSet {v : Fin k → ℝ | v i ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)})
    · simpa only [hi, iff_false, Set.compl_ofPred] using
        (measurableSet_le (measurable_pi_apply i) measurable_const :
          MeasurableSet {v : Fin k → ℝ | v i ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)}).compl
  have ht : MeasurableSet {v : Fin k → ℝ |
      L - ∑ i : Fin k, v i ≤ 2 / (N : ℝ) ↔ b = true} := by
    have hh : MeasurableSet {v : Fin k → ℝ | L - ∑ i : Fin k, v i ≤ 2 / (N : ℝ)} :=
      measurableSet_le (measurable_const.sub
        (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))) measurable_const
    by_cases hb : b = true
    · simpa only [hb, iff_true] using hh
    · simpa [hb, Set.compl_ofPred] using hh.compl
  exact hs.inter (hc.inter ht)

end BoundaryEstimates

open BoundaryEstimates

/-- H `lem:int_conv`, Case 1: two or more small coordinate strips contribute
their lengths, while the other coordinates use the integrable half powers. -/
theorem boundary_case_one_impl (k : ℕ) (L : ℝ) (hL : 0 < L)
    (ell : ℕ) (hell : 2 ≤ ell) (hellk : ell ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = ell → ∀ b : Bool,
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A b) ∧
            (∫ v in boundaryCell k L N m A b, flooredDensity k N m v) ≤
              C * (N : ℝ) ^ (-((ell : ℝ) - 1) / 2) := by
  classical
  let B : ℝ := Real.sqrt 2 * (2 * Real.sqrt (L + 2))
  let C : ℝ := ((k + 1 : ℕ) : ℝ) ^ ell * B ^ (k - ell)
  have hR : 0 < L + 2 := by linarith only [hL]
  have hB : 0 < B := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hR))
  refine ⟨C, mul_pos (pow_pos (by positivity) _) (pow_pos hB _),
    Eventually.of_forall (fun N m hm A hA b => ?_)⟩
  let a : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
  let g : Fin k → ℝ → ℝ := fun i => if i ∈ A then
    (Set.Ioc 0 a).indicator (fun _ => Real.sqrt (N : ℝ)) else
    (Set.Ioc 0 (L + 2)).indicator (fun x => Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)))
  have ha : 0 < a := div_pos (by positivity) (by positivity)
  -- Each separate coordinate factor is integrable on its bounded interval.
  have hg (i : Fin k) : Integrable (g i) volume := by
    dsimp only [g]
    split
    · exact (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (μ := volume) (s := Set.Ioc (0 : ℝ) a)
          (C := Real.sqrt (N : ℝ)) measure_Ioc_lt_top.ne)
    · have hi := (half_power_integral (L + 2) hR).1.const_mul (Real.sqrt 2)
      convert hi using 1
      funext x
      exact Set.indicator_const_mul _ _ _ _
  have hgn (i : Fin k) (x : ℝ) : 0 ≤ g i x := by
    dsimp only [g]
    split
    · exact Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
    · exact Set.indicator_nonneg (fun y hy => mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg hy.1.le _)) _
  have hprod : Integrable (fun v : Fin k → ℝ => ∏ i, g i (v i)) volume :=
    Integrable.fintype_prod_dep hg
  have hgi (i : Fin k) : (∫ x, g i x) =
      if i ∈ A then Real.sqrt (N : ℝ) * a else B := by
    dsimp only [g]
    split
    · rw [integral_indicator measurableSet_Ioc, setIntegral_const]
      rw [Real.volume_real_Ioc_of_le ha.le]
      simp only [sub_zero, smul_eq_mul]
      ring
    · rw [integral_indicator measurableSet_Ioc, integral_const_mul,
        (half_power_integral (L + 2) hR).2]
  have hmass : (∫ v : Fin k → ℝ, ∏ i, g i (v i)) =
      (Real.sqrt (N : ℝ) * a) ^ ell * B ^ (k - ell) := by
    rw [integral_fintype_prod_volume_eq_prod]
    simp_rw [hgi]
    rw [Finset.prod_ite]
    have hfilter : Finset.univ.filter (fun i : Fin k => i ∈ A) = A := by ext i; simp
    have hcomp : (Finset.univ.filter (fun i : Fin k => i ∉ A)).card = k - ell := by
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ A)]
      simp only [Finset.card_univ, Fintype.card_fin, hA]
    rw [hfilter]
    simp only [Finset.prod_const, hA, hcomp]
  have hf := floored_density_integrable_impl k N m
  refine ⟨hf.integrableOn, ?_⟩
  -- On this cell the small factors are at most sqrt N; all remaining
  -- factors are bounded by the half-power integrals from H `tibd`.
  have hbound (v : Fin k → ℝ) (hv : v ∈ boundaryCell k L N m A b) :
      flooredDensity k N m v ≤ Real.sqrt (N : ℝ) * ∏ i, g i (v i) := by
    rw [flooredDensity, dite_eq_left hv.1]
    dsimp only [flooredWeight]
    have hi (i : Fin k) :
        Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v i⌋ 1 : ℤ)) ≤ g i (v i) := by
      dsimp only [g]
      by_cases hiA : i ∈ A
      · rw [ite_eq_left hiA]
        rw [Set.indicator_of_mem (show v i ∈ Set.Ioc 0 a from ⟨hv.1.1 i, (hv.2.1 i).mpr hiA⟩)]
        exact sqrt_factor_le_sqrt N _
      · rw [ite_eq_right hiA]
        rw [Set.indicator_of_mem (show v i ∈ Set.Ioc 0 (L + 2) from
          ⟨hv.1.1 i, (coordinate_lt_length_add_two k L N m hm v hv.1 i).le⟩)]
        apply sqrt_floor_le_half_power
        have hlarge := lt_of_not_ge (fun h => hiA ((hv.2.1 i).mp h))
        have htwo : (2 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
        exact (div_le_div_of_nonneg_right htwo (by positivity)).trans_lt hlarge
    calc
      _ ≤ (∏ i, g i (v i)) * Real.sqrt (N : ℝ) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
          (fun i _ => hi i)) (sqrt_factor_le_sqrt N _)
          (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun i _ => hgn i (v i)))
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫ v in boundaryCell k L N m A b, Real.sqrt (N : ℝ) * ∏ i, g i (v i) :=
      setIntegral_mono_on hf.integrableOn (hprod.const_mul _).integrableOn
        (measurable_boundary_cell k L N m A b) hbound
    _ ≤ ∫ v : Fin k → ℝ, Real.sqrt (N : ℝ) * ∏ i, g i (v i) :=
      setIntegral_le_integral (hprod.const_mul _) (Eventually.of_forall
        (fun v => mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun i _ => hgn i (v i)))))
    _ = C * (N : ℝ) ^ (-((ell : ℝ) - 1) / 2) := by
      rw [integral_const_mul, hmass]
      have hN : (0 : ℝ) < N := by positivity
      have hs : Real.sqrt (N : ℝ) * a = ((k + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [a]
        rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
        calc
          _ = ((k + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
            simp only [Real.rpow_neg_one]
            ring_nf
          _ = _ := by rw [← Real.rpow_add hN]; norm_num
      rw [hs, mul_pow, ← Real.rpow_mul_natCast hN.le]
      dsimp only [C]
      rw [Real.sqrt_eq_rpow]
      have he : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) * ell) =
          (N : ℝ) ^ (-((ell : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hN]
        congr 1
        ring
      calc
        _ = (((k + 1 : ℕ) : ℝ) ^ ell * B ^ (k - ell)) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) * ell)) := by ring
        _ = _ := by rw [he]

namespace BoundaryEstimates

/-- H `lem:int_conv`, Case 2: the lower-dimensional Dirichlet mass is
bounded when the remaining length stays between half the length and the length. -/
theorem limit_mass_bounded (n : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ T ∈ Set.Icc (L / 2) L,
      Integrable (limitDensity n T) volume ∧
        (∫ v : Fin n → ℝ, limitDensity n T v) ≤ M := by
  let a : Fin (n + 1) → ℝ := fun _ => 1 / 2
  let F : ℝ → ℝ := fun T => T ^ ((∑ i, a i) - 1) *
    (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)
  have hcont : ContinuousOn F (Set.Icc (L / 2) L) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.mul_const
    exact continuousOn_id.rpow_const (fun T hT => Or.inl (ne_of_gt
      (show 0 < T by linarith only [hT.1, hL])))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max M 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith only [hT.1, hL]
  refine ⟨(limit_integral_eq_dirichlet_impl n T hT0).1, ?_⟩
  have he : (∫ v : Fin n → ℝ, limitDensity n T v) = F T := by
    rw [(limit_integral_eq_dirichlet_impl n T hT0).2.2,
      (PathLaws.Simplex.dirichlet_integral_impl n 0 T hT0 a (fun _ => by norm_num [a])).2]
    simp only [sub_zero]
    rfl
  rw [he]
  exact (hM (Set.mem_image_of_mem F hT)).trans (le_max_left _ _)

/-- H `lem:int_conv`, Case 2: integrate a small first gap by sections of the
Dirichlet integral. Its Beta density is bounded on the first half of the interval. -/
theorem strip_integral_le (n : ℕ) (L : ℝ) (hL : 0 < L) (M : ℝ)
    (hM : ∀ T ∈ Set.Icc (L / 2) L, Integrable (limitDensity n T) volume ∧
      (∫ v : Fin n → ℝ, limitDensity n T v) ≤ M)
    (i : Fin (n + 1)) (δ D : ℝ) (hδ : 0 < δ) (hδL : δ ≤ L / 2) (hD : 0 ≤ D)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Integrable f volume)
    (hsupport : ∀ v, v i ∉ Set.Ioc 0 δ → f v = 0)
    (hbound : ∀ x ∈ Set.Ioc 0 δ, ∀ u : Fin n → ℝ,
      f (i.insertNth x u) ≤ D * limitDensity n (L - x) u) :
    (∫ v, f v) ≤ D * M * δ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure ℝ)) i).symm
  change MeasurePreserving e.symm ((volume : Measure ℝ).prod volume) volume at hmp
  have hfp : Integrable (fun p : ℝ × (Fin n → ℝ) => f (i.insertNth p.1 p.2))
      ((volume : Measure ℝ).prod volume) := by
    simpa only [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk] using
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have he : (∫ v, f v) = ∫ x : ℝ, ∫ u : Fin n → ℝ, f (i.insertNth x u) := by
    rw [← hmp.integral_comp' f]
    simpa only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk] using
      integral_prod (f := fun p : ℝ × (Fin n → ℝ) => f (i.insertNth p.1 p.2)) hfp
  have hzero (x : ℝ) (hx : x ∉ Set.Ioc 0 δ) :
      (∫ u : Fin n → ℝ, f (i.insertNth x u)) = 0 := by
    have hh : (fun u : Fin n → ℝ => f (i.insertNth x u)) = 0 := by
      funext u
      exact hsupport _ (by simpa only [Fin.insertNth_apply_same] using hx)
    rw [hh]
    exact integral_zero _ _
  rw [he]
  calc
    _ = ∫ x in Set.Ioc (0 : ℝ) δ, ∫ u : Fin n → ℝ, f (i.insertNth x u) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _x in Set.Ioc (0 : ℝ) δ, D * M := by
      apply setIntegral_mono_on_ae hfp.integral_prod_left.integrableOn
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      filter_upwards [hfp.prod_right_ae] with x hx hxδ
      have hT : L - x ∈ Set.Icc (L / 2) L := by
        constructor <;> linarith only [hxδ.1, hxδ.2, hδL]
      have hi := (limit_integral_eq_dirichlet_impl n (L - x)
        (by linarith only [hxδ.2, hδL, hL])).1
      calc
        _ ≤ ∫ u : Fin n → ℝ, D * limitDensity n (L - x) u :=
          integral_mono hx (hi.const_mul D) (hbound x hxδ)
        _ = D * ∫ u : Fin n → ℝ, limitDensity n (L - x) u := integral_const_mul _ _
        _ ≤ D * M := mul_le_mul_of_nonneg_left (hM _ hT).2 hD
    _ = D * M * δ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ.le]
      simp only [sub_zero, smul_eq_mul]
      ring

end BoundaryEstimates

/-- H `limit_int`: the zero-extended Dirichlet density is nonnegative. -/
theorem BoundaryEstimates.limit_density_nonneg (k : ℕ) (L : ℝ) (v : Fin k → ℝ) :
    0 ≤ limitDensity k L v := by
  unfold limitDensity
  split
  · exact div_nonneg (Finset.prod_nonneg (fun _ _ => div_nonneg (by norm_num)
      (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  · exact le_rfl

private theorem sqrt_terminal_le (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ)
    (hm : |endpointOffset L N m| ≤ 1) (v : Fin k → ℝ)
    (hv : 2 / (N : ℝ) < L - ∑ i, v i) :
    Real.sqrt ((N : ℝ) / (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v i⌋) 1 : ℤ)) ≤
      Real.sqrt 2 / Real.sqrt (L - ∑ i, v i) := by
  have hN : (0 : ℝ) < N := by positivity
  have hx : 0 < L - ∑ i, v i := (div_pos (by norm_num) hN).trans hv
  have hmax : ((m - ∑ i : Fin k, ⌊(N : ℝ) * v i⌋ : ℤ) : ℝ) ≤
      (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v i⌋) 1 : ℤ) := Int.cast_le.mpr (le_max_left _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Int.floor_le ((N : ℝ) * v i))
  have hm' := (abs_le.mp hm).1
  unfold endpointOffset at hm'
  push_cast at hmax
  rw [← Finset.mul_sum] at hsum
  have hd : (0 : ℝ) < (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v i⌋) 1 : ℤ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) (le_max_right _ _)
  have hNx := (div_lt_iff₀ hN).mp hv
  have hb : (N : ℝ) / (max (m - ∑ i : Fin k, ⌊(N : ℝ) * v i⌋) 1 : ℤ) ≤
      2 / (L - ∑ i, v i) := by
    apply (div_le_div_iff₀ hd hx).mpr
    push_cast
    nlinarith only [hmax, hsum, hm', hNx]
  exact (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_div (by norm_num) _)

/-- H `lem:int_conv`, Case 2: a single small coordinate is integrated through
the Beta section while the terminal gap stays outside its boundary strip. -/
theorem boundary_case_two_impl (k : ℕ) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = 1 →
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A false) ∧
            (∫ v in boundaryCell k L N m A false, flooredDensity k N m v) ≤
              C / Real.sqrt (N : ℝ) := by
  classical
  cases k with
  | zero => omega
  | succ n =>
    -- The lower-dimensional Dirichlet mass is the Beta section in Case 2.
    obtain ⟨M, hM0, hM⟩ := BoundaryEstimates.limit_mass_bounded n L hL
    let K : ℝ := Real.sqrt 2 ^ (n + 1)
    let C : ℝ := K * M * (n + 2)
    have hK : 0 < K := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
    have ht : Tendsto (fun N : ℕ+ => ((n + 2 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      have hi : Tendsto (fun N : ℕ+ => (N : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul
        hi
    refine ⟨C, mul_pos (mul_pos hK hM0) (by positivity), ?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < L / 2 by linarith only [hL]))] with N hN m hm A hA
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
    let δ : ℝ := ((n + 2 : ℕ) : ℝ) / (N : ℝ)
    let S := boundaryCell (n + 1) L N m {i} false
    let f := S.indicator (flooredDensity (n + 1) N m)
    have hS : MeasurableSet S := measurable_boundary_cell _ _ _ _ _ _
    have hf : Integrable f volume := (floored_density_integrable_impl _ _ _).indicator hS
    have hδ : 0 < δ := div_pos (by positivity) (by positivity)
    have hsupport (v : Fin (n + 1) → ℝ) (hv : v i ∉ Set.Ioc 0 δ) : f v = 0 := by
      apply Set.indicator_of_notMem
      intro hs
      exact hv ⟨hs.1.1 i, (hs.2.1 i).mpr (Finset.mem_singleton_self _)⟩
    have hb (x : ℝ) (_hx : x ∈ Set.Ioc 0 δ) (u : Fin n → ℝ) :
        f (i.insertNth x u) ≤ Real.sqrt (N : ℝ) * K * limitDensity n (L - x) u := by
      let v : Fin (n + 1) → ℝ := i.insertNth x u
      by_cases hv : v ∈ S
      · have hrem : 2 / (N : ℝ) < L - ∑ j, v j := by
          apply lt_of_not_ge
          intro hh
          exact Bool.noConfusion (hv.2.2.mp hh)
        have hsum : (∑ j, v j) = x + ∑ j, u j := Fin.sum_insertNth i x u
        have hu : u ∈ positiveSimplex n (L - x) := by
          refine ⟨fun j => ?_, ?_⟩
          · simpa only [v, Fin.insertNth_apply_succAbove] using hv.1.1 (i.succAbove j)
          · have hpos : 0 < L - ∑ j, v j := (div_pos (by norm_num) (by positivity)).trans hrem
            rw [hsum] at hpos
            linarith only [hpos]
        have hfactor (j : Fin n) :
            Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v (i.succAbove j)⌋ 1 : ℤ)) ≤
              Real.sqrt 2 * (1 / Real.sqrt (u j)) := by
          have hlarge : ((n + 2 : ℕ) : ℝ) / (N : ℝ) < v (i.succAbove j) := by
            apply lt_of_not_ge
            intro hh
            have he := (hv.2.1 (i.succAbove j)).mp hh
            exact Fin.succAbove_ne i j (Finset.mem_singleton.mp he)
          have htwo : (2 : ℝ) / (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (show 2 ≤ n + 2 by omega)
          have hh := sqrt_floor_le_half_power N _ (htwo.trans_lt hlarge)
          simp only [v, Fin.insertNth_apply_succAbove] at hh ⊢
          rw [Real.rpow_neg (hu.1 j).le, ← Real.sqrt_eq_rpow] at hh
          simpa only [one_div] using hh
        have hp : (∏ j : Fin n, Real.sqrt ((N : ℝ) /
            (max ⌊(N : ℝ) * v (i.succAbove j)⌋ 1 : ℤ))) ≤
              Real.sqrt 2 ^ n * ∏ j, 1 / Real.sqrt (u j) := by
          calc
            _ ≤ ∏ j : Fin n, Real.sqrt 2 * (1 / Real.sqrt (u j)) :=
              Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hfactor j)
            _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
        change S.indicator (flooredDensity (n + 1) N m) v ≤ _
        rw [Set.indicator_of_mem hv, flooredDensity, dite_eq_left hv.1,
          limitDensity, dite_eq_left hu]
        dsimp only [flooredWeight, limitWeight]
        rw [i.prod_univ_succAbove (fun j => Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * v j⌋ 1 : ℤ)))]
        calc
          _ ≤ (Real.sqrt (N : ℝ) * (Real.sqrt 2 ^ n * ∏ j, 1 / Real.sqrt (u j))) *
              (Real.sqrt 2 / Real.sqrt (L - ∑ j, v j)) :=
            mul_le_mul (mul_le_mul (sqrt_factor_le_sqrt N _) hp
              (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              (sqrt_terminal_le _ L N m hm v hrem) (Real.sqrt_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
                (Finset.prod_nonneg (fun _ _ => by positivity))))
          _ = _ := by
            rw [hsum]
            dsimp only [K]
            rw [pow_succ]
            have he : L - (x + ∑ j, u j) = L - x - ∑ j, u j := by ring
            rw [he]
            ring
      · change S.indicator (flooredDensity (n + 1) N m) v ≤ _
        rw [Set.indicator_of_notMem hv]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK.le) (limit_density_nonneg _ _ _)
    -- Integrate the small coordinate over its interval of length (k+1)/N.
    have hstrip := BoundaryEstimates.strip_integral_le n L hL M hM i δ
      (Real.sqrt (N : ℝ) * K) hδ hN.le (mul_nonneg (Real.sqrt_nonneg _) hK.le)
      f hf hsupport hb
    refine ⟨(floored_density_integrable_impl _ _ _).integrableOn, ?_⟩
    rw [← integral_indicator hS]
    calc
      _ ≤ (Real.sqrt (N : ℝ) * K) * M * δ := hstrip
      _ = C / Real.sqrt (N : ℝ) := by
        dsimp only [δ, C]
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
        have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hn : (N : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
        nlinarith only [hsq]

namespace BoundaryEstimates

/-- H `chng_var`: exchange one coordinate with the terminal gap, including
the fixed strip offset in the total length. -/
noncomputable def gapReflection (k : ℕ) (i : Fin k) (R : ℝ) :
    (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) := by
  classical
  let T := fun v : Fin k → ℝ => Function.update v i (R - ∑ j, v j)
  have hsum (v : Fin k → ℝ) : (∑ j, T v j) = R - v i := by
    dsimp only [T]
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_sdiff_eq_sub (Finset.subset_univ {i}), Finset.sum_singleton]
    ring
  have hinv (v : Fin k → ℝ) : T (T v) = v := by
    dsimp only [T]
    rw [hsum]
    simp only [sub_sub_cancel, Function.update_idem, Function.update_eq_self]
  exact ⟨⟨T, T, hinv, hinv⟩,
    by change Measurable T; dsimp only [T]; fun_prop,
    by change Measurable T; dsimp only [T]; fun_prop⟩

/-- H `chng_var`: the explicit formula for the affine gap substitution. -/
theorem gap_reflection_apply (k : ℕ) (i : Fin k) (R : ℝ) (v : Fin k → ℝ) :
    gapReflection k i R v = Function.update v i (R - ∑ j, v j) := rfl

/-- H `chng_var`: summing the transformed coordinates leaves the exchanged gap. -/
theorem sum_gap_reflection (k : ℕ) (i : Fin k) (R : ℝ) (v : Fin k → ℝ) :
    (∑ j, gapReflection k i R v j) = R - v i := by
  classical
  rw [gap_reflection_apply, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_sdiff_eq_sub (Finset.subset_univ {i}), Finset.sum_singleton]
  ring

/-- H `chng_var`: the affine substitution has determinant minus one, so it
preserves Lebesgue measure. -/
theorem gap_reflection_preserving (k : ℕ) (i : Fin k) (R : ℝ) :
    MeasurePreserving (gapReflection k i R) volume volume := by
  classical
  let M : Matrix (Fin k) (Fin k) ℝ := (1 : Matrix (Fin k) (Fin k) ℝ).updateRow i (fun _ => -1)
  have hrow : (∑ j : Fin k, (-1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) j) = fun _ => -1 := by
    ext j
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  have hdet : M.det = -1 := by
    dsimp only [M]
    rw [← hrow, Matrix.det_updateRow_sum]
    simp only [Matrix.det_one, smul_eq_mul, mul_one]
  have hlin : MeasurePreserving (Matrix.toLin' M) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_on_pi.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
    norm_num
  have he : (fun v : Fin k → ℝ =>
      Function.update (fun _ => 0) i R + Matrix.toLin' M v) = gapReflection k i R := by
    funext v j
    rw [gap_reflection_apply]
    by_cases hj : j = i
    · subst j
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.updateRow_self,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.updateRow_ne hj,
        Function.update_of_ne hj, Matrix.one_apply]
  rw [← he]
  exact (measurePreserving_add_left volume (Function.update (fun _ : Fin k => (0 : ℝ)) i R)).comp hlin

end BoundaryEstimates

end PathLaws.FlooredSimplex

end
