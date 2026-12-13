module

public import PathLaws.Integration.FlooredSimplexBoundary
public import PathLaws.Frozen.KH.FlooredSimplexLimit.BoundarySimplex
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
H `lem:int_conv`: the affine boundary cases and the sum of the boundary cells.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace PathLaws.FlooredSimplex

open BoundaryEstimates

private theorem terminal_gap_lower (k : ℕ) (hk : 0 < k) (L : ℝ) (N : ℕ+) (m : ℤ)
    (hm : |endpointOffset L N m| ≤ 1) (v : Fin k → ℝ)
    (hv : v ∈ flooredSimplex k N m) :
    -((k + 1 : ℕ) : ℝ) / (N : ℝ) < L - ∑ j, v j := by
  have hs : (∑ j : Fin k, (N : ℝ) * v j) <
      ∑ j : Fin k, ((⌊(N : ℝ) * v j⌋ : ℝ) + 1) :=
    Finset.sum_lt_sum (fun j _ => (Int.lt_floor_add_one _).le)
      ⟨⟨0, hk⟩, Finset.mem_univ _, Int.lt_floor_add_one _⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hs
  have hbudget : (∑ j : Fin k, (⌊(N : ℝ) * v j⌋ : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hv.2
  have hm' := (abs_le.mp hm).2
  unfold endpointOffset at hm'
  apply (div_lt_iff₀ (show (0 : ℝ) < N by positivity)).mpr
  push_cast
  nlinarith only [hs, hbudget, hm']

private theorem reflected_strip (k : ℕ) (hk : 0 < k) (L : ℝ) (N : ℕ+) (m : ℤ)
    (hm : |endpointOffset L N m| ≤ 1) (i : Fin k) (v : Fin k → ℝ)
    (hv : gapReflection k i (L + ((k + 1 : ℕ) : ℝ) / (N : ℝ)) v ∈ flooredSimplex k N m)
    (hgap : L - ∑ j, gapReflection k i (L + ((k + 1 : ℕ) : ℝ) / (N : ℝ)) v j ≤ 2 / (N : ℝ)) :
    v i ∈ Set.Ioc 0 (((k + 3 : ℕ) : ℝ) / (N : ℝ)) := by
  have hlo := terminal_gap_lower k hk L N m hm _ hv
  rw [sum_gap_reflection] at hlo hgap
  rw [neg_div] at hlo
  constructor
  · linarith only [hlo]
  · push_cast at hgap ⊢
    have he : ((k : ℝ) + 3) / (N : ℝ) = ((k : ℝ) + 1) / (N : ℝ) + 2 / (N : ℝ) := by ring
    rw [he]
    linarith only [hgap]

private theorem sqrt_mul_strip (N : ℕ+) (a b : ℝ) :
    Real.sqrt (N : ℝ) * a * (b / (N : ℝ)) = (a * b) / Real.sqrt (N : ℝ) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp
  rw [hsq]
  ring

/-- H `lem:int_conv`, Case 3: exchange the first coordinate with the terminal
gap and apply the same Beta-section estimate as in Case 2. -/
theorem boundary_case_three_impl (k : ℕ) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        IntegrableOn (flooredDensity k N m) (boundaryCell k L N m ∅ true) ∧
          (∫ v in boundaryCell k L N m ∅ true, flooredDensity k N m v) ≤
            C / Real.sqrt (N : ℝ) := by
  classical
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨M, hM0, hM⟩ := limit_mass_bounded n L hL
    let K : ℝ := Real.sqrt 2 ^ (n + 1)
    have hK : 0 < K := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
    have ht : Tendsto (fun N : ℕ+ => ((n + 4 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      have hi : Tendsto (fun N : ℕ+ => (N : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hi
    refine ⟨K * M * (n + 4), mul_pos (mul_pos hK hM0) (by positivity), ?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < L / 2 by linarith only [hL]))] with N hN m hm
    let i : Fin (n + 1) := 0
    let R : ℝ := L + ((n + 2 : ℕ) : ℝ) / (N : ℝ)
    -- H `chng_var` exchanges the first gap with the terminal gap.
    let e := gapReflection (n + 1) i R
    let S := boundaryCell (n + 1) L N m ∅ true
    let f := S.indicator (flooredDensity (n + 1) N m)
    have hS : MeasurableSet S := measurable_boundary_cell _ _ _ _ _ _
    have hmp : MeasurePreserving e volume volume := gap_reflection_preserving _ _ _
    have hf : Integrable f volume := (floored_density_integrable_impl _ _ _).indicator hS
    have hg : Integrable (fun v => f (e v)) volume := hmp.integrable_comp_of_integrable hf
    have hsupport (v : Fin (n + 1) → ℝ)
        (hv : v i ∉ Set.Ioc 0 (((n + 4 : ℕ) : ℝ) / (N : ℝ))) : f (e v) = 0 := by
      apply Set.indicator_of_notMem
      intro hs
      exact hv (reflected_strip _ hk L N m hm i v hs.1 (hs.2.2.mpr rfl))
    have hb (x : ℝ) (_hx : x ∈ Set.Ioc 0 (((n + 4 : ℕ) : ℝ) / (N : ℝ))) (u : Fin n → ℝ) :
        f (e (i.insertNth x u)) ≤ Real.sqrt (N : ℝ) * K * limitDensity n (L - x) u := by
      let v : Fin (n + 1) → ℝ := i.insertNth x u
      let w := e v
      have hlarge (hw : w ∈ S) (j : Fin (n + 1)) :
          ((n + 2 : ℕ) : ℝ) / (N : ℝ) < w j := by
        exact lt_of_not_ge (fun hh => Finset.notMem_empty j ((hw.2.1 j).mp hh))
      by_cases hw : w ∈ S
      · have hwi : w i = L + ((n + 2 : ℕ) : ℝ) / (N : ℝ) - (x + ∑ j, u j) := by
          simp only [w, e, gap_reflection_apply, Function.update_self, R,
            v, Fin.sum_insertNth]
        have hwj (j : Fin n) : w (i.succAbove j) = u j := by
          simp only [w, e, gap_reflection_apply, Function.update_of_ne (Fin.succAbove_ne i j),
            v, Fin.insertNth_apply_succAbove]
        have hu : u ∈ positiveSimplex n (L - x) := by
          refine ⟨fun j => ?_, ?_⟩
          · rw [← hwj]
            exact hw.1.1 _
          · have hh := hlarge hw i
            rw [hwi] at hh
            linarith only [hh]
        have hfactor (j : Fin (n + 1)) :
            Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * w j⌋ 1 : ℤ)) ≤ Real.sqrt 2 / Real.sqrt (w j) := by
          have htwo : (2 : ℝ) / (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (show 2 ≤ n + 2 by omega)
          have hh := sqrt_floor_le_half_power N _ (htwo.trans_lt (hlarge hw j))
          rw [Real.rpow_neg (hw.1.1 j).le, ← Real.sqrt_eq_rpow] at hh
          simpa only [div_eq_mul_inv] using hh
        have hfirst : Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * w i⌋ 1 : ℤ)) ≤
            Real.sqrt 2 / Real.sqrt (L - x - ∑ j, u j) := by
          apply (hfactor i).trans
          apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
            (Real.sqrt_pos.mpr (sub_pos.mpr hu.2))
          apply Real.sqrt_le_sqrt
          rw [hwi]
          have hp : 0 ≤ ((n + 2 : ℕ) : ℝ) / (N : ℝ) := by positivity
          linarith only [hp]
        have hp : (∏ j : Fin n, Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * w (i.succAbove j)⌋ 1 : ℤ))) ≤
            Real.sqrt 2 ^ n * ∏ j, 1 / Real.sqrt (u j) := by
          calc
            _ ≤ ∏ j : Fin n, Real.sqrt 2 / Real.sqrt (u j) :=
              Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
                (fun j _ => by simpa only [hwj] using hfactor (i.succAbove j))
            _ = _ := by simp only [div_eq_mul_inv, Finset.prod_mul_distrib,
                Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
        change S.indicator (flooredDensity (n + 1) N m) w ≤ _
        rw [Set.indicator_of_mem hw, flooredDensity, dite_eq_left hw.1,
          limitDensity, dite_eq_left hu]
        dsimp only [flooredWeight, limitWeight]
        rw [i.prod_univ_succAbove (fun j => Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * w j⌋ 1 : ℤ)))]
        calc
          _ ≤ ((Real.sqrt 2 / Real.sqrt (L - x - ∑ j, u j)) *
              (Real.sqrt 2 ^ n * ∏ j, 1 / Real.sqrt (u j))) * Real.sqrt (N : ℝ) :=
            mul_le_mul (mul_le_mul hfirst hp (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
              (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              (sqrt_factor_le_sqrt N _) (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by dsimp only [K]; rw [pow_succ]; ring
      · change S.indicator (flooredDensity (n + 1) N m) w ≤ _
        rw [Set.indicator_of_notMem hw]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK.le) (limit_density_nonneg _ _ _)
    -- The transformed strip has width (k+3)/N and the same Beta section.
    have hh := strip_integral_le n L hL M hM i (((n + 4 : ℕ) : ℝ) / (N : ℝ))
      (Real.sqrt (N : ℝ) * K) (by positivity) hN.le (by positivity) (fun v => f (e v)) hg hsupport hb
    refine ⟨(floored_density_integrable_impl _ _ _).integrableOn, ?_⟩
    rw [← integral_indicator hS, ← hmp.integral_comp' f]
    calc
      _ ≤ (Real.sqrt (N : ℝ) * K) * M * (((n + 4 : ℕ) : ℝ) / (N : ℝ)) := hh
      _ = (K * M * (n + 4)) / Real.sqrt (N : ℝ) := by
        rw [mul_assoc (Real.sqrt (N : ℝ)) K M, sqrt_mul_strip]
        push_cast
        rfl

/-- H `lem:int_conv`, Case 4, and KH-E50: exchange a large coordinate with
the terminal gap, then integrate the resulting two small coordinate strips. -/
theorem boundary_case_four_impl (k : ℕ) (hk : 2 ≤ k) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℤ, |endpointOffset L N m| ≤ 1 →
        ∀ A : Finset (Fin k), A.card = 1 →
          IntegrableOn (flooredDensity k N m) (boundaryCell k L N m A true) ∧
            (∫ v in boundaryCell k L N m A true, flooredDensity k N m v) ≤
              C / Real.sqrt (N : ℝ) := by
  classical
  let B : ℝ := Real.sqrt 2 * (2 * Real.sqrt (L + 2))
  have hR : 0 < L + 2 := by linarith only [hL]
  have hB : 0 < B := mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hR))
  let C : ℝ := ((k + 3 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * B ^ (k - 2)
  refine ⟨C, mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos hB _),
    Eventually.of_forall (fun N m hm A hA => ?_)⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j, hji⟩ := exists_ne i
  have hij : i ≠ j := Ne.symm hji
  let a : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
  let d : ℝ := ((k + 3 : ℕ) : ℝ) / (N : ℝ)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  -- Exchange a coordinate distinct from the unique small coordinate.
  let e := gapReflection k j (L + a)
  let S := boundaryCell k L N m {i} true
  let f := S.indicator (flooredDensity k N m)
  have hS : MeasurableSet S := measurable_boundary_cell _ _ _ _ _ _
  have hmp : MeasurePreserving e volume volume := gap_reflection_preserving _ _ _
  have hf : Integrable f volume := (floored_density_integrable_impl _ _ _).indicator hS
  have hfe : Integrable (fun v => f (e v)) volume := hmp.integrable_comp_of_integrable hf
  let g : Fin k → ℝ → ℝ := fun l => if l = j then
    (Set.Ioc 0 d).indicator (fun _ => Real.sqrt (N : ℝ)) else if l = i then
    (Set.Ioc 0 a).indicator (fun _ => Real.sqrt (N : ℝ)) else
    (Set.Ioc 0 (L + 2)).indicator (fun x => Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)))
  have hg (l : Fin k) : Integrable (g l) volume := by
    dsimp only [g]
    split
    · exact (constant_strip_integral d _ hd).1
    · split
      · exact (constant_strip_integral a _ ha).1
      · convert (half_power_integral (L + 2) hR).1.const_mul (Real.sqrt 2) using 1
        funext x
        exact Set.indicator_const_mul _ _ _ _
  have hgn (l : Fin k) (x : ℝ) : 0 ≤ g l x := by
    dsimp only [g]
    split
    · exact Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
    · split
      · exact Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
      · exact Set.indicator_nonneg (fun y hy => mul_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg hy.1.le _)) _
  have hprod : Integrable (fun v : Fin k → ℝ => ∏ l, g l (v l)) volume :=
    Integrable.fintype_prod_dep hg
  have hgi (l : Fin k) : (∫ x, g l x) =
      if l = j then Real.sqrt (N : ℝ) * d else if l = i then Real.sqrt (N : ℝ) * a else B := by
    dsimp only [g]
    split
    · exact (constant_strip_integral d _ hd).2
    · split
      · exact (constant_strip_integral a _ ha).2
      · rw [integral_indicator measurableSet_Ioc, integral_const_mul, (half_power_integral _ hR).2]
  -- The two small strips contribute two lengths; other factors separate.
  have hmass : (∫ v : Fin k → ℝ, ∏ l, g l (v l)) =
      (Real.sqrt (N : ℝ) * d) * (Real.sqrt (N : ℝ) * a) * B ^ (k - 2) := by
    rw [integral_fintype_prod_volume_eq_prod]
    have hi : i ∈ (Finset.univ : Finset (Fin k)).erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun l => ∫ x, g l x) (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) (fun l => ∫ x, g l x) hi,
      hgi j, hgi i, ite_eq_left rfl, ite_eq_right hij, ite_eq_left rfl]
    have he : ∏ l ∈ (Finset.univ.erase j).erase i, (∫ x, g l x) = B ^ (k - 2) := by
      have hcard : ((Finset.univ.erase j).erase i).card = k - 2 := by
        rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      calc
        _ = ∏ _l ∈ (Finset.univ.erase j).erase i, B := by
          apply Finset.prod_congr rfl
          intro l hl
          rw [hgi l, ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,
            ite_eq_right (Finset.mem_erase.mp hl).1]
        _ = _ := by rw [Finset.prod_const, hcard]
    rw [he]
    ring
  have hbound (v : Fin k → ℝ) : f (e v) ≤ Real.sqrt (N : ℝ) * ∏ l, g l (v l) := by
    let w := e v
    by_cases hw : w ∈ S
    · have heq (l : Fin k) (hl : l ≠ j) : w l = v l := by
        simp only [w, e, gap_reflection_apply, Function.update_of_ne hl]
      have hi : v i ∈ Set.Ioc 0 a := by
        rw [← heq i hij]
        exact ⟨hw.1.1 i, (hw.2.1 i).mpr (Finset.mem_singleton_self _)⟩
      have hj : v j ∈ Set.Ioc 0 d :=
        reflected_strip k (by omega) L N m hm j v hw.1 (hw.2.2.mpr rfl)
      have hfactor (l : Fin k) :
          Real.sqrt ((N : ℝ) / (max ⌊(N : ℝ) * w l⌋ 1 : ℤ)) ≤ g l (v l) := by
        dsimp only [g]
        by_cases hlj : l = j
        · subst l
          rw [ite_eq_left rfl, Set.indicator_of_mem hj]
          exact sqrt_factor_le_sqrt N _
        · rw [ite_eq_right hlj]
          by_cases hli : l = i
          · subst l
            rw [ite_eq_left rfl, Set.indicator_of_mem hi]
            exact sqrt_factor_le_sqrt N _
          · rw [ite_eq_right hli]
            have hv : v l ∈ Set.Ioc 0 (L + 2) := by
              rw [← heq l hlj]
              exact ⟨hw.1.1 l, (coordinate_lt_length_add_two k L N m hm w hw.1 l).le⟩
            rw [Set.indicator_of_mem hv, heq l hlj]
            apply sqrt_floor_le_half_power
            have hh : a < w l := lt_of_not_ge
              (fun hh => hli (Finset.mem_singleton.mp ((hw.2.1 l).mp hh)))
            rw [heq l hlj] at hh
            apply lt_of_le_of_lt _ hh
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (show 2 ≤ k + 1 by omega)
      change S.indicator (flooredDensity k N m) w ≤ _
      rw [Set.indicator_of_mem hw, flooredDensity, dite_eq_left hw.1]
      dsimp only [flooredWeight]
      calc
        _ ≤ (∏ l, g l (v l)) * Real.sqrt (N : ℝ) :=
          mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun l _ => hfactor l))
            (sqrt_factor_le_sqrt N _) (Real.sqrt_nonneg _)
            (Finset.prod_nonneg (fun l _ => hgn l (v l)))
        _ = _ := mul_comm _ _
    · change S.indicator (flooredDensity k N m) w ≤ _
      rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun l _ => hgn l (v l)))
  refine ⟨(floored_density_integrable_impl _ _ _).integrableOn, ?_⟩
  rw [← integral_indicator hS, ← hmp.integral_comp' f]
  calc
    _ ≤ ∫ v : Fin k → ℝ, Real.sqrt (N : ℝ) * ∏ l, g l (v l) :=
      integral_mono hfe (hprod.const_mul _) hbound
    _ = C / Real.sqrt (N : ℝ) := by
      rw [integral_const_mul, hmass]
      have hd' : Real.sqrt (N : ℝ) * d = ((k + 3 : ℕ) : ℝ) / Real.sqrt (N : ℝ) := by
        simpa only [mul_one, one_mul] using sqrt_mul_strip N 1 ((k + 3 : ℕ) : ℝ)
      have ha' : Real.sqrt (N : ℝ) * a = ((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) := by
        simpa only [mul_one, one_mul] using sqrt_mul_strip N 1 ((k + 1 : ℕ) : ℝ)
      rw [hd', ha']
      dsimp only [C]
      field_simp

private theorem floored_density_nonneg (k : ℕ) (N : ℕ+) (m : ℤ) (v : Fin k → ℝ) :
    0 ≤ flooredDensity k N m v := by
  unfold flooredDensity
  split
  · exact mul_nonneg (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · exact le_rfl

private theorem boundary_cell_tendsto (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1)
    (A : Finset (Fin k)) (b : Bool) (hab : (A, b) ≠ (∅, false)) :
    (∀ N : ℕ+, IntegrableOn (flooredDensity k N (m N)) (boundaryCell k L N (m N) A b)) ∧
      Tendsto (fun N : ℕ+ => ∫ v in boundaryCell k L N (m N) A b,
        flooredDensity k N (m N) v) atTop (nhds 0) := by
  refine ⟨fun N => (floored_density_integrable_impl _ _ _).integrableOn, ?_⟩
  have hnn (N : ℕ+) : 0 ≤ ∫ v in boundaryCell k L N (m N) A b, flooredDensity k N (m N) v :=
    integral_nonneg (floored_density_nonneg k N (m N))
  have hpow (p : ℝ) (hp : 0 < p) :
      Tendsto (fun N : ℕ+ => (N : ℝ) ^ (-p)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hp).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  have hroot (C : ℝ) : Tendsto (fun N : ℕ+ => C / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
    have ht := (hpow (1 / 2) (by norm_num)).const_mul C
    simp only [mul_zero] at ht
    convert ht using 1
    funext N
    rw [Real.rpow_neg (show (0 : ℝ) ≤ N by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hsmall (C : ℝ) (he : ∀ᶠ N : ℕ+ in atTop,
      (∫ v in boundaryCell k L N (m N) A b, flooredDensity k N (m N) v) ≤ C / Real.sqrt (N : ℝ)) :
      Tendsto (fun N : ℕ+ => ∫ v in boundaryCell k L N (m N) A b, flooredDensity k N (m N) v)
        atTop (nhds 0) := squeeze_zero' (Eventually.of_forall hnn) he (hroot C)
  by_cases hall : A = Finset.univ ∧ b = true
  · obtain ⟨rfl, rfl⟩ := hall
    apply tendsto_const_nhds.congr'
    filter_upwards [all_small_cell_eventually_empty_impl k L hL] with N hN
    rw [hN (m N), setIntegral_empty]
  by_cases htwo : 2 ≤ A.card
  · obtain ⟨C, _, he⟩ := boundary_case_one_impl k L hL A.card htwo
      (by simpa only [Finset.card_univ, Fintype.card_fin] using A.card_le_univ)
    have hp : 0 < ((A.card : ℝ) - 1) / 2 := by
      have hc : (2 : ℝ) ≤ A.card := by exact_mod_cast htwo
      linarith only [hc]
    have ht := (hpow _ hp).const_mul C
    simp only [mul_zero] at ht
    apply squeeze_zero' (Eventually.of_forall hnn) _ ht
    filter_upwards [he] with N hN
    simpa only [neg_div] using (hN (m N) (hm N) A rfl b).2
  by_cases hone : A.card = 1
  · have hk : 0 < k := by
      have hc : A.card ≤ k := by simpa only [Finset.card_univ, Fintype.card_fin] using A.card_le_univ
      omega
    cases b with
    | false =>
      obtain ⟨C, _, he⟩ := boundary_case_two_impl k hk L hL
      apply hsmall C
      filter_upwards [he] with N hN
      exact (hN (m N) (hm N) A hone).2
    | true =>
      have hlt : A.card < k := by
        have hne : A ≠ Finset.univ := fun hh => hall ⟨hh, rfl⟩
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      obtain ⟨C, _, he⟩ := boundary_case_four_impl k (by omega) L hL
      apply hsmall C
      filter_upwards [he] with N hN
      exact (hN (m N) (hm N) A hone).2
  have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
  subst A
  have hb : b = true := by cases b <;> simp_all
  subst b
  have hk : 0 < k := by
    by_contra hh
    have hk0 : k = 0 := by omega
    subst k
    exact hall ⟨by ext i; exact Fin.elim0 i, rfl⟩
  obtain ⟨C, _, he⟩ := boundary_case_three_impl k hk L hL
  apply hsmall C
  filter_upwards [he] with N hN
  exact (hN (m N) (hm N)).2

private theorem cell_unique (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ)
    (p q : Finset (Fin k) × Bool) (v : Fin k → ℝ)
    (hp : v ∈ boundaryCell k L N m p.1 p.2) (hq : v ∈ boundaryCell k L N m q.1 q.2) : p = q := by
  rcases p with ⟨A, b⟩
  rcases q with ⟨B, c⟩
  apply Prod.ext
  · ext i
    exact (hp.2.1 i).symm.trans (hq.2.1 i)
  · have hb := hp.2.2.symm.trans hq.2.2
    cases b <;> cases c <;> simp_all

private theorem cell_interior (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ)
    (p : Finset (Fin k) × Bool) (v : Fin k → ℝ)
    (hp : v ∈ boundaryCell k L N m p.1 p.2) :
    v ∈ interiorSimplex k L N ↔ p = (∅, false) := by
  rcases p with ⟨A, b⟩
  constructor
  · intro hv
    apply Prod.ext
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (not_le.mpr (hv.1 i)) ((hp.2.1 i).mpr hi)
    · have hn : ¬b = true := fun hh => (not_le.mpr hv.2) (hp.2.2.mpr hh)
      cases b <;> simp_all
  · intro he
    rw [he] at hp
    exact ⟨fun i => lt_of_not_ge (fun hh => Finset.notMem_empty i ((hp.2.1 i).mp hh)),
      lt_of_not_ge (fun hh => Bool.noConfusion (hp.2.2.mp hh))⟩

private theorem boundary_partition (k : ℕ) (L : ℝ) (N : ℕ+) (m : ℤ) :
    boundarySimplex k L N m = ⋃ p ∈ (Finset.univ.erase ((∅ : Finset (Fin k)), false)),
      boundaryCell k L N m p.1 p.2 := by
  classical
  ext v
  constructor
  · intro hv
    let A := Finset.univ.filter (fun i : Fin k => v i ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ))
    let b := decide (L - ∑ i : Fin k, v i ≤ 2 / (N : ℝ))
    have hc : v ∈ boundaryCell k L N m A b := by
      refine ⟨hv.1, fun i => ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      · simp only [b, decide_eq_true_eq]
    have hne : (A, b) ≠ (∅, false) := fun hh => hv.2 ((cell_interior k L N m (A, b) v hc).mpr hh)
    exact Set.mem_iUnion.mpr ⟨(A, b), Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hc⟩⟩
  · intro hv
    rcases Set.mem_iUnion.mp hv with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨hp, hv⟩
    exact ⟨hv.1, fun hi => (Finset.mem_erase.mp hp).1 ((cell_interior k L N m p v hv).mp hi)⟩

/-- H `lem:int_conv`: the finite boundary partition has vanishing total mass,
by the four case estimates and the empty all-small cell. -/
theorem boundary_integral_tendsto_zero_impl (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, IntegrableOn (flooredDensity k N (m N)) (boundarySimplex k L N (m N))) ∧
      Tendsto (fun N : ℕ+ => ∫ v in boundarySimplex k L N (m N), flooredDensity k N (m N) v)
        atTop (nhds 0) := by
  classical
  let J := Finset.univ.erase ((∅ : Finset (Fin k)), false)
  have he (N : ℕ+) : (∫ v in boundarySimplex k L N (m N), flooredDensity k N (m N) v) =
      ∑ p ∈ J, ∫ v in boundaryCell k L N (m N) p.1 p.2, flooredDensity k N (m N) v := by
    rw [boundary_partition]
    apply integral_biUnion_finset J (fun p _ => measurable_boundary_cell _ _ _ _ _ _) _
      (fun _ _ => (floored_density_integrable_impl _ _ _).integrableOn)
    intro p _ q _ hpq
    exact Set.disjoint_left.mpr (fun v hp hq => hpq (cell_unique k L N (m N) p q v hp hq))
  refine ⟨fun N => (floored_density_integrable_impl _ _ _).integrableOn, ?_⟩
  -- Sum the four case limits over the finite disjoint partition.
  have ht := tendsto_finsetSum J (fun p hp => (boundary_cell_tendsto k L hL m hm p.1 p.2
    (Finset.mem_erase.mp hp).1).2)
  simpa only [← he, Finset.sum_const_zero] using ht

/-- H `lem:int_conv`: add the vanishing boundary integrals to the interior
limit, retaining integrability for every positive integer scale. -/
theorem floored_simplex_integral_tendsto_impl (k : ℕ) (L : ℝ) (hL : 0 < L)
    (m : ℕ+ → ℤ) (hm : ∀ N, |endpointOffset L N (m N)| ≤ 1) :
    (∀ N : ℕ+, Integrable (flooredDensity k N (m N)) volume) ∧
      Integrable (limitDensity k L) volume ∧
      Tendsto (fun N : ℕ+ => ∫ v, flooredDensity k N (m N) v)
        atTop (nhds (∫ v, limitDensity k L v)) := by
  obtain ⟨_, hlim, hi⟩ := interior_integral_tendsto_impl k L hL m hm
  obtain ⟨_, hb⟩ := boundary_integral_tendsto_zero_impl k L hL m hm
  have he (N : ℕ+) : (∫ v, flooredDensity k N (m N) v) =
      (∫ v in interiorSimplex k L N, flooredDensity k N (m N) v) +
        ∫ v in boundarySimplex k L N (m N), flooredDensity k N (m N) v := by
    have hs : MeasurableSet (interiorSimplex k L N) := by
      have hc : MeasurableSet {v : Fin k → ℝ | ∀ i, ((k + 1 : ℕ) : ℝ) / (N : ℝ) < v i} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
      exact hc.inter (measurableSet_lt measurable_const (measurable_const.sub
        (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))))
    have hf := floored_density_integrable_impl k N (m N)
    have hdecomp := integral_add_compl hs hf
    have hboundary : (∫ v in (interiorSimplex k L N)ᶜ, flooredDensity k N (m N) v) =
        ∫ v in boundarySimplex k L N (m N), flooredDensity k N (m N) v := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.compl
        (show boundarySimplex k L N (m N) ⊆ (interiorSimplex k L N)ᶜ from fun _ hv => hv.2)
      intro v hv
      have hn : v ∉ flooredSimplex k N (m N) := fun hh => hv.2 ⟨hh, hv.1⟩
      simp only [flooredDensity, dite_eq_right hn]
    rw [hboundary] at hdecomp
    exact hdecomp.symm
  refine ⟨fun N => floored_density_integrable_impl _ _ _, hlim, ?_⟩
  have ht := hi.add hb
  simpa only [add_zero, ← he] using ht

end PathLaws.FlooredSimplex

end
