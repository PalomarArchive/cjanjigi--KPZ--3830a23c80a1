module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Order.Fin.Tuple
public import PathLaws.Frozen.KH.PoissonSimplex.DirichletWeight
public import PathLaws.Frozen.KH.PoissonSimplex.SimplexMeasure
public import PathLaws.Frozen.KH.PoissonSimplex.MonomialWeight

/-!
# Dirichlet integration on an ordered simplex

H `eq:Dir_int` reduces the simplex integral to Dirichlet integration in the gaps.
We implement that computation by last-coordinate sections and Beta induction.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PathLaws.Simplex

private theorem beta_unit (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ (s - 1) * (1 - u) ^ (t - 1)) (Set.Ioo 0 1) ∧
    (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (s - 1) * (1 - u) ^ (t - 1)) =
      Real.Gamma s * Real.Gamma t / Real.Gamma (s + t) := by
  -- Restrict the complex Beta integral to positive real parameters.
  have hc := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (t : ℂ)) hs ht
  have he (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      (u : ℂ) ^ ((s : ℂ) - 1) * (1 - (u : ℂ)) ^ ((t : ℂ) - 1) =
      ((u ^ (s - 1) * (1 - u) ^ (t - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_pos.mpr hu.2).le]
    push_cast
    rfl
  have hci := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hc
  have hi : IntegrableOn (fun u : ℝ => u ^ (s - 1) * (1 - u) ^ (t - 1)) (Set.Ioo 0 1) := by
    apply hci.re.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [he u hu]
    rfl
  refine ⟨hi, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = Complex.betaIntegral (s : ℂ) (t : ℂ) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => (he u hu).symm)
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hs ht]
      simp only [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul]

private theorem beta_interval (x y s t : ℝ) (hxy : x < y) (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => (u - x) ^ (s - 1) * (y - u) ^ (t - 1)) (Set.Ioo x y) ∧
    (∫ u in Set.Ioo x y, (u - x) ^ (s - 1) * (y - u) ^ (t - 1)) =
      (y - x) ^ (s + t - 1) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
  -- Rescale the unit interval by u ↦ (u - x) / (y - x).
  have hL : 0 < y - x := sub_pos.mpr hxy
  obtain ⟨hi, hv⟩ := beta_unit s t hs ht
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hi
  have hscale := (hi'.comp_mul_left (c := (y - x)⁻¹)).comp_sub_right x
  simp only [zero_div, one_div, inv_inv, zero_add] at hscale
  have hscale' : IntervalIntegrable
      (fun u : ℝ => ((y - x)⁻¹ * (u - x)) ^ (s - 1) *
        (1 - (y - x)⁻¹ * (u - x)) ^ (t - 1)) volume x y := by
    convert hscale using 1; ring
  have he (u : ℝ) (hu : u ∈ Set.Ioo x y) :
      (u - x) ^ (s - 1) * (y - u) ^ (t - 1) =
        (y - x) ^ (s - 1) * (y - x) ^ (t - 1) *
          (((y - x)⁻¹ * (u - x)) ^ (s - 1) *
            (1 - (y - x)⁻¹ * (u - x)) ^ (t - 1)) := by
    have h1 : 0 ≤ (y - x)⁻¹ * (u - x) := mul_nonneg (inv_nonneg.mpr hL.le) (sub_pos.mpr hu.1).le
    have h2 : 0 ≤ 1 - (y - x)⁻¹ * (u - x) := by
      rw [← div_eq_inv_mul, sub_nonneg, div_le_one hL]
      linarith only [hu.2]
    rw [mul_mul_mul_comm, ← Real.mul_rpow hL.le h1, ← Real.mul_rpow hL.le h2]
    congr 2
    · field_simp
    · field_simp
      ring
  have hint : IntegrableOn (fun u : ℝ => (u - x) ^ (s - 1) * (y - u) ^ (t - 1)) (Set.Ioo x y) := by
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hxy.le).mp
      (hscale'.const_mul ((y - x) ^ (s - 1) * (y - x) ^ (t - 1)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (he u hu).symm
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]
  -- The affine substitution contributes one additional factor of length.
  have hv' : (∫ u in Set.Ioo x y,
      ((y - x)⁻¹ * (u - x)) ^ (s - 1) * (1 - (y - x)⁻¹ * (u - x)) ^ (t - 1)) =
      (y - x) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxy.le,
      intervalIntegral.integral_comp_sub_right
        (fun u : ℝ => ((y - x)⁻¹ * u) ^ (s - 1) * (1 - (y - x)⁻¹ * u) ^ (t - 1))]
    rw [intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => u ^ (s - 1) * (1 - u) ^ (t - 1)) (inv_ne_zero hL.ne')]
    simp only [inv_inv, sub_self, mul_zero, inv_mul_cancel₀ hL.ne', smul_eq_mul]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, hv]
  rw [hv', ← mul_assoc, ← Real.rpow_add hL]
  have hp : (y - x) ^ (s - 1 + (t - 1)) * (y - x) = (y - x) ^ (s + t - 1) := by
    calc
      _ = (y - x) ^ (s - 1 + (t - 1)) * (y - x) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring
  rw [hp]

private theorem endpoints_snoc (k : ℕ) (x y z : ℝ) (v : Fin k → ℝ) :
    withEndpoints (k + 1) x y (Fin.snoc v z) = Fin.snoc (withEndpoints k x z v) y := by
  simp only [withEndpoints, Fin.cons_snoc_eq_snoc_cons]

private theorem snoc_mem (k : ℕ) (x y z : ℝ) (v : Fin k → ℝ) :
    Fin.snoc v z ∈ orderedSimplex (k + 1) x y ↔
      z ∈ Set.Ioo x y ∧ v ∈ orderedSimplex k x z := by
  change StrictMono (withEndpoints (k + 1) x y (Fin.snoc v z)) ↔ _
  rw [endpoints_snoc]
  constructor
  · intro h
    have hv : StrictMono (withEndpoints k x z v) := by
      intro i j hij
      simpa only [Fin.snoc_castSucc] using h (Fin.castSucc_lt_castSucc_iff.mpr hij)
    refine ⟨⟨?_, ?_⟩, hv⟩
    · simpa [withEndpoints] using hv (show (0 : Fin (k + 2)) < Fin.last (k + 1) from Nat.zero_lt_succ k)
    · simpa [withEndpoints] using h (Fin.castSucc_lt_last (Fin.last (k + 1)))
  · rintro ⟨hz, hv⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [withEndpoints] using hz.2
    · simpa only [Fin.snoc_castSucc, Fin.succ_castSucc] using hv j.castSucc_lt_succ

private theorem continuous_endpoints (k : ℕ) (x y : ℝ) (i : Fin (k + 2)) :
    Continuous (fun v : Fin k → ℝ => withEndpoints k x y v i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · simp only [withEndpoints, Fin.cons_succ]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Fin k → ℝ => y))
      · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun v : Fin k → ℝ => v j))

private theorem measurable_simplex (k : ℕ) (x y : ℝ) : MeasurableSet (orderedSimplex k x y) := by
  simp only [orderedSimplex, StrictMono, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (continuous_endpoints k x y i).measurable (continuous_endpoints k x y j).measurable

private theorem product_snoc (k : ℕ) (x y z : ℝ) (a : Fin (k + 2) → ℝ) (v : Fin k → ℝ) :
    (∏ i : Fin (k + 2),
      (withEndpoints (k + 1) x y (Fin.snoc v z) i.succ -
        withEndpoints (k + 1) x y (Fin.snoc v z) i.castSucc) ^ (a i - 1)) =
      (∏ i : Fin (k + 1),
        (withEndpoints k x z v i.succ - withEndpoints k x z v i.castSucc) ^ (a i.castSucc - 1)) *
        (y - z) ^ (a (Fin.last (k + 1)) - 1) := by
  rw [Fin.prod_univ_castSucc]
  simp only [endpoints_snoc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last,
    Fin.snoc_last]
  simp only [withEndpoints, Fin.cons_succ, Fin.cons_last, Fin.snoc_last]

private theorem ambient_integral (k : ℕ) (x y : ℝ) (hxy : x < y)
    (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun v : Fin k → ℝ => ∏ i : Fin (k + 1),
      (withEndpoints k x y v i.succ - withEndpoints k x y v i.castSucc) ^ (a i - 1))
      (orderedSimplex k x y) ∧
    (∫ v in orderedSimplex k x y, ∏ i : Fin (k + 1),
      (withEndpoints k x y v i.succ - withEndpoints k x y v i.castSucc) ^ (a i - 1)) =
      (y - x) ^ ((∑ i, a i) - 1) * (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i) := by
  induction k generalizing x y with
  | zero =>
    -- The empty tuple has mass one, leaving a single endpoint gap.
    have hset : orderedSimplex 0 x y = Set.univ := by
      ext v
      simp [orderedSimplex, Fin.strictMono_iff_lt_succ, withEndpoints, Fin.snoc, hxy]
    have hg : Real.Gamma (a 0) ≠ 0 := (Real.Gamma_pos_of_pos (ha 0)).ne'
    simp [hset, withEndpoints, Fin.snoc, volume_pi, Measure.pi_empty_univ, measureReal_def, hg]
  | succ k ih =>
    let b : Fin (k + 1) → ℝ := fun i => a i.castSucc
    let S : ℝ := ∑ i, b i
    let C : ℝ := (∏ i, Real.Gamma (b i)) / Real.Gamma S
    have hS : 0 < S := Finset.sum_pos (fun i _ => ha i.castSucc) Finset.univ_nonempty
    let F : (Fin (k + 1) → ℝ) → ℝ := (orderedSimplex (k + 1) x y).indicator
      (fun v => ∏ i : Fin (k + 2),
        (withEndpoints (k + 1) x y v i.succ - withEndpoints (k + 1) x y v i.castSucc) ^ (a i - 1))
    -- Split off the last coordinate using the product-volume equivalence.
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
    have he (p : ℝ × (Fin k → ℝ)) : e p = Fin.snoc p.2 p.1 := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_last', Equiv.coe_fn_mk]
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure ℝ)) (Fin.last k)).symm
    -- A section is the smaller simplex multiplied by its final gap.
    have hsection (z : ℝ) :
        (fun v : Fin k → ℝ => F (Fin.snoc v z)) =
          (Set.Ioo x y).indicator (fun z => (orderedSimplex k x z).indicator
            (fun v => (∏ i : Fin (k + 1),
              (withEndpoints k x z v i.succ - withEndpoints k x z v i.castSucc) ^ (b i - 1)) *
                (y - z) ^ (a (Fin.last (k + 1)) - 1))) z := by
      funext v
      by_cases hz : z ∈ Set.Ioo x y
      · rw [Set.indicator_of_mem hz]
        by_cases hv : v ∈ orderedSimplex k x z
        · simp only [F, Set.indicator_of_mem ((snoc_mem k x y z v).mpr ⟨hz, hv⟩),
            Set.indicator_of_mem hv, product_snoc, b]
        · simp only [F, Set.indicator_of_notMem hv,
            Set.indicator_of_notMem (fun h => hv ((snoc_mem k x y z v).mp h).2)]
      · simp only [F, Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun h => hz ((snoc_mem k x y z v).mp h).1)]
        rfl
    -- Induction supplies integrability and the mass of each nonempty section.
    have hinner (z : ℝ) : Integrable (fun v : Fin k → ℝ => F (Fin.snoc v z)) := by
      rw [hsection]
      by_cases hz : z ∈ Set.Ioo x y
      · rw [Set.indicator_of_mem hz]
        exact (integrable_indicator_iff (measurable_simplex k x z)).mpr
          ((ih x z hz.1 b (fun i => ha i.castSucc)).1.mul_const _)
      · simp only [Set.indicator_of_notMem hz]
        exact integrable_zero _ _ _
    have hvalue (z : ℝ) : (∫ v : Fin k → ℝ, F (Fin.snoc v z)) =
        (Set.Ioo x y).indicator (fun z => C * ((z - x) ^ (S - 1) *
          (y - z) ^ (a (Fin.last (k + 1)) - 1))) z := by
      rw [hsection]
      by_cases hz : z ∈ Set.Ioo x y
      · simp only [Set.indicator_of_mem hz]
        rw [integral_indicator (measurable_simplex k x z),
          integral_mul_const, (ih x z hz.1 b (fun i => ha i.castSucc)).2]
        dsimp only [C, S]
        ring
      · simp only [Set.indicator_of_notMem hz]
        exact integral_zero _ _
    -- Nonnegativity identifies the norm integral needed for Fubini.
    have hnonneg (v : Fin (k + 1) → ℝ) : 0 ≤ F v := by
      by_cases hv : v ∈ orderedSimplex (k + 1) x y
      · rw [show F v = _ from Set.indicator_of_mem hv _]
        exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg
          (sub_pos.mpr (hv i.castSucc_lt_succ)).le _
      · rw [show F v = 0 from Set.indicator_of_notMem hv _]
    have hmeas : Measurable F := by
      apply Measurable.indicator _ (measurable_simplex (k + 1) x y)
      apply Finset.measurable_prod
      intro i _
      apply Measurable.pow_const
      exact ((continuous_endpoints (k + 1) x y i.succ).measurable.sub
        (continuous_endpoints (k + 1) x y i.castSucc).measurable)
    -- The remaining one-dimensional integral is the scaled Beta integral.
    obtain ⟨hbeta, vbeta⟩ := beta_interval x y S (a (Fin.last (k + 1))) hxy hS (ha _)
    have hout : Integrable (fun z : ℝ => ∫ v : Fin k → ℝ, F (Fin.snoc v z)) := by
      simp_rw [hvalue]
      exact (integrable_indicator_iff measurableSet_Ioo).mpr (hbeta.const_mul C)
    have hp : Integrable (fun p : ℝ × (Fin k → ℝ) => F (Fin.snoc p.2 p.1))
        (volume.prod volume) := by
      apply (integrable_prod_iff ?_).mpr
      · refine ⟨Filter.Eventually.of_forall hinner, ?_⟩
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hout
      · have hm := hmeas.comp hmp.measurable
        simpa only [Function.comp_def, he] using hm.aestronglyMeasurable
    -- Transport integrability back before applying Fubini to the mass.
    have hF : Integrable F := by
      apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
      simpa only [Function.comp_def, he] using hp
    refine ⟨(integrable_indicator_iff (measurable_simplex (k + 1) x y)).mp hF, ?_⟩
    calc
      _ = ∫ v, F v := (integral_indicator (measurable_simplex (k + 1) x y)).symm
      _ = ∫ p : ℝ × (Fin k → ℝ), F (Fin.snoc p.2 p.1) ∂volume.prod volume := by
        simpa only [he] using (hmp.integral_comp' F).symm
      _ = ∫ z : ℝ, ∫ v : Fin k → ℝ, F (Fin.snoc v z) := integral_prod _ hp
      _ = C * ((y - x) ^ (S + a (Fin.last (k + 1)) - 1) *
          (Real.Gamma S * Real.Gamma (a (Fin.last (k + 1))) /
            Real.Gamma (S + a (Fin.last (k + 1))))) := by
        simp_rw [hvalue]
        rw [integral_indicator measurableSet_Ioo, integral_const_mul, vbeta]
      _ = _ := by
        rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        change C * ((y - x) ^ (S + a (Fin.last (k + 1)) - 1) *
          (Real.Gamma S * Real.Gamma (a (Fin.last (k + 1))) /
            Real.Gamma (S + a (Fin.last (k + 1))))) =
          (y - x) ^ (S + a (Fin.last (k + 1)) - 1) *
            ((∏ i, Real.Gamma (b i)) * Real.Gamma (a (Fin.last (k + 1)))) /
              Real.Gamma (S + a (Fin.last (k + 1)))
        dsimp only [C]
        field_simp [(Real.Gamma_pos_of_pos hS).ne']

/-- H `eq:Dir_int`: the Dirichlet mass on an ordered simplex, computed by
last-coordinate Beta integration. -/
theorem dirichlet_integral_impl (k : ℕ) (x y : ℝ) (hxy : x < y)
    (a : Fin (k + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (dirichletWeight k x y a) (simplexMeasure k x y) ∧
      (∫ v, dirichletWeight k x y a v ∂simplexMeasure k x y) =
        (y - x) ^ ((∑ i : Fin (k + 1), a i) - 1) *
          (∏ i : Fin (k + 1), Real.Gamma (a i)) /
            Real.Gamma (∑ i : Fin (k + 1), a i) := by
  -- The frozen measure is precisely the comap of restricted volume.
  have h := ambient_integral k x y hxy a ha
  refine ⟨?_, ?_⟩
  · exact (integrableOn_iff_comap_subtypeVal (measurable_simplex k x y)).mp h.1
  · calc
      _ = ∫ v in orderedSimplex k x y, ∏ i : Fin (k + 1),
          (withEndpoints k x y v i.succ - withEndpoints k x y v i.castSucc) ^ (a i - 1) :=
        integral_subtype_comap (measurable_simplex k x y) _
      _ = _ := h.2

/-- H `eq:Dir_int`: fixing the last coordinate leaves a lower-dimensional
Dirichlet integral times the power of the final gap. This section formula is
also used when restricting the last coordinate to a boundary strip. -/
theorem dirichlet_integral_last_section (k : ℕ) (x y z : ℝ) (hz : z ∈ Set.Ioo x y)
    (a : Fin (k + 2) → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (fun v : orderedSimplex k x z => ∏ i : Fin (k + 2),
      (withEndpoints (k + 1) x y (Fin.snoc v.val z) i.succ -
        withEndpoints (k + 1) x y (Fin.snoc v.val z) i.castSucc) ^ (a i - 1))
        (simplexMeasure k x z) ∧
    (∫ v : orderedSimplex k x z, ∏ i : Fin (k + 2),
      (withEndpoints (k + 1) x y (Fin.snoc v.val z) i.succ -
        withEndpoints (k + 1) x y (Fin.snoc v.val z) i.castSucc) ^ (a i - 1)
        ∂simplexMeasure k x z) =
      ((z - x) ^ ((∑ i : Fin (k + 1), a i.castSucc) - 1) *
        (∏ i : Fin (k + 1), Real.Gamma (a i.castSucc)) /
          Real.Gamma (∑ i : Fin (k + 1), a i.castSucc)) *
            (y - z) ^ (a (Fin.last (k + 1)) - 1) := by
  -- Separate the final gap and apply the lower-dimensional mass formula.
  have h := dirichlet_integral_impl k x z hz.1 (fun i => a i.castSucc)
    (fun i => ha i.castSucc)
  simp_rw [product_snoc]
  change Integrable (fun v => dirichletWeight k x z (fun i => a i.castSucc) v *
      (y - z) ^ (a (Fin.last (k + 1)) - 1)) (simplexMeasure k x z) ∧ _
  refine ⟨h.1.mul_const _, ?_⟩
  rw [integral_mul_const]
  exact congrArg (fun r => r * (y - z) ^ (a (Fin.last (k + 1)) - 1)) h.2

/-- H `eq:Dir_int`: integer exponents specialize the Dirichlet mass to factorials. -/
theorem monomial_integral_impl (k : ℕ) (x y : ℝ) (hxy : x < y)
    (p : Fin (k + 1) → ℕ) :
    Integrable (monomialWeight k x y p) (simplexMeasure k x y) ∧
      (∫ v, monomialWeight k x y p v ∂simplexMeasure k x y) =
        (y - x) ^ ((∑ i : Fin (k + 1), p i) + k) *
          (∏ i : Fin (k + 1), (p i).factorial : ℕ) /
            (((∑ i : Fin (k + 1), p i) + k).factorial : ℝ) := by
  -- Integer powers are the Dirichlet parameters shifted by one.
  have ha (i : Fin (k + 1)) : 0 < (p i : ℝ) + 1 := by positivity
  have h := dirichlet_integral_impl k x y hxy (fun i => (p i : ℝ) + 1) ha
  have hw : dirichletWeight k x y (fun i => (p i : ℝ) + 1) = monomialWeight k x y p := by
    funext v
    simp only [dirichletWeight, monomialWeight, add_sub_cancel_right, Real.rpow_natCast]
  rw [hw] at h
  -- The sum of parameters gives the dimension shift in the factorial.
  have hs : (∑ i : Fin (k + 1), ((p i : ℝ) + 1)) =
      (((∑ i : Fin (k + 1), p i) + k : ℕ) : ℝ) + 1 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
    ring
  -- Gamma at a positive integer is the preceding factorial.
  simpa only [hs, Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast,
    Nat.cast_prod] using h

end PathLaws.Simplex

end
