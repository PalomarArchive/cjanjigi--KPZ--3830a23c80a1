module

public import PathLaws.Queues.Basic

@[expose] public section

/-! # Ordered-simplex formula for right-nested exponential queues

Source: H, `lem:pQalt`, `Did`, `Did2`. The proof follows right-nested induction
and slicing of the nonnegative simplex integral. The induction establishes the
integral guards for all intermediate iterates as well.
-/

open MeasureTheory Set

namespace PathLaws.Queues

/-- H, `Did`: the simplex weight is continuous and everywhere positive. -/
theorem simplexWeight_continuous_pos (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath) :
    Continuous (simplexWeight β Y) ∧ ∀ x, 0 < simplexWeight β Y x := by
  constructor
  · exact continuous_finsetProd _ (fun i _ =>
      (continuous_queueWeight β (Y i.castSucc) (Y i.succ)).comp (continuous_apply i))
  · intro x
    exact Finset.prod_pos (fun i _ => Real.exp_pos _)

/-- H, `Did`: finiteness supplies all the simplex guards, including positivity. -/
theorem simplex_integrals_of_integrable (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 1) → PinnedPath)
    (hfin : ∀ y : ℝ, IntegrableOn (simplexWeight β Y) (orderedSimplex n y)) :
    simplex_integrals β Y := by
  obtain ⟨hc, hp⟩ := simplexWeight_continuous_pos β Y
  refine ⟨hc.measurable, fun y => ⟨(ordered_simplex_open_nonempty n y).1.measurableSet,
    hfin y, ?_⟩⟩
  have hs : Function.support (simplexWeight β Y) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (hp x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (hfin y), hs,
    Measure.restrict_apply_univ]
  exact (ordered_simplex_open_nonempty n y).1.measure_pos volume
    (ordered_simplex_open_nonempty n y).2

/-- H, `Did`: split off the largest coordinate of the ordered simplex. -/
theorem cons_mem_orderedSimplex {n : ℕ} (t y : ℝ) (x : Fin n → ℝ) :
    Fin.cons t x ∈ orderedSimplex (n + 1) y ↔
      t < y ∧ x ∈ orderedSimplex n t := by
  constructor
  · rintro ⟨hb, ha⟩
    refine ⟨hb 0, (fun i => ?_), fun i j hij => ?_⟩
    · exact ha (Fin.succ_pos i)
    · exact ha (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨ht, hx, ha⟩
    constructor
    · intro i
      refine Fin.cases ht (fun j => (hx j).trans ht) i
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j hij
        have hj : j ≠ 0 := by intro h; subst j; exact (Fin.not_lt_zero 0) hij
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        exact hx j'
      · intro j
        refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' h => ?_) j
        exact ha (Fin.succ_lt_succ_iff.mp h)

/-- H, `Did`: the weight factors into its first coordinate and the tail weight. -/
theorem simplexWeight_cons (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 2) → PinnedPath) (t : ℝ) (x : Fin n → ℝ) :
    simplexWeight β Y (Fin.cons t x) =
      queueWeight β (Y 0) (Y 1) t * simplexWeight β (fun i => Y i.succ) x := by
  unfold simplexWeight queueWeight
  rw [Fin.prod_univ_succ]
  rfl

/-- H, `Did`: Tonelli's slicing step, with finiteness obtained from the outer integral. -/
theorem simplexIntegral_succ (β : PositiveTemperature) {n : ℕ}
    (Y : Fin (n + 2) → PinnedPath)
    (hi : ∀ t : ℝ, IntegrableOn (simplexWeight β (fun i => Y i.succ))
      (orderedSimplex n t)) (y : ℝ)
    (hg : IntegrableOn (fun t => queueWeight β (Y 0) (Y 1) t *
      ∫ x in orderedSimplex n t, simplexWeight β (fun i => Y i.succ) x) (Iic y)) :
    IntegrableOn (simplexWeight β Y) (orderedSimplex (n + 1) y) ∧
      (∫ x in orderedSimplex (n + 1) y, simplexWeight β Y x) =
        ∫ t in Iic y, queueWeight β (Y 0) (Y 1) t *
          ∫ x in orderedSimplex n t, simplexWeight β (fun i => Y i.succ) x := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ 0
  let f := (orderedSimplex (n + 1) y).indicator (simplexWeight β Y)
  let F : ℝ × (Fin n → ℝ) → ℝ := fun z => f (e.symm z)
  have hmeas : StronglyMeasurable F :=
    (((simplexWeight_continuous_pos β Y).1.stronglyMeasurable).indicator
      (ordered_simplex_open_nonempty (n + 1) y).1.measurableSet).comp_measurable
        e.symm.measurable
  have hcons (t : ℝ) (x : Fin n → ℝ) : e.symm (t, x) = Fin.cons t x := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
  -- Sections of the simplex are precisely smaller simplices below the first coordinate.
  have hslice (t : ℝ) : (fun x => F (t, x)) =
      if t < y then (orderedSimplex n t).indicator
        (fun x => queueWeight β (Y 0) (Y 1) t * simplexWeight β (fun i => Y i.succ) x)
      else 0 := by
    funext x
    dsimp [F, f]
    rw [hcons]
    by_cases ht : t < y <;> by_cases hx : x ∈ orderedSimplex n t <;>
      simp only [indicator_apply, cons_mem_orderedSimplex, ht, hx, and_self, and_false,
        false_and, ite_true, ite_false, Pi.zero_apply, simplexWeight_cons]
  have hsection (t : ℝ) : Integrable (fun x => F (t, x)) := by
    rw [hslice]
    split_ifs
    · exact (integrable_indicator_iff
        (ordered_simplex_open_nonempty n t).1.measurableSet).mpr ((hi t).const_mul _)
    · exact integrable_zero _ _ _
  have hint (t : ℝ) : (∫ x, F (t, x)) =
      (Iio y).indicator (fun t => queueWeight β (Y 0) (Y 1) t *
        ∫ x in orderedSimplex n t, simplexWeight β (fun i => Y i.succ) x) t := by
    rw [hslice]
    by_cases ht : t < y
    · simp only [ite_eq_left ht, indicator_of_mem (s := Iio y) ht]
      exact (integral_indicator (ordered_simplex_open_nonempty n t).1.measurableSet).trans
        (integral_const_mul _ _)
    · simp only [ite_eq_right ht, indicator_of_notMem (s := Iio y) ht, integral_zero']
  have hnonneg (z : ℝ × (Fin n → ℝ)) : 0 ≤ F z := by
    exact indicator_nonneg (fun x _ => (simplexWeight_continuous_pos β Y).2 x |>.le) _
  -- The nonnegative version of Fubini proves integrability as well as the integral identity.
  have hprod : Integrable F := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hsection, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _), hint]
    exact (integrable_indicator_iff measurableSet_Iio).mpr (hg.mono_set Iio_subset_Iic_self)
  have hf : Integrable f :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hprod
  refine ⟨(integrable_indicator_iff (ordered_simplex_open_nonempty (n + 1) y).1.measurableSet).mp hf,
    ?_⟩
  calc
    _ = ∫ x, f x := (integral_indicator
      (ordered_simplex_open_nonempty (n + 1) y).1.measurableSet).symm
    _ = ∫ z, F z := (he.symm.integral_comp' f).symm
    _ = ∫ t, ∫ x, F (t, x) := integral_prod F hprod
    _ = ∫ t in Iio y, queueWeight β (Y 0) (Y 1) t *
        ∫ x in orderedSimplex n t, simplexWeight β (fun i => Y i.succ) x := by
      simp_rw [hint]
      exact integral_indicator measurableSet_Iio
    _ = _ := integral_Iic_eq_integral_Iio.symm


/-- H, `Did2`: the two-input departure is the normalized exponential weight integral. -/
theorem d_exponential_formula (β : PositiveTemperature) (p : QueueInput β) (y : ℝ) :
    Real.exp (β.1 * d β p y) = Real.exp (β.1 * p.1.1 y) *
      (queueWeightIntegral β p y / queueWeightIntegral β p 0) := by
  -- Pinning turns the increment identity into the absolute departure formula.
  have heq := d_increment_eq_log_ratio β p 0 y
  have hpin := (queue_outputs_continuous_provider β p).2.2.2.1
  simp only [increment, hpin, p.1.1.2, sub_zero] at heq
  have hβ : β.1 ≠ 0 := β.2.ne'
  have hlog : β.1 * d β p y = β.1 * p.1.1 y +
      Real.log (queueWeightIntegral β p y / queueWeightIntegral β p 0) := by
    rw [heq]
    field_simp [hβ]
  have hpos : 0 < queueWeightIntegral β p y / queueWeightIntegral β p 0 :=
    div_pos (p.2.2 y).2.2 (p.2.2 0).2.2
  rw [hlog, Real.exp_add, Real.exp_log hpos]

/-- H, `Did`: the zero-dimensional simplex weight is integrable with integral one. -/
theorem simplexIntegral_zero (β : PositiveTemperature) (Y : Fin 1 → PinnedPath) (y : ℝ) :
    IntegrableOn (simplexWeight β Y) (orderedSimplex 0 y) ∧
      (∫ x in orderedSimplex 0 y, simplexWeight β Y x) = 1 := by
  constructor
  · have heq : simplexWeight β Y = fun _ => (1 : ℝ) := by
      funext x
      exact Fin.prod_univ_zero _
    rw [heq]
    exact integrable_const 1
  · have hs : orderedSimplex 0 y = univ := by
      ext x
      exact iff_true_intro ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [hs, Measure.restrict_univ]
    simp only [simplexWeight, Fin.prod_univ_zero, integral_const, smul_eq_mul, mul_one,
      measureReal_def]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ).toReal = 1
    rw [Measure.pi_empty_univ, ENNReal.toReal_one]

/-- H, `hat D iterated`: right-nested departure outputs are unique on their recursive domain. -/
theorem is_d_iterate_unique (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η η' : PinnedPath)
    (hη : is_d_iterate β n Y η) (hη' : is_d_iterate β n Y η') : η = η' := by
  induction n generalizing η η' with
  | zero => exact hη.trans hη'.symm
  | succ n ih =>
    obtain ⟨Z, hZ, hd⟩ := hη
    obtain ⟨Z', hZ', hd'⟩ := hη'
    have heq := ih (fun i => Y i.succ) Z Z' hZ hZ'
    subst Z'
    exact is_d_unique β (Y 0) Z η η' hd hd'

/-- H, `lem:pQalt`, `Did`: right-nested induction supplies the formula and all integral guards. -/
theorem is_d_iterate_simplex_formula (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 1) → PinnedPath) (η : PinnedPath) (hη : is_d_iterate β n Y η) :
    ∃ hI : simplex_integrals β Y, ∀ y : ℝ,
      Real.exp (β.1 * η y) = Real.exp (β.1 * Y 0 y) *
        (simplexIntegral β ⟨Y, hI⟩ y / simplexIntegral β ⟨Y, hI⟩ 0) := by
  induction n generalizing η with
  | zero =>
    -- The empty simplex starts the induction; the next step is exactly `Did2`.
    have hηeq : η = Y 0 := hη
    subst η
    have hi (y : ℝ) : IntegrableOn (simplexWeight β Y) (orderedSimplex 0 y) :=
      (simplexIntegral_zero β Y y).1
    refine ⟨simplex_integrals_of_integrable β Y hi, fun y => ?_⟩
    change Real.exp (β.1 * Y 0 y) = Real.exp (β.1 * Y 0 y) *
      ((∫ x in orderedSimplex 0 y, simplexWeight β Y x) /
        ∫ x in orderedSimplex 0 0, simplexWeight β Y x)
    rw [(simplexIntegral_zero β Y y).2, (simplexIntegral_zero β Y 0).2,
      div_self one_ne_zero, mul_one]
  | succ n ih =>
    -- Follow the right-nested recursion and apply the tail induction hypothesis.
    obtain ⟨Z, hZ, p, hp, hd⟩ := hη
    obtain ⟨hJ, hformula⟩ := ih (fun i => Y i.succ) Z hZ
    have hpB : p.1.1 = Y 0 := congrArg Prod.fst hp
    have hpZ : p.1.2 = Z := congrArg Prod.snd hp
    let J := fun t => simplexIntegral β ⟨(fun i => Y i.succ), hJ⟩ t
    have hJ0 : 0 < J 0 := (hJ.2 0).2.2
    -- The tail's normalizing constant is common to every endpoint.
    have hweight (t : ℝ) : queueWeight β (Y 0) (Y 1) t * J t =
        J 0 * queueWeight β (Y 0) Z t := by
      have heq : Real.exp (β.1 * Z t) * J 0 = Real.exp (β.1 * Y 1 t) * J t := by
        apply (eq_div_iff hJ0.ne').mp
        simpa only [Fin.succ_zero_eq_one, J, mul_div_assoc] using hformula t
      unfold queueWeight
      rw [mul_sub, Real.exp_sub, mul_sub, Real.exp_sub]
      field_simp
      nlinarith only [heq]
    have houter (y : ℝ) : IntegrableOn (queueWeight β (Y 0) Z) (Iic y) := by
      simpa only [hpB, hpZ] using (p.2.2 y).2.1
    -- Slice the simplex and apply nonnegative Fubini/Tonelli, proving finiteness as well.
    have hslice (y : ℝ) := simplexIntegral_succ β Y (fun t => (hJ.2 t).2.1) y
      (show IntegrableOn (fun t => queueWeight β (Y 0) (Y 1) t *
        ∫ x in orderedSimplex n t, simplexWeight β (fun i => Y i.succ) x) (Iic y) from by
        change IntegrableOn (fun t => queueWeight β (Y 0) (Y 1) t * J t) (Iic y)
        simp_rw [hweight]
        exact (houter y).const_mul (J 0))
    have hfin (y : ℝ) := (hslice y).1
    let hI := simplex_integrals_of_integrable β Y hfin
    have hIntegral (y : ℝ) : simplexIntegral β ⟨Y, hI⟩ y =
        J 0 * queueWeightIntegral β p y := by
      change (∫ x in orderedSimplex (n + 1) y, simplexWeight β Y x) = _
      rw [(hslice y).2]
      change (∫ t in Iic y, queueWeight β (Y 0) (Y 1) t * J t) = _
      simp_rw [hweight]
      rw [integral_const_mul]
      simp only [queueWeightIntegral, hpB, hpZ]
    refine ⟨hI, fun y => ?_⟩
    -- Cancel the same positive tail normalization in numerator and denominator.
    rw [hIntegral y, hIntegral 0, mul_div_mul_left _ _ hJ0.ne', hd y]
    simpa only [hpB] using d_exponential_formula β p y

/-- H, `lem:pQalt`, `Did`: the ordered-simplex formula, on the full recursive domain.
As in the source, finiteness of all endpoint simplex integrals is explicit.
The conclusion supplies measurability and positivity rather than assuming them. -/
-- ERRATUM KH-E17: the eventual proof uses the length n-1 hypothesis, starting at length two.
theorem d_iterate_simplex_formula_provider (β : PositiveTemperature) (n : ℕ) (hn : 1 ≤ n)
    (Y : Fin (n + 1) → PinnedPath) (hdom : d_iterate_domain β n Y)
    (hfin : ∀ y : ℝ, IntegrableOn (simplexWeight β Y) (orderedSimplex n y)) :
    ∃ hI : simplex_integrals β Y, ∀ η : PinnedPath, is_d_iterate β n Y η →
      ∀ y : ℝ, Real.exp (β.1 * η y) = Real.exp (β.1 * Y 0 y) *
        (simplexIntegral β ⟨Y, hI⟩ y / simplexIntegral β ⟨Y, hI⟩ 0) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ n =>
    obtain ⟨η, hη⟩ := hdom
    obtain ⟨_, hformula⟩ := is_d_iterate_simplex_formula β (n + 1) Y η hη
    refine ⟨simplex_integrals_of_integrable β Y hfin, fun η' hη' => ?_⟩
    have heq := is_d_iterate_unique β (n + 1) Y η' η hη' hη
    subst η'
    exact hformula

end PathLaws.Queues
