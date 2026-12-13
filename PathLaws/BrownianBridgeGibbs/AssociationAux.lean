module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic
public import PathLaws.Measure.IncreasingBorelTests

/-! Harris's inequality for bounded increasing tests on finite products. -/

@[expose] public section

namespace PathLaws

open MeasureTheory

private theorem integrable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all μ (fun x => (Real.norm_eq_abs (f x)).symm ▸ hC x))

private theorem bounded_mul {α : Type*} {f g : α → ℝ}
    (hf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, ∀ x, |f x * g x| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨|C| * |D|, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hC x).trans (le_abs_self C)) ((hD x).trans (le_abs_self D))
    (abs_nonneg _) (abs_nonneg _)

/-- Harris's one-dimensional inequality: bounded measurable increasing tests of
one ordered random variable have nonnegative covariance (the double-integral proof).
Source: KM-GEN-BRIDGEASSOC, step 1. -/
theorem integral_mul_ge_mul_integral_of_monotone {α : Type*} [LinearOrder α]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : α → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfmono : Monotone f) (hgmono : Monotone g)
    (hfbound : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hgbound : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    Integrable f μ ∧ Integrable g μ ∧ Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hfi := integrable_of_bounded_measurable μ hf hfbound
  have hgi := integrable_of_bounded_measurable μ hg hgbound
  have hfgi := integrable_of_bounded_measurable μ (hf.mul hg)
    (bounded_mul hfbound hgbound)
  refine ⟨hfi, hgi, hfgi, ?_⟩
  -- Two increasing tests have differences of the same sign.
  have hsign (x y : α) : 0 ≤ (f x - f y) * (g x - g y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfmono hxy))
        (sub_nonpos.mpr (hgmono hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hfmono hyx)) (sub_nonneg.mpr (hgmono hyx))
  -- Expand the nonnegative double integral into its four integrable terms.
  have hcross := hfi.mul_prod hgi
  have hcross' := hgi.mul_prod hfi
  have hnonneg : 0 ≤ ∫ p : α × α,
      (f p.1 * g p.1 + f p.2 * g p.2) -
        (f p.1 * g p.2 + g p.1 * f p.2) ∂μ.prod μ := by
    apply integral_nonneg
    intro p
    change (0 : ℝ) ≤ (f p.1 * g p.1 + f p.2 * g p.2) -
      (f p.1 * g p.2 + g p.1 * f p.2)
    nlinarith only [hsign p.1 p.2]
  rw [integral_sub (f := fun p : α × α => f p.1 * g p.1 + f p.2 * g p.2)
      (g := fun p : α × α => f p.1 * g p.2 + g p.1 * f p.2)
      ((hfgi.comp_fst μ).add (hfgi.comp_snd μ)) (hcross.add hcross'),
    integral_add (f := fun p : α × α => f p.1 * g p.1)
      (g := fun p : α × α => f p.2 * g p.2) (hfgi.comp_fst μ) (hfgi.comp_snd μ),
    integral_add (f := fun p : α × α => f p.1 * g p.2)
      (g := fun p : α × α => g p.1 * f p.2) hcross hcross',
    integral_fun_fst (μ := μ) (ν := μ) (fun x => f x * g x),
    integral_fun_snd (μ := μ) (ν := μ) (fun x => f x * g x),
    integral_prod_mul f g, integral_prod_mul g f] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg
  linarith only [hnonneg]

private theorem measurable_cons_pair (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

private theorem integral_pi_cons {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ v, f v ∂Measure.pi μ) =
      ∫ x, ∫ z, f (Fin.cons x z) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have hsplit : (∫ v, f v ∂Measure.pi μ) =
      ∫ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2)
        ∂(μ 0).prod (Measure.pi (fun i => μ i.succ)) := by
    rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp' f]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk, cast_eq]
  rw [hsplit]
  exact integral_prod _ (integrable_of_bounded_measurable _
    (hf.comp (measurable_cons_pair n)) ⟨hb.choose, fun p => hb.choose_spec _⟩)

private theorem bounded_partial_integral {α β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α → β → ℝ)
    (hb : ∃ C : ℝ, ∀ x y, |f x y| ≤ C) :
    ∃ C : ℝ, ∀ x, |∫ y, f x y ∂ν| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const
      (ae_of_all ν (fun y => (Real.norm_eq_abs _).symm ▸ hC x y)))

/-- Harris's product inequality: bounded measurable coordinatewise increasing
tests of finitely many independent real variables have nonnegative covariance.
The proof conditions on one coordinate and inducts on the others.
Source: KM-GEN-BRIDGEASSOC, step 1. -/
theorem integral_mul_ge_mul_integral_pi (n : ℕ) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (f g : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hfmono : Monotone f) (hgmono : Monotone g)
    (hfbound : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hgbound : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    Integrable f (Measure.pi μ) ∧ Integrable g (Measure.pi μ) ∧
      Integrable (fun x => f x * g x) (Measure.pi μ) ∧
      (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) ≤
        ∫ x, f x * g x ∂Measure.pi μ := by
  have hfi := integrable_of_bounded_measurable (Measure.pi μ) hf hfbound
  have hgi := integrable_of_bounded_measurable (Measure.pi μ) hg hgbound
  have hfgi := integrable_of_bounded_measurable (Measure.pi μ) (hf.mul hg)
    (bounded_mul hfbound hgbound)
  refine ⟨hfi, hgi, hfgi, ?_⟩
  clear hfi hgi hfgi
  induction n with
  | zero =>
    -- With no coordinates, every test is constant.
    have hconst (v : Fin 0 → ℝ) : v = Fin.elim0 := Subsingleton.elim _ _
    have hIf : (∫ v, f v ∂Measure.pi μ) = f Fin.elim0 :=
      integral_eq_const (ae_of_all _ (fun v => congrArg f (hconst v)))
    have hIg : (∫ v, g v ∂Measure.pi μ) = g Fin.elim0 :=
      integral_eq_const (ae_of_all _ (fun v => congrArg g (hconst v)))
    have hIfg : (∫ v, f v * g v ∂Measure.pi μ) = f Fin.elim0 * g Fin.elim0 :=
      integral_eq_const (ae_of_all _ (fun v => by rw [hconst v]))
    rw [hIf, hIg, hIfg]
  | succ n ih =>
    -- Fubini turns each test into an increasing test of the first coordinate.
    let ν := Measure.pi (fun i : Fin n => μ i.succ)
    let F : ℝ → ℝ := fun x => ∫ z, f (Fin.cons x z) ∂ν
    let G : ℝ → ℝ := fun x => ∫ z, g (Fin.cons x z) ∂ν
    have hfm : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) :=
      hf.comp (measurable_cons_pair n)
    have hgm : Measurable (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2)) :=
      hg.comp (measurable_cons_pair n)
    have hFm : Measurable F := hfm.stronglyMeasurable.integral_prod_right'.measurable
    have hGm : Measurable G := hgm.stronglyMeasurable.integral_prod_right'.measurable
    have hfb (x : ℝ) : ∃ C : ℝ, ∀ z : Fin n → ℝ, |f (Fin.cons x z)| ≤ C :=
      ⟨hfbound.choose, fun z => hfbound.choose_spec _⟩
    have hgb (x : ℝ) : ∃ C : ℝ, ∀ z : Fin n → ℝ, |g (Fin.cons x z)| ≤ C :=
      ⟨hgbound.choose, fun z => hgbound.choose_spec _⟩
    have hfs (x : ℝ) : Measurable (fun z : Fin n → ℝ => f (Fin.cons x z)) :=
      hfm.comp (measurable_const.prodMk measurable_id)
    have hgs (x : ℝ) : Measurable (fun z : Fin n → ℝ => g (Fin.cons x z)) :=
      hgm.comp (measurable_const.prodMk measurable_id)
    have hFi (x : ℝ) := integrable_of_bounded_measurable ν (hfs x) (hfb x)
    have hGi (x : ℝ) := integrable_of_bounded_measurable ν (hgs x) (hgb x)
    have hFmono : Monotone F := by
      intro x y hxy
      exact integral_mono (hFi x) (hFi y)
        (fun z => hfmono (Fin.cons_le_cons.mpr ⟨hxy, le_rfl⟩))
    have hGmono : Monotone G := by
      intro x y hxy
      exact integral_mono (hGi x) (hGi y)
        (fun z => hgmono (Fin.cons_le_cons.mpr ⟨hxy, le_rfl⟩))
    have hFb := bounded_partial_integral ν (fun x z => f (Fin.cons x z))
      ⟨hfbound.choose, fun x z => hfbound.choose_spec _⟩
    have hGb := bounded_partial_integral ν (fun x z => g (Fin.cons x z))
      ⟨hgbound.choose, fun x z => hgbound.choose_spec _⟩
    have hfirst := integral_mul_ge_mul_integral_of_monotone (μ 0) F G hFm hGm
      hFmono hGmono hFb hGb
    -- Conditional association is the induction hypothesis on the remaining coordinates.
    have hsection (x : ℝ) : F x * G x ≤
        ∫ z, f (Fin.cons x z) * g (Fin.cons x z) ∂ν := by
      exact ih (fun i => μ i.succ) (fun z => f (Fin.cons x z))
        (fun z => g (Fin.cons x z)) (hfs x) (hgs x)
        (fun z w hzw => hfmono (Fin.cons_le_cons.mpr ⟨le_rfl, hzw⟩))
        (fun z w hzw => hgmono (Fin.cons_le_cons.mpr ⟨le_rfl, hzw⟩))
        (hfb x) (hgb x)
    have hprod := ((hfm.mul hgm).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
    have hprodb := bounded_partial_integral ν
      (fun x z => f (Fin.cons x z) * g (Fin.cons x z))
      ⟨(bounded_mul hfbound hgbound).choose,
        fun x z => (bounded_mul hfbound hgbound).choose_spec _⟩
    have hprodi := integrable_of_bounded_measurable (μ 0) hprod hprodb
    -- Integrate the conditional inequality and apply the one-dimensional inequality.
    rw [integral_pi_cons μ f hf hfbound, integral_pi_cons μ g hg hgbound,
      integral_pi_cons μ (fun v => f v * g v) (hf.mul hg) (bounded_mul hfbound hgbound)]
    exact hfirst.2.2.2.trans (integral_mono hfirst.2.2.1 hprodi hsection)

/-- Harris's conditioning step: the product of an associated probability law
with a probability law on the real line is associated.
Source: KM-GEN-BRIDGEASSOC, step 1. -/
theorem integral_mul_ge_mul_integral_prod {β : Type*} [MeasurableSpace β] [Preorder β]
    (μ : Measure ℝ) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ f g : β → ℝ, Measurable f → Measurable g → Monotone f → Monotone g →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      Integrable f ν ∧ Integrable g ν ∧ Integrable (fun x => f x * g x) ν ∧
        (∫ x, f x ∂ν) * (∫ x, g x ∂ν) ≤ ∫ x, f x * g x ∂ν)
    (f g : ℝ × β → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfmono : Monotone f) (hgmono : Monotone g)
    (hfbound : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hgbound : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    Integrable f (μ.prod ν) ∧ Integrable g (μ.prod ν) ∧
      Integrable (fun x => f x * g x) (μ.prod ν) ∧
      (∫ x, f x ∂μ.prod ν) * (∫ x, g x ∂μ.prod ν) ≤ ∫ x, f x * g x ∂μ.prod ν := by
  have hfi := integrable_of_bounded_measurable (μ.prod ν) hf hfbound
  have hgi := integrable_of_bounded_measurable (μ.prod ν) hg hgbound
  have hfgi := integrable_of_bounded_measurable (μ.prod ν) (hf.mul hg)
    (bounded_mul hfbound hgbound)
  refine ⟨hfi, hgi, hfgi, ?_⟩
  let F : ℝ → ℝ := fun x => ∫ z, f (x, z) ∂ν
  let G : ℝ → ℝ := fun x => ∫ z, g (x, z) ∂ν
  -- Partial integration preserves boundedness, measurability, and increasingness.
  have hFm : Measurable F := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hGm : Measurable G := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hfb (x : ℝ) : ∃ C : ℝ, ∀ z, |f (x, z)| ≤ C :=
    ⟨hfbound.choose, fun z => hfbound.choose_spec _⟩
  have hgb (x : ℝ) : ∃ C : ℝ, ∀ z, |g (x, z)| ≤ C :=
    ⟨hgbound.choose, fun z => hgbound.choose_spec _⟩
  have hfs (x : ℝ) : Measurable (fun z : β => f (x, z)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hgs (x : ℝ) : Measurable (fun z : β => g (x, z)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hFi (x : ℝ) := integrable_of_bounded_measurable ν (hfs x) (hfb x)
  have hGi (x : ℝ) := integrable_of_bounded_measurable ν (hgs x) (hgb x)
  have hFmono : Monotone F := fun x y hxy => integral_mono (hFi x) (hFi y)
    (fun z => hfmono ⟨hxy, le_rfl⟩)
  have hGmono : Monotone G := fun x y hxy => integral_mono (hGi x) (hGi y)
    (fun z => hgmono ⟨hxy, le_rfl⟩)
  have hFb := bounded_partial_integral ν (fun x z => f (x, z))
    ⟨hfbound.choose, fun x z => hfbound.choose_spec _⟩
  have hGb := bounded_partial_integral ν (fun x z => g (x, z))
    ⟨hgbound.choose, fun x z => hgbound.choose_spec _⟩
  have hfirst := integral_mul_ge_mul_integral_of_monotone μ F G hFm hGm
    hFmono hGmono hFb hGb
  -- Use association under the second law for every first-coordinate section.
  have hsection (x : ℝ) : F x * G x ≤ ∫ z, f (x, z) * g (x, z) ∂ν :=
    (hν _ _ (hfs x) (hgs x)
      (fun z w hzw => hfmono ⟨le_rfl, hzw⟩)
      (fun z w hzw => hgmono ⟨le_rfl, hzw⟩) (hfb x) (hgb x)).2.2.2
  -- Fubini and the scalar inequality finish the conditioning step.
  rw [integral_prod f hfi, integral_prod g hgi,
    integral_prod (fun p => f p * g p) hfgi]
  exact hfirst.2.2.2.trans (integral_mono hfirst.2.2.1 hfgi.integral_prod_left hsection)

/-- The measurable-test extension in the bridge Harris argument: if a bounded
measurable weight correlates positively with every bounded continuous increasing
path test, it correlates positively with every bounded Borel increasing path test.
This uses the increasing-test extension theorem through a normalized positive tilt.
Source: KM-GEN-BRIDGEASSOC, step 3, with the existing Borel-test extension. -/
theorem integral_mul_ge_mul_integral_borel_path_of_continuous_right
    {s t : ℝ} (Q : ProbabilityMeasure C(Set.Icc s t, ℝ))
    (f : C(Set.Icc s t, ℝ) → ℝ) (hf : Measurable f)
    (hfbound : ∃ C : ℝ, ∀ X, |f X| ≤ C)
    (hcont : ∀ g : C(C(Set.Icc s t, ℝ), ℝ),
      (∃ C : ℝ, ∀ X, |g X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → g X ≤ g Y) →
      Integrable f (Q : Measure C(Set.Icc s t, ℝ)) ∧
        Integrable g (Q : Measure C(Set.Icc s t, ℝ)) ∧
        Integrable (fun X => f X * g X) (Q : Measure C(Set.Icc s t, ℝ)) ∧
        (∫ X, f X ∂Q) * (∫ X, g X ∂Q) ≤ ∫ X, f X * g X ∂Q)
    (g : C(Set.Icc s t, ℝ) → ℝ) (hg : Measurable g)
    (hgbound : ∃ C : ℝ, ∀ X, |g X| ≤ C)
    (hgmono : ∀ X Y, (∀ u, X u ≤ Y u) → g X ≤ g Y) :
    Integrable f (Q : Measure C(Set.Icc s t, ℝ)) ∧
      Integrable g (Q : Measure C(Set.Icc s t, ℝ)) ∧
      Integrable (fun X => f X * g X) (Q : Measure C(Set.Icc s t, ℝ)) ∧
      (∫ X, f X ∂Q) * (∫ X, g X ∂Q) ≤ ∫ X, f X * g X ∂Q := by
  have hfi := integrable_of_bounded_measurable (Q : Measure _) hf hfbound
  have hgi := integrable_of_bounded_measurable (Q : Measure _) hg hgbound
  have hfgi := integrable_of_bounded_measurable (Q : Measure _) (hf.mul hg)
    (bounded_mul hfbound hgbound)
  refine ⟨hfi, hgi, hfgi, ?_⟩
  obtain ⟨C, hC⟩ := hfbound
  let w : C(Set.Icc s t, ℝ) → ℝ := fun X => f X + (|C| + 1)
  have hwm : Measurable w := hf.add_const _
  have hwi : Integrable w (Q : Measure _) := hfi.add (integrable_const _)
  have hw₁ (X) : 1 ≤ w X := by
    have hc := ((abs_le.mp (hC X)).1)
    have hca := le_abs_self C
    dsimp only [w]
    linarith only [hc, hca]
  have hw₀ (X) : 0 ≤ w X := (zero_le_one : (0 : ℝ) ≤ 1).trans (hw₁ X)
  let Z : ℝ := ∫ X, w X ∂Q
  have hZ₁ : 1 ≤ Z := by
    have hh := integral_mono (integrable_const (1 : ℝ)) hwi hw₁
    simpa only [integral_const, probReal_univ, one_smul] using hh
  have hZ : 0 < Z := zero_lt_one.trans_le hZ₁
  let ρ := fun X => ENNReal.ofReal (w X / Z)
  have hρ : Measurable ρ := (hwm.div_const Z).ennreal_ofReal
  have hmass : (Q : Measure _).withDensity ρ Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ X, ENNReal.ofReal (w X / Z) ∂Q) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun X => w X / Z)
      (hwi.div_const Z) (ae_of_all _ (fun X => div_nonneg (hw₀ X) hZ.le))]
    rw [integral_div Z w]
    change ENNReal.ofReal (Z / Z) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure
      ((Q : Measure C(Set.Icc s t, ℝ)).withDensity ρ) := { measure_univ := hmass }
  let R : ProbabilityMeasure C(Set.Icc s t, ℝ) :=
    ⟨(Q : Measure C(Set.Icc s t, ℝ)).withDensity ρ, hprob⟩
  -- Expectations under the tilted law are normalized weighted expectations.
  have hRint (q : C(Set.Icc s t, ℝ) → ℝ) :
      (∫ X, q X ∂R) = (∫ X, w X * q X ∂Q) / Z := by
    change (∫ X, q X ∂(Q : Measure _).withDensity ρ) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρ
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ρ, ENNReal.toReal_ofReal (div_nonneg (hw₀ _) hZ.le), smul_eq_mul]
    rw [← integral_div]
    congr 1
    funext X
    ring
  have hZeq : Z = (∫ X, f X ∂Q) + (|C| + 1) := by
    exact (integral_add hfi (integrable_const _)).trans (by
      rw [integral_const, probReal_univ, one_smul])
  -- Continuous correlation says that the tilted law dominates the original law.
  have hcompare : ∀ q : C(C(Set.Icc s t, ℝ), ℝ),
      (∃ C : ℝ, ∀ X, |q X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → q X ≤ q Y) →
      Integrable q (Q : Measure _) ∧ Integrable q (R : Measure _) ∧
      (∫ X, q X ∂Q) ≤ ∫ X, q X ∂R := by
    intro q hqb hqm
    have hqi := integrable_of_bounded_measurable (Q : Measure _) q.continuous.measurable hqb
    have hqRi := integrable_of_bounded_measurable (R : Measure _) q.continuous.measurable hqb
    have hfqi := integrable_of_bounded_measurable (Q : Measure _)
      (hf.mul q.continuous.measurable) (bounded_mul ⟨C, hC⟩ hqb)
    refine ⟨hqi, hqRi, ?_⟩
    rw [hRint, le_div_iff₀ hZ]
    have hexp : (∫ X, w X * q X ∂Q) =
        (∫ X, f X * q X ∂Q) + (|C| + 1) * (∫ X, q X ∂Q) := by
      calc
        _ = ∫ X, f X * q X + (|C| + 1) * q X ∂Q :=
          integral_congr_ae (ae_of_all _ (fun X => add_mul (f X) (|C| + 1) (q X)))
        _ = _ := by
          rw [integral_add (f := fun X => f X * q X)
            (g := fun X => (|C| + 1) * q X) hfqi (hqi.const_mul _), integral_const_mul]
    rw [hexp, hZeq]
    nlinarith only [(hcont q hqb hqm).2.2.2]
  have hle := (integral_increasing_borel_path_test_le_of_continuous Q R hcompare
    g hg hgbound hgmono).2.2
  -- Undo normalization and the constant shift after extending to the Borel test.
  rw [hRint, le_div_iff₀ hZ] at hle
  have hexp : (∫ X, w X * g X ∂Q) =
      (∫ X, f X * g X ∂Q) + (|C| + 1) * (∫ X, g X ∂Q) := by
    calc
      _ = ∫ X, f X * g X + (|C| + 1) * g X ∂Q :=
        integral_congr_ae (ae_of_all _ (fun X => add_mul (f X) (|C| + 1) (g X)))
      _ = _ := by
        rw [integral_add (f := fun X => f X * g X)
          (g := fun X => (|C| + 1) * g X) hfgi (hgi.const_mul _), integral_const_mul]
  rw [hexp, hZeq] at hle
  nlinarith only [hle]

end PathLaws
