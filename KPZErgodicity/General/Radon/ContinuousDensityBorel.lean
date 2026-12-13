module

public import KPZErgodicity.General.Radon.RationalDensityValues
public import PathLaws.Measure.RationalRiemannSums

/-!
The countable reconstruction in `lm:density`: extend rational values, identify
compact-test integrals by Riemann sums, and describe the density class as a Borel set.
-/

@[expose] public section

namespace KPZErgodicity.Measure

open MeasureTheory Filter Topology Set
open scoped CompactlySupported

noncomputable section

local instance : TopologicalSpace PositiveRadonMeasure := vagueTopology
local instance : MeasurableSpace PositiveRadonMeasure := @borel PositiveRadonMeasure vagueTopology
local instance : BorelSpace PositiveRadonMeasure := ⟨rfl⟩

/-- Positive continuous functions satisfy the rational window conditions in `lm:density`. -/
theorem regularRationalValues_of_positive (f : C(ℝ, ℝ)) (hf : ∀ x, 0 < f x) :
    PathLaws.RegularRationalValues (fun q : ℚ => f q) := by
  intro k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · exact ((isCompact_Icc (a := -(k : ℝ)) (b := k)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn).comp
      Rat.isUniformEmbedding_coe_real.uniformContinuous.uniformContinuousOn
      (fun _ h => h)
  · obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith : -(k : ℝ) ≤ k)) f.continuous.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hf x)
    refine ⟨m + 1, Nat.succ_pos _, fun q hq hq' => ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hm.le.trans (hx ⟨hq, hq'⟩)

private theorem density_interval_mass (f : C(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (a b : ℝ) :
    IntegrableOn f (Icc a b) volume ∧
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).real (Icc a b) =
      ∫ x in Icc a b, f x := by
  refine ⟨f.continuous.integrableOn_Icc, ?_⟩
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ := volume) (s := Icc a b) f.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ : ℝ => (1 : ℝ)) measurableSet_Icc
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
    mul_one, ENNReal.toReal_ofReal (hf _)] using h

/-- Shrinking interval averages recover every rational value of a continuous
positive density, as in `lm:density`. -/
theorem rationalAverage_tendsto_of_density (ν : PositiveRadonMeasure) (f : C(ℝ, ℝ))
    (hf : ∀ x, 0 < f x)
    (hν : ν.1 = volume.withDensity (fun x => ENNReal.ofReal (f x))) (q : ℚ) :
    Tendsto (fun n => rationalAverage ν q n) atTop (𝓝 (f q)) := by
  -- Continuity bounds the oscillation throughout every sufficiently small interval.
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := (q : ℝ)))
    (ε / 2) (by positivity)
  have hr := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := hN n hn
  have hab : (q : ℝ) - r ≤ q + r := by linarith
  have hbound : ‖∫ x in (q : ℝ) - r..(q : ℝ) + r, f x - f q‖ ≤
      (ε / 2) * (2 * r) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (q : ℝ) - r) (b := (q : ℝ) + r) (C := ε / 2)
      (f := fun x => f x - f q) ?_
    · simpa only [show (q : ℝ) + r - (q - r) = 2 * r by ring,
        abs_of_pos (show 0 < 2 * r by positivity)] using h
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hd : dist x (q : ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have ho : ‖f x - f q‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hosc hd
    exact ho.le
  -- Subtract the constant average and use the interval length to cancel the normalization.
  have heq : rationalAverage ν q n - f q =
      (((n : ℝ) + 1) / 2) *
        ∫ x in (q : ℝ) - r..(q : ℝ) + r, f x - f q := by
    unfold rationalAverage
    rw [hν, (density_interval_mass f (fun x => (hf x).le) _ _).2]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_sub (f.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    dsimp [r]
    field_simp
    ring
  rw [dist_eq_norm, heq, norm_mul, Real.norm_eq_abs,
    abs_of_pos (show 0 < ((n : ℝ) + 1) / 2 by positivity)]
  calc
    _ ≤ (((n : ℝ) + 1) / 2) * ((ε / 2) * (2 * r)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε / 2 := by dsimp [r]; field_simp
    _ < ε := by linarith

/-- The rational left endpoint of a mesh cell used in `lm:density`. -/
def densityMeshPoint (k n i : ℕ) : ℚ :=
  -(k : ℚ) + 2 * (k : ℚ) * (i : ℚ) / ((n + 1 : ℕ) : ℚ)

/-- The finite compact-test sums on the convergence domain in `lm:density`. -/
def densityTestSum (ν : rationalConvergenceSet) (ψ : C_c(ℝ, ℝ)) (k n : ℕ) : ℝ :=
  (2 * (k : ℝ) / ((n + 1 : ℕ) : ℝ)) *
    ∑ i ∈ Finset.range (n + 1),
      ψ (densityMeshPoint k n i : ℝ) * rationalDensityValue ν (densityMeshPoint k n i)

/-- Each finite rational compact-test sum is Borel, as required in `lm:density`. -/
theorem measurable_densityTestSum (ψ : C_c(ℝ, ℝ)) (k n : ℕ) :
    Measurable (fun ν : rationalConvergenceSet => densityTestSum ν ψ k n) := by
  apply measurable_const.mul
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (rational_density_domains_borel.2.1 (densityMeshPoint k n i))

/-- Convergence of the mesh sums to a compact-test coordinate is a Borel
condition on the rational convergence domain (`lm:density`). -/
theorem measurableSet_densityTestSum_tendsto (ψ : C_c(ℝ, ℝ)) (k : ℕ) :
    MeasurableSet {ν : rationalConvergenceSet | Tendsto (fun n => densityTestSum ν ψ k n)
      atTop (𝓝 (testIntegral ν.1 ψ).1)} := by
  -- The inverse-natural neighborhood basis makes convergence a countable test.
  simp_rw [atTop_basis.tendsto_iff Metric.nhds_basis_ball_inv_nat_succ]
  simp only [true_implies, true_and, Metric.mem_ball, mem_Ici]
  have hE0 : Measurable (fun ν : PositiveRadonMeasure => (testIntegral ν ψ).1) :=
    (continuous_iInf_dom (i := ψ) continuous_induced_dom).measurable
  have hE : Measurable (fun ν : rationalConvergenceSet => (testIntegral ν.1 ψ).1) :=
    hE0.comp measurable_subtype_coe
  apply Measurable.setOf
  exact Measurable.forall fun l => Measurable.exists fun N =>
    Measurable.forall fun n => measurable_const.imp
      (measurableSet_lt ((measurable_densityTestSum ψ k n).dist hE) measurable_const).mem

/-- The regular rational values and all compact-test matching conditions form
one Borel set, as in the countable reconstruction in `lm:density`. -/
theorem measurableSet_density_test_conditions
    (ψ : ℕ → C_c(ℝ, ℝ)) (k : ℕ → ℕ) :
    MeasurableSet {ν : rationalConvergenceSet |
      PathLaws.RegularRationalValues (rationalDensityValue ν) ∧
      ∀ j, Tendsto (fun n => densityTestSum ν (ψ j) (k j) n)
        atTop (𝓝 (testIntegral ν.1 (ψ j)).1)} := by
  exact rational_density_domains_borel.2.2.inter
    (Measurable.forall fun j => (measurableSet_densityTestSum_tendsto (ψ j) (k j)).mem).setOf

/-- A continuous extension of the rational values identifies the limit of each
compact-test mesh sum (`lm:density`). -/
theorem densityTestSum_tendsto (ν : rationalConvergenceSet) (f : C(ℝ, ℝ))
    (hf : ∀ q : ℚ, f q = rationalDensityValue ν q)
    (ψ : C_c(ℝ, ℝ)) (k : ℕ) (hk : 1 ≤ k)
    (hs : tsupport ψ ⊆ Icc (-(k : ℝ)) k) :
    Integrable (fun x => ψ x * f x) volume ∧
    Tendsto (fun n => densityTestSum ν ψ k n) atTop
      (𝓝 (∫ x, ψ x * f x)) := by
  -- Substitute the rational extension into the rational Riemann-sum formula.
  have h := PathLaws.rational_riemann_sums f ψ k hk hs
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  funext n
  unfold densityTestSum
  apply congrArg (fun r : ℝ => (2 * (k : ℝ) / ((n + 1 : ℕ) : ℝ)) * r)
  apply Finset.sum_congr rfl
  intro i _
  rw [← hf]
  have hx : (densityMeshPoint k n i : ℝ) =
      -(k : ℝ) + 2 * (k : ℝ) * (i : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    simp only [densityMeshPoint, Rat.cast_add, Rat.cast_neg, Rat.cast_div,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
  rw [hx]

/-- Regular rational values whose mesh sums match a determining family yield
an actual positive continuous density (`lm:density`). -/
theorem exists_density_of_test_conditions (ν : rationalConvergenceSet) (φ : QuotientTestFamily)
    (k : ℕ → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hs : ∀ j, tsupport (φ.1 j) ⊆ Icc (-(k j : ℝ)) (k j : ℝ))
    (hreg : PathLaws.RegularRationalValues (rationalDensityValue ν))
    (ht : ∀ j, Tendsto (fun n => densityTestSum ν (φ.1 j) (k j) n)
      atTop (𝓝 (testIntegral ν.1 (φ.1 j)).1)) :
    ∃ f : C(ℝ, ℝ), (∀ x, 0 < f x) ∧
      ν.1.1 = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  -- Construct the unique positive continuous extension.
  obtain ⟨f, hf, _⟩ := PathLaws.exists_unique_positive_continuous_extension (rationalDensityValue ν) hreg
  let μ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  let : IsLocallyFiniteMeasure μ :=
    IsLocallyFiniteMeasure.withDensity_ofReal f.continuous
  let η : PositiveRadonMeasure := ⟨μ, inferInstance⟩
  -- Identify every matching coordinate with the density integral.
  have hcoord (j : ℕ) : (testIntegral ν.1 (φ.1 j)).1 =
      (testIntegral η (φ.1 j)).1 := by
    have hlim := (densityTestSum_tendsto ν f hf.2 (φ.1 j) (k j) (hk j) (hs j)).2
    have heq := tendsto_nhds_unique (ht j) hlim
    change (testIntegral ν.1 (φ.1 j)).1 = ∫ x, φ.1 j x ∂μ
    rw [integral_withDensity_eq_integral_toReal_smul f.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hf.1 _).le, smul_eq_mul]
    rw [heq]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  -- The determining-family theorem identifies the measures.
  have heq := φ.measure_eq ν.1 η hcoord
  exact ⟨f, hf.1, congrArg Subtype.val heq⟩

/-- Measures with a positive continuous density form a Borel set (`lm:density`, `mm8`). -/
theorem positive_continuous_density_borel :
    MeasurableSet {ν : PositiveRadonMeasure |
      ∃ f : C(ℝ, ℝ), (∀ x, 0 < f x) ∧
        ν.1 = volume.withDensity (fun x => ENNReal.ofReal (f x))} := by
  classical
  -- Choose countably many determining compact tests and their support windows.
  obtain ⟨ψ, hψ, hn, hi⟩ := exists_strong_test_family
  let φ : QuotientTestFamily := ⟨ψ, (fun j => (hψ.1 j).2.1),
    lf_dense_of_fixed_window ψ hψ, hn, hi⟩
  have hwin (j : ℕ) := GreensCDRP.exists_nat_tsupport_subset_Icc (ψ j).hasCompactSupport
  choose k hk hs using hwin
  let B : Set rationalConvergenceSet := {ν | PathLaws.RegularRationalValues (rationalDensityValue ν) ∧
    ∀ j, Tendsto (fun n => densityTestSum ν (ψ j) (k j) n)
      atTop (𝓝 (testIntegral ν.1 (ψ j)).1)}
  have hB : MeasurableSet B := measurableSet_density_test_conditions ψ k
  have himage : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe rational_density_domains_borel.1).measurableSet_image.mpr hB
  -- The Borel test set is exactly the class of positive continuous densities.
  convert himage using 1
  ext ν
  constructor
  · rintro ⟨f, hf, hν⟩
    have havg := rationalAverage_tendsto_of_density ν f hf hν
    have hD : ν ∈ rationalConvergenceSet := fun q => (havg q).cauchySeq
    let v : rationalConvergenceSet := ⟨ν, hD⟩
    have hval (q : ℚ) : f q = rationalDensityValue v q :=
      tendsto_nhds_unique (havg q)
        (Classical.choose_spec (cauchySeq_tendsto_of_complete (v.2 q)))
    refine ⟨v, ⟨?_, ?_⟩, rfl⟩
    · have heq : rationalDensityValue v = fun q : ℚ => f q := funext fun q => (hval q).symm
      rw [heq]
      exact regularRationalValues_of_positive f hf
    · intro j
      have heq : (testIntegral ν (ψ j)).1 = ∫ x, ψ j x * f x := by
        change (∫ x, ψ j x ∂ν.1) = _
        rw [hν, integral_withDensity_eq_integral_toReal_smul
          f.continuous.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (hf _).le, smul_eq_mul]
        exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      rw [heq]
      exact (densityTestSum_tendsto v f hval (ψ j) (k j) (hk j) (hs j)).2
  · rintro ⟨v, hv, rfl⟩
    -- The shared reconstruction identifies this same measure from its rational values.
    exact exists_density_of_test_conditions v φ k hk hs hv.1 hv.2

end
end KPZErgodicity.Measure
