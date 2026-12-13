module

public import KPZHorizon.Inputs
public import PathLaws.Probability.ScalarLaws
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Scalar estimates for the high-temperature limit

H `thm:SHlimit`, `XYconv`: Gamma moments and the corrected Chebyshev
estimate for the reciprocal exponential functional divided by inverse temperature.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open PathLaws PathLaws.Queues
open scoped ENNReal

namespace KPZHorizon.HighTemperature

/-- The Gamma density is integrable, as needed for H `XYconv`. -/
theorem integrable_gamma_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  exact integrable_gammaPDFReal a r ha hr

/-- Gamma normalization, in the real-valued form used in H `XYconv`. -/
theorem integral_gamma_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) ∧ (∫ x, gammaPDFReal a r x) = 1 := by
  refine ⟨integrable_gammaPDFReal a r ha hr, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall (gammaPDFReal_nonneg ha hr))
    (measurable_gammaPDFReal a r).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF a r x).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

/-- Multiplication by the argument raises the Gamma shape by one;
this gives the two moments in H `XYconv`. -/
theorem mul_gamma_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    x * gammaPDFReal a r x = a / r * gammaPDFReal (a + 1) r x := by
  by_cases hx : 0 ≤ x
  · simp only [gammaPDFReal, ite_eq_left hx, add_sub_cancel_right,
      Real.Gamma_add_one ha.ne', Real.rpow_add hr]
    rw [Real.rpow_one]
    by_cases hx0 : x = 0
    · subst x
      simp only [zero_mul, Real.zero_rpow ha.ne', mul_zero]
    · rw [Real.rpow_sub_one hx0]
      field_simp
  · simp only [gammaPDFReal, ite_eq_right hx, mul_zero]

/-- The mean and second moment of a positive shape/rate Gamma law,
including their integrability guards; H `XYconv`. -/
theorem gamma_moments (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (gammaMeasure a r) ∧
      Integrable (fun x : ℝ => x ^ 2) (gammaMeasure a r) ∧
      (∫ x : ℝ, x ∂gammaMeasure a r) = a / r ∧
      (∫ x : ℝ, x ^ 2 ∂gammaMeasure a r) = a * (a + 1) / r ^ 2 := by
  have ha1 : 0 < a + 1 := by positivity
  have ha2 : 0 < a + 1 + 1 := by positivity
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have htop : ∀ᵐ x : ℝ ∂volume, gammaPDF a r x < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have he1 : (fun x => (gammaPDF a r x).toReal * x) =
      fun x => (a / r) * gammaPDFReal (a + 1) r x := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), mul_comm]
    exact mul_gamma_density a r ha hr x
  have he2 : (fun x => (gammaPDF a r x).toReal * x ^ 2) =
      fun x => (a / r * ((a + 1) / r)) * gammaPDFReal (a + 1 + 1) r x := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)]
    calc
      gammaPDFReal a r x * x ^ 2 = x * (x * gammaPDFReal a r x) := by ring
      _ = x * (a / r * gammaPDFReal (a + 1) r x) := by
        rw [mul_gamma_density a r ha hr]
      _ = a / r * (x * gammaPDFReal (a + 1) r x) := by ring
      _ = _ := by rw [mul_gamma_density (a + 1) r ha1 hr]; ring
  have hi1 : Integrable (fun x : ℝ => x) (gammaMeasure a r) := by
    rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' hm htop]
    simp only [smul_eq_mul, he1]
    exact (integrable_gammaPDFReal (a + 1) r ha1 hr).const_mul _
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gammaMeasure a r) := by
    rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' hm htop]
    simp only [smul_eq_mul, he2]
    exact (integrable_gammaPDFReal (a + 1 + 1) r ha2 hr).const_mul _
  refine ⟨hi1, hi2, ?_, ?_⟩
  · rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm htop]
    simp only [smul_eq_mul, he1, integral_const_mul,
      (integral_gamma_density (a + 1) r ha1 hr).2, mul_one]
  · rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm htop]
    simp only [smul_eq_mul, he2, integral_const_mul,
      (integral_gamma_density (a + 1 + 1) r ha2 hr).2, mul_one]
    ring

/-- H `XYconv`, corrected by KH-E8: the normalized Gamma variable has
mean `lam` and variance `lam * γ`, hence converges in probability. -/
theorem gamma_concentration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} {l : Filter ι} (γ : ι → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) l (𝓝 0))
    (lam : ℝ) (hlam : 0 < lam) (X : ι → Ω → ℝ)
    (hX : ∀ n, HasLaw (X n)
      (gammaMeasure (lam * (γ n).1⁻¹) ((γ n).1 ^ 2)⁻¹) P) :
    TendstoInMeasure P (fun n ω => (γ n).1⁻¹ * X n ω) l (fun _ => lam) := by
  have hlaw (n : ι) : HasLaw (fun ω => (γ n).1⁻¹ * X n ω)
      (gammaMeasure (lam * (γ n).1⁻¹) (γ n).1⁻¹) P := by
    have hr : ((γ n).1 ^ 2)⁻¹ / (γ n).1⁻¹ = (γ n).1⁻¹ := by
      field_simp
    have h := hasLaw_gammaMeasure_mul_provider P (X n)
      (lam * (γ n).1⁻¹) ((γ n).1 ^ 2)⁻¹ (γ n).1⁻¹
      (mul_pos hlam (inv_pos.mpr (γ n).2))
      (inv_pos.mpr (sq_pos_of_pos (γ n).2)) (inv_pos.mpr (γ n).2) (hX n)
    simpa only [hr] using h
  have hmom (n : ι) :
      MemLp (fun ω => (γ n).1⁻¹ * X n ω) 2 P ∧
      (∫ ω, (γ n).1⁻¹ * X n ω ∂P) = lam ∧
      variance (fun ω => (γ n).1⁻¹ * X n ω) P = lam * (γ n).1 := by
    obtain ⟨_, hi2, he1, he2⟩ := gamma_moments
      (lam * (γ n).1⁻¹) (γ n).1⁻¹
      (mul_pos hlam (inv_pos.mpr (γ n).2)) (inv_pos.mpr (γ n).2)
    have hL := (hlaw n).memLp
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hi2)
    have he : (∫ ω, (γ n).1⁻¹ * X n ω ∂P) = lam := by
      rw [(hlaw n).integral_eq, he1]
      field_simp [(γ n).2.ne']
    refine ⟨hL, he, ?_⟩
    rw [variance_eq_sub hL, he]
    have hi := (hlaw n).integral_comp
      (f := fun x : ℝ => x ^ 2) (by fun_prop)
    change (∫ ω, ((γ n).1⁻¹ * X n ω) ^ 2 ∂P) = _ at hi
    change (∫ ω, ((γ n).1⁻¹ * X n ω) ^ 2 ∂P) - lam ^ 2 = _
    rw [hi, he2]
    field_simp [(γ n).2.ne']
    ring
  -- Chebyshev gives the explicit bound `lam * γ / ε²`.
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hb (n : ι) : P {ω | ε ≤ dist ((γ n).1⁻¹ * X n ω) lam} ≤
      ENNReal.ofReal (lam * (γ n).1 / ε ^ 2) := by
    have h := meas_ge_le_variance_div_sq (hmom n).1 hε
    simpa only [(hmom n).2.1, (hmom n).2.2, Real.dist_eq] using h
  have ht : Tendsto (fun n => ENNReal.ofReal (lam * (γ n).1 / ε ^ 2)) l (𝓝 0) := by
    simpa only [mul_zero, zero_div, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp ((hγ.const_mul lam).div_const (ε ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) hb

/-- Compact-interval dominated convergence for H `Ylbrep`, with the
integrability guards of its numerator. -/
theorem numerator_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (γ : ι → PositiveTemperature) (hγ : Tendsto (fun n => (γ n).1) l (𝓝 0))
    (lam y : ℝ) (B : C(ℝ, ℝ)) :
    (∀ n, IntervalIntegrable
      (fun x => Real.exp (Real.sqrt 2 * (γ n).1 * B x + lam * (γ n).1 * x))
      volume 0 y) ∧
    Tendsto (fun n => ∫ x in 0..y,
      Real.exp (Real.sqrt 2 * (γ n).1 * B x + lam * (γ n).1 * x)) l (𝓝 y) := by
  have hc (n : ι) : Continuous
      (fun x => Real.exp (Real.sqrt 2 * (γ n).1 * B x + lam * (γ n).1 * x)) := by
    fun_prop
  refine ⟨fun n => (hc n).intervalIntegrable _ _, ?_⟩
  have hbound : Continuous (fun x => Real.exp |Real.sqrt 2 * B x + lam * x|) := by
    fun_prop
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := y) (f := fun _ => (1 : ℝ))
    (fun x => Real.exp |Real.sqrt 2 * B x + lam * x|)
    (.of_forall fun n => (hc n).aestronglyMeasurable)
    (by
      filter_upwards [hγ.eventually_le_const zero_lt_one] with n hn
      exact .of_forall fun x _ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc
          Real.sqrt 2 * (γ n).1 * B x + lam * (γ n).1 * x =
              (γ n).1 * (Real.sqrt 2 * B x + lam * x) := by ring
          _ ≤ |(γ n).1 * (Real.sqrt 2 * B x + lam * x)| := le_abs_self _
          _ = (γ n).1 * |Real.sqrt 2 * B x + lam * x| := by
            rw [abs_mul, abs_of_pos (γ n).2]
          _ ≤ |Real.sqrt 2 * B x + lam * x| :=
            mul_le_of_le_one_left (abs_nonneg _) hn)
    (hbound.intervalIntegrable _ _)
    (.of_forall fun x _ => by
      simpa only [mul_zero, zero_mul, zero_add, Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.tendsto _).comp
          (((hγ.const_mul (Real.sqrt 2)).mul_const (B x)).add
            ((hγ.const_mul lam).mul_const x)))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using ht

/-- The logarithmic first-order limit used after concentration in
H `FYXrep_expand`. -/
theorem log_ratio_tendsto {ι : Type*} {l : Filter ι}
    (γ : ι → PositiveTemperature) (hγ : Tendsto (fun n => (γ n).1) l (𝓝 0))
    {z : ι → ℝ} {c : ℝ} (hc : 0 < c) (hz : Tendsto z l (𝓝 c)) :
    Tendsto (fun n => (γ n).1⁻¹ * Real.log (1 + (γ n).1 * z n)) l (𝓝 c) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
    have hi : HasDerivAt (fun x : ℝ => 1 + x) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa only [add_zero, inv_one, mul_one, Function.comp_def] using
      (Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).comp 0 hi
  have hp : ∀ᶠ n in l, 0 < z n := hz (Ioi_mem_nhds hc)
  have hprod : Tendsto (fun n => (γ n).1 * z n) l (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_mul] using hγ.mul hz
    · exact hp.mono fun n hn => mul_pos (γ n).2 hn
  have ht := (hd.tendsto_slope_zero_right.comp hprod).mul hz
  have he : (fun n => ((γ n).1 * z n)⁻¹ •
      (Real.log (1 + (0 + (γ n).1 * z n)) - Real.log (1 + 0)) * z n) =ᶠ[l]
      (fun n => (γ n).1⁻¹ * Real.log (1 + (γ n).1 * z n)) := by
    filter_upwards [hp] with n hn
    simp only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul]
    field_simp [hn.ne', (γ n).2.ne']
  simpa only [one_mul] using ht.congr' he

/-- H `FYXrep_expand` and `Ylbrep`: Gamma concentration and the compact
numerator limit give the deterministic positive-position drift difference.
The integrability guards hold pathwise on every compact interval. -/
theorem log_integral_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ℕ → PositiveTemperature)
    (hγ : Tendsto (fun n => (γ n).1) atTop (𝓝 0))
    (lam y : ℝ) (hlam : 0 < lam) (hy : 0 < y)
    (B : Ω → C(ℝ, ℝ)) (hB : AEMeasurable B P)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, HasLaw (X n)
      (gammaMeasure (lam * (γ n).1⁻¹) ((γ n).1 ^ 2)⁻¹) P) :
    (∀ n ω, IntervalIntegrable
      (fun x => Real.exp (Real.sqrt 2 * (γ n).1 * B ω x + lam * (γ n).1 * x))
      volume 0 y) ∧
    TendstoInMeasure P (fun n ω => (γ n).1⁻¹ * Real.log (1 + X n ω *
      ∫ x in 0..y, Real.exp (Real.sqrt 2 * (γ n).1 * B ω x + lam * (γ n).1 * x)))
      atTop (fun _ => lam * y) := by
  have hnum (n : ℕ) : Continuous (fun w : C(ℝ, ℝ) => ∫ x in 0..y,
      Real.exp (Real.sqrt 2 * (γ n).1 * w x + lam * (γ n).1 * x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) 0 y
  have hm (n : ℕ) : AEMeasurable (fun ω => (γ n).1⁻¹ * Real.log (1 + X n ω *
      ∫ x in 0..y, Real.exp (Real.sqrt 2 * (γ n).1 * B ω x + lam * (γ n).1 * x))) P :=
    (((hX n).aemeasurable.mul
      ((hnum n).measurable.comp_aemeasurable hB)).const_add 1).log.const_mul _
  -- H `Ylbrep`: dominated convergence holds along the full sequence on
  -- each continuous path, before extracting any Gamma subsequence.
  have hnumerator := fun ω => numerator_tendsto γ hγ lam y (B ω)
  refine ⟨fun n ω => (hnumerator ω).1 n, ?_⟩
  -- Every subsequence has a further subsequence with almost sure
  -- normalized-Gamma convergence; use the written product/log limit there.
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms, hms, hae⟩ :=
    ((gamma_concentration P γ hγ lam hlam X hX).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hae] with ω hω
  have hsub : Tendsto (fun n => (γ (ns (ms n))).1) atTop (𝓝 0) :=
    hγ.comp (hns.tendsto_atTop.comp hms.tendsto_atTop)
  have hz := hω.mul ((hnumerator ω).2.comp
    (hns.tendsto_atTop.comp hms.tendsto_atTop))
  have ht := log_ratio_tendsto (fun n => γ (ns (ms n))) hsub (mul_pos hlam hy) hz
  apply ht.congr'
  exact .of_forall fun n => by
    dsimp only [Function.comp_def]
    have heq (a v : ℝ) : (γ (ns (ms n))).1 *
        ((γ (ns (ms n))).1⁻¹ * a * v) = a * v := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (γ (ns (ms n))).2.ne', one_mul]
    rw [heq]

/-- The finite union bound in H `thm:SHlimit`: coordinate convergence
in probability gives convergence of a finite vector in probability. -/
theorem inMeasure_pi {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {E : Type*} [SeminormedAddCommGroup E]
    (P : Measure Ω) {l : Filter ι} {f : ι → Ω → κ → E} {g : Ω → κ → E}
    (h : ∀ i, TendstoInMeasure P (fun n ω => f n ω i) l (fun ω => g ω i)) :
    TendstoInMeasure P f l g := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb (n : ι) : P {ω | ε ≤ ‖f n ω - g ω‖} ≤
      ∑ i : κ, P {ω | ε ≤ ‖f n ω i - g ω i‖} := by
    apply (measure_mono (show {ω | ε ≤ ‖f n ω - g ω‖} ⊆
      ⋃ i : κ, {ω | ε ≤ ‖f n ω i - g ω i‖} from ?_)).trans
      (measure_iUnion_fintype_le P _)
    intro ω hω
    simp only [mem_iUnion, mem_ofPred_eq]
    by_contra! hn
    exact (not_lt_of_ge hω) ((pi_norm_lt_iff hε).mpr hn)
  have ht : Tendsto (fun n => ∑ i : κ, P {ω | ε ≤ ‖f n ω i - g ω i‖}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => tendstoInMeasure_iff_norm.mp (h i) ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) hb

/-- The empty-vector case of H `thm:SHlimit`: a subsingleton carrier
supports at most one probability law. -/
theorem probabilityMeasure_eq_of_subsingleton {E : Type*} [MeasurableSpace E] [Subsingleton E]
    (P Q : ProbabilityMeasure E) : P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro S _
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [measure_empty]
  · have he : S = univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    rw [he, measure_univ, measure_univ]

end KPZHorizon.HighTemperature
