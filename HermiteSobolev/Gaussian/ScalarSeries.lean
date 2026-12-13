module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import HermiteSobolev.Measure.L2
public import HermiteSobolev.Gaussian.Moments
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Independence.Integration

/-!
# Scalar Gaussian limits and series

Gaussian laws are closed under scalar `L²` convergence. Independent standard
Gaussian coordinates therefore synthesize every square-summable scalar
coefficient family in `L²`, with its prescribed first and second moments.
These are the scalar limit arguments used in `sec:WNsetting` and `prop:mixing`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

private theorem continuous_integral_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    Continuous (fun f : Lp ℝ 2 P => ∫ ω, f ω ∂P) := by
  let one : Lp ℝ 2 P := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) 1
  have heq (f : Lp ℝ 2 P) : inner ℝ one f = ∫ ω, f ω ∂P := by
    simpa only [Measure.restrict_univ] using
      MeasureTheory.L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top P _) f
  simpa only [heq] using (continuous_const.inner continuous_id :
    Continuous (fun f : Lp ℝ 2 P => inner ℝ one f))

private theorem continuous_variance_L2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    Continuous (fun f : Lp ℝ 2 P => Var[(f : Ω → ℝ); P]) := by
  have heq (f : Lp ℝ 2 P) : Var[(f : Ω → ℝ); P] =
      ‖f‖ ^ 2 - (∫ ω, f ω ∂P) ^ 2 := by
    rw [variance_eq_sub (Lp.memLp f)]
    exact congrArg (· - (∫ ω, f ω ∂P) ^ 2) (MeasureTheory.L2.integrable_sq_and_integral_eq_norm_sq f).2
  simp_rw [heq]
  exact (continuous_norm.pow 2).sub ((continuous_integral_L2 P).pow 2)

/-- Scalar Gaussian laws remain Gaussian under `L²` limits, as used to extend
the evaluations in `sec:WNsetting`. -/
theorem hasGaussianLaw_of_tendsto_L2
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Lp ℝ 2 P) (V : Lp ℝ 2 P)
    (hX : ∀ n, HasGaussianLaw (X n : Ω → ℝ) P)
    (hlim : Tendsto X atTop (𝓝 V)) :
    HasGaussianLaw (V : Ω → ℝ) P := by
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  -- Convergence in probability gives convergence of characteristic functions.
  have hchar := ((tendstoInMeasure_of_tendsto_Lp hlim).tendstoInDistribution
    (fun n => (Lp.aestronglyMeasurable (X n)).aemeasurable)).tendsto_charFun
  -- The mean and variance pass to the limit by continuity on `L²`.
  have hmean := (continuous_integral_L2 P).tendsto V |>.comp hlim
  have hvar := (continuous_variance_L2 P).tendsto V |>.comp hlim
  apply (hasGaussianLaw_iff_charFun_map_eq
    (Lp.aestronglyMeasurable V).aemeasurable).2
  intro t
  have hformula (n : ℕ) := (hX n).charFun_map_eq t
  simp only [Real.inner_apply, integral_const_mul, variance_const_mul] at hformula ⊢
  have hexp : Tendsto (fun n => Complex.exp
      (((t * ∫ ω, X n ω ∂P : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * Var[(X n : Ω → ℝ); P] : ℝ) : ℂ) / 2))
      atTop (𝓝 (Complex.exp
      (((t * ∫ ω, V ω ∂P : ℝ) : ℂ) * Complex.I -
        ((t ^ 2 * Var[(V : Ω → ℝ); P] : ℝ) : ℂ) / 2))) :=
    (((Complex.continuous_ofReal.tendsto _).comp (hmean.const_mul t)).mul_const
      Complex.I |>.sub (((Complex.continuous_ofReal.tendsto _).comp
        (hvar.const_mul (t ^ 2))).div_const 2)).cexp
  exact tendsto_nhds_unique (hchar t)
    (hexp.congr fun n => (hformula n).symm)

/-- Square-summable coefficients synthesize a centered Gaussian scalar series
in `L²` of the product law, with the moments used in `sec:WNsetting`. -/
theorem exists_scalar_gaussian_series
    {I : Type*} [Countable I] [DecidableEq I]
    (a : I → ℝ) (ha : Summable (fun i => a i ^ 2)) :
    let γ := Measure.infinitePi (fun _ : I => gaussianReal 0 1)
    ∃ Z : (I → ℝ) → ℝ,
      Measurable Z ∧ MemLp Z 2 γ ∧ HasGaussianLaw Z γ ∧
      (Integrable Z γ ∧ (∫ ω, Z ω ∂γ) = 0) ∧
      (Integrable (fun ω => Z ω ^ 2) γ ∧
        (∫ ω, Z ω ^ 2 ∂γ) = ∑' i, a i ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∃ F : Finset I, ∀ F' : Finset I, F ⊆ F' →
        Integrable (fun ω => ((∑ i ∈ F', a i * ω i) - Z ω) ^ 2) γ ∧
        (∫ ω, ((∑ i ∈ F', a i * ω i) - Z ω) ^ 2 ∂γ) < ε := by
  classical
  let γ := Measure.infinitePi (fun _ : I => gaussianReal 0 1)
  change ∃ Z : (I → ℝ) → ℝ, _
  -- The product coordinates have independent standard Gaussian laws.
  have hlaw (i : I) : HasLaw (fun ω : I → ℝ => ω i) (gaussianReal 0 1) γ :=
    ⟨(measurable_pi_apply i).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : I => gaussianReal 0 1) i⟩
  have hmem (i : I) : MemLp (fun ω : I → ℝ => ω i) 2 γ :=
    (hlaw i).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hmean (i : I) : (∫ ω, ω i ∂γ) = 0 := by
    rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  have hsecond (i : I) : (∫ ω, ω i ^ 2 ∂γ) = 1 :=
    (hlaw i).standard_gaussian_second_moment.2
  have hind : iIndepFun (fun i (ω : I → ℝ) => ω i) γ :=
    iIndepFun_infinitePi (P := fun _ : I => gaussianReal 0 1)
      (X := fun (_ : I) (x : ℝ) => x) (fun _ => measurable_id)
  let v (i : I) : Lp ℝ 2 γ := (hmem i).toLp (fun ω => ω i)
  have hvcoe (i : I) : (v i : (I → ℝ) → ℝ) =ᵐ[γ] fun ω => ω i :=
    (hmem i).coeFn_toLp
  -- Unit second moments and independence make the coordinates orthonormal in `L²`.
  have hv : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.2
    intro i j
    rw [L2.inner_def]
    have heq : (fun ω => inner ℝ (v i ω) (v j ω)) =ᵐ[γ]
        fun ω => ω i * ω j := by
      filter_upwards [hvcoe i, hvcoe j] with ω hi hj
      simp only [Real.inner_apply, hi, hj]
    rw [integral_congr_ae heq]
    split_ifs with hij
    · subst j
      simpa only [← pow_two] using hsecond i
    · rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
        (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable, hmean, zero_mul]
  -- Orthogonal synthesis converges in `L²`, with the finite-sum variance identity.
  have hsummable : Summable (fun i => a i • v i) := by
    simpa only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs]
      using (hv.orthogonalFamily.summable_iff_norm_sq_summable a).2
        (by simpa only [Real.norm_eq_abs, sq_abs] using ha)
  have hnorm (s : Finset I) : ‖∑ i ∈ s, a i • v i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    simpa only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs]
      using hv.orthogonalFamily.norm_sum a s
  let V : Lp ℝ 2 γ := ∑' i, a i • v i
  have hlim : Tendsto (fun s : Finset I => ∑ i ∈ s, a i • v i) atTop (𝓝 V) :=
    hsummable.hasSum
  have hfincoe (s : Finset I) :
      ((∑ i ∈ s, a i • v i : Lp ℝ 2 γ) : (I → ℝ) → ℝ) =ᵐ[γ]
        fun ω => ∑ i ∈ s, a i * ω i := by
    refine (Lp.coeFn_fun_finsetSum s _).trans ?_
    have hall : ∀ᵐ ω ∂γ, ∀ i, (a i • v i : Lp ℝ 2 γ) ω = a i * ω i := by
      apply ae_all_iff.2
      intro i
      exact (Lp.coeFn_smul (a i) (v i)).trans ((hvcoe i).const_smul (a i))
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl (fun i _ => hω i)
  -- Every finite sum is Gaussian; a cofinal sequence lets us apply Gaussian closure.
  have hgauss (s : Finset I) :
      HasGaussianLaw ((∑ i ∈ s, a i • v i : Lp ℝ 2 γ) : (I → ℝ) → ℝ) γ := by
    have hindw : iIndepFun (fun i (ω : I → ℝ) => a i * ω i) γ :=
      iIndepFun_infinitePi (X := fun i x => a i * x) (by fun_prop)
    have hg (i : s) : HasGaussianLaw (fun ω : I → ℝ => a i * ω i) γ := by
      simpa only [smul_eq_mul] using (hlaw i).hasGaussianLaw.fun_smul (a i)
    have hsum := (hindw.precomp Subtype.val_injective).hasGaussianLaw_fun_sum hg
    have hsum' : HasGaussianLaw (fun ω : I → ℝ => ∑ i ∈ s, a i * ω i) γ := by
      convert hsum using 1
      funext ω
      exact (Finset.sum_coe_sort s (fun i => a i * ω i)).symm
    exact hsum'.congr (hfincoe s).symm
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset I))
  have hVgauss := hasGaussianLaw_of_tendsto_L2 γ
    (fun n => ∑ i ∈ s n, a i • v i) V (fun n => hgauss (s n)) (hlim.comp hs)
  -- The mean and second moment are the limits of the corresponding finite-sum moments.
  have hfinmean (s : Finset I) :
      (∫ ω, (∑ i ∈ s, a i • v i : Lp ℝ 2 γ) ω ∂γ) = 0 := by
    rw [integral_congr_ae (hfincoe s), integral_finsetSum s
      (fun i _ => ((hmem i).integrable one_le_two).const_mul (a i))]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero]
  have hVmean : (∫ ω, V ω ∂γ) = 0 := by
    apply tendsto_nhds_unique ((continuous_integral_L2 γ).tendsto V |>.comp hlim)
    simpa only [Function.comp_def, hfinmean] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset I => (0 : ℝ)) atTop (𝓝 0))
  have hVsecond : (∫ ω, V ω ^ 2 ∂γ) = ∑' i, a i ^ 2 := by
    rw [(MeasureTheory.L2.integrable_sq_and_integral_eq_norm_sq V).2]
    apply tendsto_nhds_unique (hlim.norm.pow 2)
    have hasum : Tendsto (fun s : Finset I => ∑ i ∈ s, a i ^ 2) atTop
        (𝓝 (∑' i, a i ^ 2)) := ha.hasSum
    simpa only [hnorm] using hasum
  refine ⟨V, (Lp.stronglyMeasurable V).measurable, Lp.memLp V, hVgauss,
    ⟨(Lp.memLp V).integrable one_le_two, hVmean⟩,
    ⟨(MeasureTheory.L2.integrable_sq_and_integral_eq_norm_sq V).1, hVsecond⟩, ?_⟩
  -- The `L²` tail norm is exactly the integral of the squared whole-sum error.
  intro ε hε
  have htail : Tendsto (fun s : Finset I => ‖(∑ i ∈ s, a i • v i) - V‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using (hlim.sub_const V).norm.pow 2
  obtain ⟨F, hF⟩ := eventually_atTop.1 (htail.eventually_lt_const hε)
  refine ⟨F, fun F' hFF' => ?_⟩
  have hcoe : ((∑ i ∈ F', a i • v i) - V : Lp ℝ 2 γ) =ᵐ[γ]
      fun ω => (∑ i ∈ F', a i * ω i) - V ω :=
    (Lp.coeFn_sub _ _).trans ((hfincoe F').sub (EventuallyEq.rfl))
  have hsq : (fun ω => ((∑ i ∈ F', a i • v i) - V : Lp ℝ 2 γ) ω ^ 2) =ᵐ[γ]
      fun ω => ((∑ i ∈ F', a i * ω i) - V ω) ^ 2 :=
    hcoe.fun_comp (fun x : ℝ => x ^ 2)
  refine ⟨(MeasureTheory.L2.integrable_sq_and_integral_eq_norm_sq _).1.congr hsq, ?_⟩
  rw [← integral_congr_ae hsq,
    (MeasureTheory.L2.integrable_sq_and_integral_eq_norm_sq _).2]
  exact hF F' hFF'

end HermiteSobolev
