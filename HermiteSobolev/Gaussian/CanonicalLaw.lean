module

public import HermiteSobolev.Frozen.Gaussian.IsCanonicalLaw
public import HermiteSobolev.Gaussian.DualSeries
public import HermiteSobolev.Gaussian.ScalarSeries
public import HermiteSobolev.Space.Inclusion
public import HermiteSobolev.Space.DualBorel
import HermiteSobolev.Hermite.Coefficients
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The canonical Gaussian law

The reciprocal Hermite weights synthesize a measurable dual Gaussian series.
Its evaluations agree with the scalar Gaussian series, so their variance is
the squared inclusion norm. Double-dual evaluation and characteristic-functional
uniqueness determine the law (`sec:WNsetting`, KPZ-WN-01).
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

private theorem dual_series_characteristic
    (ι : Inclusion) (Φ : ((ℕ × ℕ) → ℝ) → HDual)
    (hΦ : Measurable Φ)
    (hcoord : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1),
      ∀ i, Φ ω (sobolevBasis i) = (hermiteWeight i)⁻¹ * ω i)
    (f : H) :
    Integrable (fun ω => Complex.exp (Complex.I * (Φ ω f : ℂ)))
      (Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)) ∧
    (∫ ω, Complex.exp (Complex.I * (Φ ω f : ℂ))
      ∂Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)) =
        Complex.exp ((-‖ι.val f‖ ^ 2 / 2 : ℝ) : ℂ) := by
  classical
  let γ := Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)
  -- Every characteristic integrand has modulus one on this probability space.
  have hme : Measurable (fun ω => Complex.exp (Complex.I * (Φ ω f : ℂ))) :=
    Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp ((measurable_evaluation f).comp hΦ)))
  refine ⟨Integrable.of_bound hme.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => (Complex.norm_exp_I_mul_ofReal (Φ ω f)).le), ?_⟩
  let a (i : ℕ × ℕ) := f i / hermiteWeight i
  -- Scalar orthogonal synthesis supplies the Gaussian limit and its moments.
  obtain ⟨Z, hmZ, hZ, hgZ, hmean, hsecond, htail⟩ :=
    exists_scalar_gaussian_series a (Inclusion.norm_sq ι f).1
  let X (s : Finset (ℕ × ℕ)) (ω : (ℕ × ℕ) → ℝ) := ∑ i ∈ s, a i * ω i
  have hmem (i : ℕ × ℕ) : MemLp (fun ω : (ℕ × ℕ) → ℝ => ω i) 2 γ :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1) i)
  have hXm (s : Finset (ℕ × ℕ)) : MemLp (X s) 2 γ :=
    memLp_finsetSum s (fun i _ => (hmem i).const_mul (a i))
  let T (s : Finset (ℕ × ℕ)) : Lp ℝ 2 γ := (hXm s).toLp (X s)
  let V : Lp ℝ 2 γ := hZ.toLp Z
  have hnorm (s : Finset (ℕ × ℕ)) :
      ‖T s - V‖ ^ 2 = ∫ ω, (X s ω - Z ω) ^ 2 ∂γ := by
    rw [← (MeasureTheory.L2.integrable_sq_and_integral_eq_norm_sq (T s - V)).2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T s) V, (hXm s).coeFn_toLp, hZ.coeFn_toLp]
      with ω hsub hT hV
    change T s ω = X s ω at hT
    change V ω = Z ω at hV
    simp only [hsub, Pi.sub_apply, hT, hV]
  have hL2 : Tendsto T atTop (𝓝 V) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨F, hF⟩ := htail (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨F, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖T s - V‖ ^ 2 < ε ^ 2 := (hnorm s).trans_lt (hF s hs).2
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hsq
  -- Evaluating the Hilbert expansion gives the same finite sums almost surely.
  obtain ⟨s, hs⟩ := exists_seq_tendsto (atTop : Filter (Finset (ℕ × ℕ)))
  have hpoint : ∀ᵐ ω ∂γ, Tendsto (fun n => X (s n) ω) atTop (𝓝 (Φ ω f)) := by
    filter_upwards [hcoord] with ω hω
    have hexp := (sobolevBasis.hasSum_repr f).mapL (Φ ω)
    have heq (i : ℕ × ℕ) :
        Φ ω (sobolevBasis.repr f i • sobolevBasis i) = a i * ω i := by
      rw [map_smul, hω i]
      change f i * ((hermiteWeight i)⁻¹ * ω i) = _
      dsimp only [a]
      rw [div_eq_mul_inv, mul_assoc]
    simp only [heq] at hexp
    exact hexp.comp hs
  have hmeasure : TendstoInMeasure γ X atTop Z :=
    (tendstoInMeasure_of_tendsto_Lp hL2).congr
      (fun t => (hXm t).coeFn_toLp) hZ.coeFn_toLp
  have heval : Z =ᵐ[γ] fun ω => Φ ω f :=
    tendstoInMeasure_ae_unique (hmeasure.comp hs)
      (tendstoInMeasure_of_tendsto_ae (fun n => (hXm (s n)).aestronglyMeasurable) hpoint)
  -- The scalar mean and variance identify the characteristic functional.
  have hvar : Var[Z; γ] = ‖ι.val f‖ ^ 2 := by
    rw [variance_eq_sub hZ, hmean.2, zero_pow two_ne_zero, sub_zero]
    change (∫ ω, Z ω ^ 2 ∂γ) = _
    rw [hsecond.2]
    exact (Inclusion.norm_sq ι f).2.symm
  have hchar := hgZ.charFun_map_eq (1 : ℝ)
  simp only [Real.inner_apply, one_mul] at hchar
  rw [hmean.2, hvar, Complex.ofReal_zero, zero_mul, zero_sub] at hchar
  rw [charFun_apply_real, integral_map hmZ.aemeasurable (by fun_prop)] at hchar
  calc
    (∫ ω, Complex.exp (Complex.I * (Φ ω f : ℂ)) ∂γ) =
        ∫ ω, Complex.exp ((Z ω : ℂ) * Complex.I) ∂γ := by
      apply integral_congr_ae
      filter_upwards [heval] with ω hω
      rw [hω, mul_comm]
    _ = Complex.exp ((-‖ι.val f‖ ^ 2 / 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_ofNat, neg_div] using hchar

private theorem canonical_law_unique (ι : Inclusion) (μ ν : Measure HDual)
    (hμ : IsCanonicalLaw ι μ) (hν : IsCanonicalLaw ι ν) : μ = ν := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  have : PolishSpace HDual := HDual.polishSpace
  -- Every continuous functional on the dual is evaluation at a Sobolev test.
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨f, hf⟩ := dual_functional_is_evaluation L
  -- The two canonical characteristic identities coincide at that same test.
  simp only [charFunDual_apply, hf, mul_comm _ Complex.I]
  exact (hμ.2 f).2.trans (hν.2 f).2.symm

/-- The weighted dual Gaussian series gives the unique canonical Borel law
(`sec:WNsetting`, KPZ-WN-01). -/
theorem CanonicalMeasure.exists_unique (ι : Inclusion) :
    ∃! μ : Measure HDual, IsCanonicalLaw ι μ :=
by
  classical
  let γ := Measure.infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1)
  have hw : Summable (fun i : ℕ × ℕ => (hermiteWeight i)⁻¹ ^ 2) := by
    simpa only [inv_pow, hermiteWeight_sq] using summable_reciprocal_hermite_weights
  -- Push forward the measurable, norm-convergent dual series.
  obtain ⟨Φ, hm, hcoord⟩ := exists_measurable_dual_gaussian_series sobolevBasis
    (fun i => (hermiteWeight i)⁻¹) hw
  have hcanonical : IsCanonicalLaw ι (γ.map Φ) := by
    have hp : IsProbabilityMeasure (γ.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine ⟨hp, fun f => ?_⟩
    have he : Measurable (fun φ : HDual =>
        Complex.exp (Complex.I * (evaluation f φ : ℂ))) :=
      Complex.measurable_exp.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_evaluation f)))
    have hc := dual_series_characteristic ι Φ hm hcoord f
    constructor
    · exact (integrable_map_measure he.aestronglyMeasurable hm.aemeasurable).2 hc.1
    · rw [integral_map hm.aemeasurable he.aestronglyMeasurable]
      exact hc.2
  refine ⟨γ.map Φ, hcanonical, fun ν hν => ?_⟩
  exact canonical_law_unique ι ν (γ.map Φ) hν hcanonical

/-- The canonical Borel Gaussian law exists uniquely (`sec:WNsetting`, KPZ-WN-01). -/
theorem exists_unique_canonical_law_provider (ι : Inclusion) :
    ∃! μ : Measure HDual, IsCanonicalLaw ι μ :=
  CanonicalMeasure.exists_unique ι

end HermiteSobolev

end
