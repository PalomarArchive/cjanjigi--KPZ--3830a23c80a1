module

public import GaussianAnalysis.Concentration.PositiveMixture
public import GaussianAnalysis.Law.Orthonormal

/-! # Finite-coordinate graphs of projected Wick mixtures

The scalar and Hilbert-gradient identifications in [BI-4.3] use the same
fixed-test coordinate identity and product Fubini. Each identification takes
only its own mixture witness.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal

section
variable {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace Ω] [MeasurableSpace A]

omit [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- A projected Wick exponential is the finite-coordinate Wick exponential
at the same projected test, as used in [BI-4.3]. -/
theorem wickExp_starProjection_eq_ae
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) (h : H) :
    wickExp W (K.starProjection h) =ᵐ[P] fun ω =>
      wickExp (fun u q : K => inner ℝ u q) (K.orthogonalProjectionOnto h)
        (∑ i, W (e i) ω • e i) := by
  -- Expand the projection in the prescribed orthonormal coordinates.
  have hproj : K.starProjection h =
      ∑ i, inner ℝ (e i : H) h • (e i : H) := by
    simpa using congrArg (fun x : K => (x : H))
      (e.orthogonalProjectionOnto_apply_eq_sum h)
  have hl := hW.sum_ae Finset.univ (fun i => inner ℝ (e i : H) h)
    (fun i => (e i : H))
  rw [← hproj] at hl
  have hcoord : W (K.starProjection h) =ᵐ[P] fun ω =>
      inner ℝ (K.orthogonalProjectionOnto h) (∑ i, W (e i) ω • e i) := by
    filter_upwards [hl] with ω hω
    rw [hω]
    simp only [inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    congr 1
    exact ((K.inner_orthogonalProjectionOnto_eq_of_mem_right (e i) h).trans
      (real_inner_comm _ _)).symm
  -- The subtype projection has the same norm as its ambient value.
  exact hcoord.fun_comp (fun x => Real.exp (x - ‖K.starProjection h‖ ^ 2 / 2))

/-- Product Fubini gives the projected Wick coordinate identity for almost
every parameter in almost every environment, as required in [BI-4.3]. -/
theorem wickExp_starProjection_comp_eq_ae
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hj : Measurable (fun p : H × Ω => W p.1 p.2))
    (μ : Measure A) [IsProbabilityMeasure μ] (k : A → H) (hk : Measurable k)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      wickExp W (K.starProjection (k a)) ω =
        wickExp (fun u q : K => inner ℝ u q) (K.orthogonalProjectionOnto (k a))
          (∑ i, W (e i) ω • e i) := by
  have := hW.2.1.isProbabilityMeasure
  let kp := fun a => K.orthogonalProjectionOnto (k a)
  let B := fun ω => ∑ i, W (e i) ω • e i
  have hkp : Measurable kp := K.orthogonalProjectionOnto.continuous.measurable.comp hk
  have hB : Measurable B := Finset.measurable_sum _ fun i _ => (hW.1 (e i)).smul_const _
  -- Both sides are jointly measurable, so the fixed-test events can be swapped.
  have hmleft : Measurable (fun p : A × Ω => wickExp W (K.starProjection (k p.1)) p.2) :=
    ((hj.comp (((K.starProjection.continuous.measurable.comp hk).comp
      measurable_fst).prodMk measurable_snd)).sub
      (((K.starProjection.continuous.measurable.comp hk).comp
        measurable_fst).norm.pow_const 2 |>.div_const 2)).exp
  have hmright : Measurable (fun p : A × Ω =>
      wickExp (fun u q : K => inner ℝ u q) (kp p.1) (B p.2)) :=
    (((hkp.comp measurable_fst).inner (hB.comp measurable_snd)).sub
      ((hkp.comp measurable_fst).norm.pow_const 2 |>.div_const 2)).exp
  exact (Measure.ae_ae_comm
    (hmleft.stronglyMeasurable.measurableSet_eq_fun hmright.stronglyMeasurable)).mp
    (ae_of_all μ fun a => wickExp_starProjection_eq_ae P W hW K n e (k a))

/-- The scalar projected Wick graph identifies the finite-coordinate mixture
without requiring a vector witness, as in the scalar Fatou step of [BI-4.3]. -/
theorem projected_mixture_scalar_coordinate_graph
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hj : Measurable (fun p : H × Ω => W p.1 p.2))
    (μ : Measure A) [IsProbabilityMeasure μ] (k : A → H) (hk : Measurable k)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K)
    (zm : K → ℝ)
    (hzm : IsGaussianExponentialMixture μ (fun a => K.orthogonalProjectionOnto (k a)) zm)
    (z : Ω → ℝ) (hz : IsWickMixture P W μ (K.starProjection ∘ k) z) :
    z =ᵐ[P] fun ω => zm (∑ i, W (e i) ω • e i) := by
  have he := wickExp_starProjection_comp_eq_ae P W hW hj μ k hk K n e
  -- Identify the integrals on the same scalar mixture graph.
  filter_upwards [hz, he] with ω hzω hω
  rw [hzω.2, (hzm _).2]
  exact integral_congr_ae hω

/-- The projected vector Wick graph identifies the Hilbert gradient of the
finite-coordinate mixture, using its bounded-kernel derivative in [BI-4.3]. -/
theorem projected_mixture_vector_coordinate_graph
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hj : Measurable (fun p : H × Ω => W p.1 p.2))
    (μ : Measure A) [IsProbabilityMeasure μ] (k : A → H) (hk : Measurable k)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K)
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ a, ‖K.orthogonalProjectionOnto (k a)‖ ≤ R)
    (zm : K → ℝ)
    (hzm : IsGaussianExponentialMixture μ (fun a => K.orthogonalProjectionOnto (k a)) zm)
    (M : Ω → H) (hM : IsWickVectorMixture P W μ (K.starProjection ∘ k) M) :
    M =ᵐ[P] fun ω => ((gradient zm (∑ i, W (e i) ω • e i) : K) : H) := by
  let kp := fun a => K.orthogonalProjectionOnto (k a)
  have hkp : Measurable kp := K.orthogonalProjectionOnto.continuous.measurable.comp hk
  have hg (q : K) := hasGradientAt_gaussianExponentialMixture_provider
    μ kp hkp R hR hb zm hzm q
  have he := wickExp_starProjection_comp_eq_ae P W hW hj μ k hk K n e
  -- Commute the subtype inclusion with the integrable gradient formula.
  filter_upwards [hM, he] with ω hMω hω
  rw [hMω.2, (hg _).2.1.gradient]
  change _ = K.subtypeL (∫ a, wickExp
    (fun h x : K => inner ℝ h x) (kp a) (∑ i, W (e i) ω • e i) • kp a ∂μ)
  rw [← K.subtypeL.integral_comp_comm (hg _).1]
  apply integral_congr_ae
  filter_upwards [hω] with a ha
  exact congrArg (fun t => t • K.starProjection (k a)) ha

end
end GaussianAnalysis
end
