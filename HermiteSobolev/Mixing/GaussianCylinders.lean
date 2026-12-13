module

public import HermiteSobolev.Gaussian.FiniteDensity
public import HermiteSobolev.Gaussian.CovarianceLimit
public import HermiteSobolev.Measure.ScheffeVariation
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Mixing of finite Gaussian cylinders

For `prop:mixing` in `sec:WNsetting`, combine a standard Gaussian vector with its
measure-preserving iterates. Its covariance has identity diagonal blocks and
cross blocks tending to zero. Covariance convergence in total variation then
gives convergence on every measurable rectangle.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

private theorem tendsto_measure_of_totalVariation
    {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) (Q : Measure E)
    [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure Q]
    (h : Tendsto (fun n =>
      (((P n).toSignedMeasure - Q.toSignedMeasure).totalVariation Set.univ))
      atTop (𝓝 0)) (s : Set E) (hs : MeasurableSet s) :
    Tendsto (fun n => P n s) atTop (𝓝 (Q s)) := by
  -- Full variation bounds the real-valued probability difference on a set.
  have hb (n : ℕ) : ‖(P n).real s - Q.real s‖ ≤
      ((P n).toSignedMeasure - Q.toSignedMeasure).totalVariation.real Set.univ := by
    have hn := SignedMeasure.norm_le_totalVariation
      ((P n).toSignedMeasure - Q.toSignedMeasure) s
    rw [sub_apply, Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable hs] at hn
    exact hn.trans (measureReal_mono (Set.subset_univ s))
  have hr := squeeze_zero (fun n => norm_nonneg ((P n).real s - Q.real s)) hb
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h)
  have ht : Tendsto (fun n => (P n s).toReal) atTop (𝓝 (Q s).toReal) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hr
  exact (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (P n) s)
    (measure_ne_top Q s)).mp ht

/-- Finite Gaussian cylinders mix when their cross correlations vanish
(`prop:mixing`, `sec:WNsetting`). -/
theorem finite_gaussian_cylinder_mixing
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → Ω) (hT : MeasurePreserving T P P)
    (k : ℕ) (Y : Fin k → Ω → ℝ)
    (hY : ∀ i, Measurable (Y i))
    (hstd : P.map (fun ω i => Y i ω) =
      Measure.pi (fun _ : Fin k => gaussianReal 0 1))
    (hjoint : ∀ n : ℕ,
      IsGaussianProcess
        (Sum.elim Y (fun i ω => Y i ((T^[n]) ω))) P)
    (hcross : ∀ i j,
      (∀ n : ℕ, Integrable (fun ω => Y i ω * Y j ((T^[n]) ω)) P) ∧
      Tendsto (fun n : ℕ => ∫ ω, Y i ω * Y j ((T^[n]) ω) ∂P)
        atTop (𝓝 0))
    (A B : Set (Fin k → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ =>
      P (((fun ω i => Y i ω) ⁻¹' A) ∩
        (T^[n]) ⁻¹' ((fun ω i => Y i ω) ⁻¹' B)))
      atTop
      (𝓝 (P ((fun ω i => Y i ω) ⁻¹' A) *
        P ((fun ω i => Y i ω) ⁻¹' B))) := by
  classical
  let F : Ω → EuclideanSpace ℝ (Fin k) :=
    fun ω => WithLp.toLp 2 (fun i => Y i ω)
  have hF : Measurable F := by fun_prop
  -- The prescribed product law gives zero means and identity covariance.
  have hFmap : P.map F = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    rw [show F = WithLp.toLp 2 ∘ (fun ω i => Y i ω) from rfl,
      ← Measure.map_map (by fun_prop) (Measurable.of_eval hY),
      hstd, map_pi_eq_stdGaussian]
  have hmean (i : Fin k) : (∫ ω, Y i ω ∂P) = 0 := by
    have hi := integral_map hF.aemeasurable
      (by fun_prop : AEStronglyMeasurable (EuclideanSpace.proj i) (P.map F))
    rw [hFmap, integral_strongDual_stdGaussian] at hi
    exact hi.symm
  have hcov (i j : Fin k) : covariance (Y i) (Y j) P =
      (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
    have hc := covariance_map_fun
      (by fun_prop : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin k) => z i)
        (P.map F))
      (by fun_prop : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin k) => z j)
        (P.map F)) hF.aemeasurable
    rw [hFmap, ← multivariateGaussian_zero_one] at hc
    rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one] at hc
    exact hc.symm
  -- The two coordinate blocks share one finite sum index.
  let J := Fin k ⊕ Fin k
  let V : ℕ → J → Ω → ℝ :=
    fun n i => Sum.elim Y (fun i ω => Y i ((T^[n]) ω)) i
  let X : ℕ → Ω → EuclideanSpace ℝ J :=
    fun n ω => WithLp.toLp 2 (fun i => V n i ω)
  have hG (n : ℕ) : HasGaussianLaw (X n) P :=
    (hjoint n).hasGaussianLaw_fintype.toLp_pi 2
  have hmem (n : ℕ) (i : J) : MemLp (V n i) 2 P :=
    ((hjoint n).hasGaussianLaw_eval i).memLp_two
  have hm (n : ℕ) (i : J) : (∫ ω, V n i ω ∂P) = 0 := by
    cases i with
    | inl i => exact hmean i
    | inr i =>
      have hi := integral_map (μ := P) (hT.iterate n).measurable.aemeasurable
        (hY i).aestronglyMeasurable
      rw [(hT.iterate n).map_eq, hmean] at hi
      exact hi.symm
  have hXm (n : ℕ) : Integrable (X n) P ∧ (∫ ω, X n ω ∂P) = 0 := by
    refine ⟨(hG n).integrable, ?_⟩
    ext i
    have hi := (EuclideanSpace.proj i).integral_comp_comm (hG n).integrable
    change (EuclideanSpace.proj i) (∫ ω, X n ω ∂P) = 0
    rw [← hi]
    exact hm n i
  -- The joint Gaussian law is determined by this covariance matrix.
  let S : ℕ → Matrix J J ℝ :=
    fun n i j => covariance (V n i) (V n j) P
  have hS (n : ℕ) : (S n).PosSemidef := covariance_matrix_posSemidef (hmem n)
  have hmap (n : ℕ) : P.map (X n) = multivariateGaussian 0 (S n) :=
    ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_of_integral_eq_zero P (X n) (hG n) (hXm n)
  -- Invariance fixes both diagonal blocks, and the cross blocks tend to zero.
  have hlim (i j : J) : Tendsto (fun n => S n i j)
      atTop (𝓝 ((1 : Matrix J J ℝ) i j)) := by
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa only [S, V, Sum.elim_inl, hcov, Matrix.one_apply,
          Sum.inl.injEq] using
          (tendsto_const_nhds (x := (1 : Matrix (Fin k) (Fin k) ℝ) i j))
      | inr j =>
        simpa only [S, V, Sum.elim_inl, Sum.elim_inr, covariance, hm,
          sub_zero, Matrix.one_apply, Sum.inl_ne_inr, ite_false]
          using (hcross i j).2
    | inr i =>
      cases j with
      | inl j =>
        simpa only [S, V, Sum.elim_inl, Sum.elim_inr,
          covariance, hm, sub_zero, Matrix.one_apply,
          Sum.inr_ne_inl, ite_false, mul_comm]
          using (hcross j i).2
      | inr j =>
        have hc (n : ℕ) : S n (Sum.inr i) (Sum.inr j) =
            (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
          have ht := covariance_map_fun (μ := P) (hY i).aestronglyMeasurable
            (hY j).aestronglyMeasurable (hT.iterate n).measurable.aemeasurable
          rw [(hT.iterate n).map_eq, hcov] at ht
          exact ht.symm
        simpa only [hc, Matrix.one_apply, Sum.inr.injEq] using
          (tendsto_const_nhds (x := (1 : Matrix (Fin k) (Fin k) ℝ) i j))
  have hTV := (ProbabilityTheory.tendsto_totalVariation_multivariateGaussian_of_tendsto_covariance S hS hlim).2
  -- The limiting standard Gaussian splits into the two independent blocks.
  let g : EuclideanSpace ℝ J → (Fin k → ℝ) × (Fin k → ℝ) :=
    fun z => ((fun i => z (Sum.inl i)), (fun i => z (Sum.inr i)))
  have hg : Measurable g := by fun_prop
  have hprod : MeasurePreserving g (stdGaussian (EuclideanSpace ℝ J))
      ((Measure.pi (fun _ : Fin k => gaussianReal 0 1)).prod
        (Measure.pi (fun _ : Fin k => gaussianReal 0 1))) := by
    refine ⟨hg, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map hg (by fun_prop)]
    exact (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin k ⊕ Fin k => gaussianReal 0 1)).map_eq
  let R := g ⁻¹' (A ×ˢ B)
  have hR : MeasurableSet R := hg (hA.prod hB)
  have hmass : stdGaussian (EuclideanSpace ℝ J) R =
      P ((fun ω i => Y i ω) ⁻¹' A) * P ((fun ω i => Y i ω) ⁻¹' B) := by
    rw [hprod.measure_preimage (hA.prod hB).nullMeasurableSet, Measure.prod_prod,
      ← hstd, Measure.map_apply (Measurable.of_eval hY) hA,
      Measure.map_apply (Measurable.of_eval hY) hB]
  -- Bound the rectangle-event error by full signed variation.
  have ht := tendsto_measure_of_totalVariation
    (fun n => multivariateGaussian (0 : EuclideanSpace ℝ J) (S n))
    (stdGaussian (EuclideanSpace ℝ J)) hTV R hR
  simp_rw [← hmap, Measure.map_apply_of_aemeasurable (hG _).aemeasurable hR] at ht
  rw [hmass] at ht
  exact ht

end HermiteSobolev
