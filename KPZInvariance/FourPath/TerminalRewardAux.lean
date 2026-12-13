module

public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance.TerminalRewardAux

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Linear changes of variables preserve a uniform derivative bound; [BI-4.4]. -/
theorem bound_comp_linear {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (n : ℕ)
    (hb : ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C * ‖L‖₊ ^ n, fun x => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ∏ _j : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ C * ‖L‖ ^ n := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        mul_le_mul_of_nonneg_right (hC (L x)) (by positivity : 0 ≤ ∏ _j : Fin n, ‖L‖)
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

/-- A bounded linear map on the output preserves uniform derivative bounds; [BI-4.4]. -/
theorem bound_linear_comp {f : E → F} (hf : ContDiff ℝ ∞ f)
    (L : F →L[ℝ] G) (n : ℕ)
    (hb : ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (L ∘ f) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨‖L‖₊ * C, fun x => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg L))

/-- Addition preserves a uniform derivative bound; [BI-4.4]. -/
theorem bound_add {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (hb : ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (hc : ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (fun x => f x + g x) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨D, hD⟩ := hc
  refine ⟨C + D, fun x => ?_⟩
  rw [fun_iteratedFDeriv_add_apply (hf.of_le (by simp) |>.contDiffAt)
    (hg.of_le (by simp) |>.contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))

/-- Finite sums preserve uniform derivative bounds; [BI-4.4]. -/
theorem bound_sum {ι : Type*} (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (n : ℕ)
    (hb : ∀ i ∈ s, ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (fun x => ∑ i ∈ s, f i x) x‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun x => ?_⟩
    simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiff ℝ ∞ (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hb' := ih hs (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have h := bound_add (hf i (Finset.mem_insert_self i s))
      (ContDiff.sum hs) n (hb i (Finset.mem_insert_self i s)) hb'
    simpa only [Finset.sum_insert hi] using h

/-- The scale-uniform covariance derivative bound gives a fixed-scale bound; [BI-4.4]. -/
theorem covariance_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (φ.covariance ε) x‖ ≤ C := by
  obtain ⟨_Cφ, CR, _hCφ, hCR, hb⟩ := φ.derivative_bounds_provider n
  have hC : 0 ≤ ((ε : ℝ)⁻¹) ^ (n + 1) * CR :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr ε.property.le) _) hCR
  refine ⟨⟨((ε : ℝ)⁻¹) ^ (n + 1) * CR, hC⟩, fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (hb ε x).2

/-- The bounded covariance primitive has bounded derivatives of every order; [BI-4.4]. -/
theorem primitive_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (n : ℕ) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ n (φ.covariancePrimitive ε) x‖ ≤ C := by
  have hp := φ.covariancePrimitive_properties_provider ε
  cases n with
  | zero =>
    refine ⟨1, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (hp.2.2.2.2.1 x).trans (by norm_num)
  | succ n =>
    obtain ⟨C, hC⟩ := covariance_bound φ ε n
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ',
      show deriv (φ.covariancePrimitive ε) = φ.covariance ε from
        funext (fun x => (hp.2.2.2.1 x).deriv),
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC x

end KPZInvariance.TerminalRewardAux
