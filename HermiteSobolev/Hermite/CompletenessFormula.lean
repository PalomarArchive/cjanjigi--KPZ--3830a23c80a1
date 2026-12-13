module

public import HermiteSobolev.Hermite.GaussianSchwartz
public import HermiteSobolev.Measure.FourierUniqueness
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import HermiteSobolev.Hermite.Orthonormal
public import HermiteSobolev.Hermite.SchwartzFormula
public import HermiteSobolev.Hermite.PolynomialSpan
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Completeness of the Hermite functions

A proof of the completeness input cited in `sec:WNsetting`: polynomial
triangularity yields Gaussian moments, exponential integrability yields Fourier
uniqueness, and the trivial orthogonal complement constructs the Hilbert basis. -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped SchwartzMap Topology ENNReal

private theorem integrable_exp_abs_mul_gaussian
    (v : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * |x|) *
      |v x * Real.exp (-(x ^ 2) / 2)|) := by
  -- A weaker Gaussian absorbs the linear exponential weight.
  obtain ⟨g, hg, _⟩ := exists_unique_gaussian_schwartz (1 / 4) (by norm_num)
  have hweight : MemLp (fun x : ℝ =>
      Real.exp (a * |x|) * Real.exp (-(x ^ 2) / 2)) 2 volume := by
    apply ((g.memLp 2 volume).const_mul (Real.exp (a ^ 2))).mono'
      (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
      hg, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs := sq_nonneg (a - |x| / 2)
    nlinarith only [hs, sq_abs x]
  have hi := (Lp.memLp v).norm.integrable_mul hweight
  convert hi using 1
  ext x
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  ring

private theorem fourier_integrals_eq_zero_of_moments
    (r : ℝ → ℝ)
    (hexp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * |x|) * |r x|))
    (hmom : ∀ n : ℕ, Integrable (fun x => x ^ n * r x) ∧
      (∫ x, x ^ n * r x) = 0) (u : ℝ) :
    Integrable (fun x => Complex.exp (Complex.I * (inner ℝ u x : ℂ)) * (r x : ℂ)) ∧
      (∫ x, Complex.exp (Complex.I * (inner ℝ u x : ℂ)) * (r x : ℂ)) = 0 := by
  let F : ℕ → ℝ → ℂ := fun n x =>
    (Complex.I * (u : ℂ)) ^ n / (n.factorial : ℂ) * ((x ^ n * r x : ℝ) : ℂ)
  let B : ℕ → ℝ → ℝ := fun n x =>
    (|u| * |x|) ^ n / (n.factorial : ℝ) * |r x|
  have hsumB (x : ℝ) : HasSum (fun n => B n x)
      (Real.exp (|u| * |x|) * |r x|) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (|u| * |x|)).mul_right |r x|
  have hnorm (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ B n x := by
    dsimp [F, B]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hsumF (x : ℝ) : HasSum (fun n => F n x)
      (Complex.exp (Complex.I * (inner ℝ u x : ℂ)) * (r x : ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    convert (NormedSpace.expSeries_div_hasSum_exp
      (Complex.I * (u : ℂ) * (x : ℂ))).mul_right (r x : ℂ) using 1
    · ext n
      dsimp [F]
      push_cast
      ring
    · simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
      ring_nf
  -- Exponential integrability permits termwise integration of the Fourier series.
  have hs := hasSum_integral_of_dominated_convergence B
    (fun n => ((hmom n).1.ofReal.const_mul _).aestronglyMeasurable)
    (fun n => ae_of_all _ (hnorm n))
    (ae_of_all _ (fun x => (hsumB x).summable))
    ((hexp |u|).congr (ae_of_all _ (fun x => (hsumB x).tsum_eq.symm)))
    (ae_of_all _ hsumF)
  have hzero (n : ℕ) : (∫ x, F n x) = 0 := by
    dsimp [F]
    rw [integral_const_mul, integral_complex_ofReal, (hmom n).2,
      Complex.ofReal_zero, mul_zero]
  constructor
  · apply ((hmom 0).1.congr (by simp)).ofReal.bdd_mul (c := 1)
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        Complex.exp (Complex.I * (inner ℝ u x : ℂ)))).aestronglyMeasurable
    · exact ae_of_all _ (fun x => by simp [Complex.norm_exp])
  · simp_rw [hzero] at hs
    exact hs.unique (hasSum_zero)

/-- Vanishing Gaussian-weighted moments force an L² function to vanish,
by the exponential series and Fourier uniqueness (`sec:WNsetting`). -/
theorem ae_eq_zero_of_gaussian_moments
    (v : Lp ℝ 2 (volume : Measure ℝ))
    (hmom : ∀ n : ℕ,
      Integrable (fun x : ℝ => x ^ n * (v x * Real.exp (-(x ^ 2) / 2))) ∧
        (∫ x : ℝ, x ^ n * (v x * Real.exp (-(x ^ 2) / 2))) = 0) :
    (v : ℝ → ℝ) =ᵐ[volume] 0 := by
  -- Cauchy–Schwarz supplies every exponential moment of the weighted density.
  let r : ℝ → ℝ := fun x => v x * Real.exp (-(x ^ 2) / 2)
  have hint : Integrable r := (hmom 0).1.congr (by simp [r])
  -- Its Fourier integrals vanish term by term, so the density is zero a.e.
  have hz := ae_eq_zero_of_fourier_integrals_eq_zero volume r hint
    (fourier_integrals_eq_zero_of_moments r
      (integrable_exp_abs_mul_gaussian v) hmom)
  filter_upwards [hz] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)

private theorem integral_eq_zero_on_hermite_span
    (h : ℕ → ℝ → ℝ) (e : ℕ → SchwartzMap ℝ ℝ)
    (he : ∀ n x, e n x = h n x)
    (v : Lp ℝ 2 (volume : Measure ℝ))
    (hv : v ∈ (Submodule.span ℝ
      (Set.range (fun n => (e n).toLp 2 (volume : Measure ℝ))))ᗮ)
    (f : ℝ → ℝ) (hf : f ∈ Submodule.span ℝ (Set.range h)) :
    MemLp f 2 volume ∧ Integrable (fun x => f x * v x) volume ∧
      (∫ x, f x * v x) = 0 := by
  have hspan : MemLp f 2 volume ∧ (∫ x, f x * v x) = 0 := by
    -- Orthogonality gives vanishing integrals on the generators.
    have hgen (n : ℕ) : MemLp (h n) 2 volume ∧
        (∫ x, h n x * v x) = 0 := by
      have hae : ((e n).toLp 2 (volume : Measure ℝ) : ℝ → ℝ) =ᵐ[volume] h n :=
        ((e n).coeFn_toLp 2 volume).trans (ae_of_all _ (he n))
      refine ⟨memLp_congr_ae (ae_of_all _ (he n)) |>.mp ((e n).memLp 2 volume), ?_⟩
      have hi := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self n)) hv
      rw [L2.inner_def] at hi
      calc
        (∫ x, h n x * v x) =
            ∫ x, inner ℝ ((e n).toLp 2 (volume : Measure ℝ) x) (v x) := by
          apply integral_congr_ae
          filter_upwards [hae] with x hx
          simp only [hx, RCLike.inner_apply, conj_trivial]
          exact mul_comm _ _
        _ = 0 := hi
    -- Integrability and the zero pairing are preserved by finite linear combinations.
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      exact hgen n
    | zero => simp only [Pi.zero_apply, zero_mul, integral_zero, and_true]; exact MemLp.zero
    | add f g _ _ hfin hgin =>
      refine ⟨hfin.1.add hgin.1, ?_⟩
      simp only [Pi.add_apply, add_mul]
      rw [integral_add (f := fun x => f x * v x) (g := fun x => g x * v x)
        (hfin.1.integrable_mul (Lp.memLp v))
        (hgin.1.integrable_mul (Lp.memLp v)), hfin.2, hgin.2, add_zero]
    | smul c f _ hfin =>
      refine ⟨hfin.1.const_smul c, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hfin.2, mul_zero]
  exact ⟨hspan.1, hspan.1.integrable_mul (Lp.memLp v), hspan.2⟩

/-- The Hermite functions determine a unique Hilbert basis of Lebesgue L²
(the completeness input cited in `sec:WNsetting`). -/
theorem exists_unique_hermite_hilbertBasis :
    ∃! b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℝ) =ᵐ[volume] hermite n := by
  classical
  -- Choose the already proved Schwartz representatives of the Hermite functions.
  choose e he using fun n => (exists_unique_hermite_schwartz n).exists
  have hon := Hermite.orthonormal e he
  have hbot : (Submodule.span ℝ
      (Set.range (fun n => (e n).toLp 2 (volume : Measure ℝ))))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    -- Polynomial triangularity turns orthogonality into all Gaussian moments.
    have hc : (Real.pi ^ (1 / 4 : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _))
    have hmom (k : ℕ) :
        Integrable (fun x : ℝ => x ^ k * (v x * Real.exp (-(x ^ 2) / 2))) ∧
          (∫ x : ℝ, x ^ k * (v x * Real.exp (-(x ^ 2) / 2))) = 0 := by
      have h_moment_pairing := integral_eq_zero_on_hermite_span hermite e he v hv _
        (gaussian_monomial_mem_hermite_span k)
      let c : ℝ := (Real.pi ^ (1 / 4 : ℝ))⁻¹
      have heq : (fun x : ℝ => c⁻¹ *
          ((x ^ k * groundHermite x) * v x)) =
          (fun x : ℝ => x ^ k * (v x * Real.exp (-(x ^ 2) / 2))) := by
        funext x
        unfold groundHermite
        calc
          _ = (c⁻¹ * c) * (x ^ k * (v x * Real.exp (-(x ^ 2) / 2))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]
      constructor
      · rw [← heq]
        exact h_moment_pairing.2.1.const_mul c⁻¹
      · rw [← heq, integral_const_mul, h_moment_pairing.2.2, mul_zero]
    -- The exponential series and Fourier uniqueness annihilate the weighted density.
    apply Lp.ext
    exact (ae_eq_zero_of_gaussian_moments v hmom).trans (Lp.coeFn_zero ℝ 2 volume).symm
  -- The complete orthonormal family is a Hilbert basis with the desired representatives.
  let b := HilbertBasis.mkOfOrthogonalEqBot hon hbot
  have hb : ∀ n, (b n : ℝ → ℝ) =ᵐ[volume] hermite n := by
    intro n
    have hbn : b n = (e n).toLp 2 (volume : Measure ℝ) :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hon hbot) n
    rw [hbn]
    exact ((e n).coeFn_toLp 2 volume).trans (ae_of_all _ (he n))
  refine ⟨b, hb, ?_⟩
  -- A Hilbert basis is determined by its vectors, and L² vectors by a.e. equality.
  intro b' hb'
  apply DFunLike.ext
  intro n
  exact Lp.ext ((hb' n).trans (hb n).symm)


end HermiteSobolev
