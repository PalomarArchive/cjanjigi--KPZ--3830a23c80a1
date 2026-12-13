module

public import GaussianAnalysis.Frozen.BI.A5Wick.WickExp
public import GaussianAnalysis.Frozen.BI.A5Wick.GaussianCoordinateSigma
public import GaussianAnalysis.Frozen.BI.A5Wick.IsWickMixture
public import GaussianAnalysis.Frozen.BI.A5Wick.IsWickVectorMixture

public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Isonormal.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Wick exponentials and finite Gaussian projections

General isonormal identities used in BI-3.1a, BI-4.3, BI-4.4, BI-5.2 and BI-6.1.
This module supplies the deterministic-test moment and conditioning identities.

`Submodule.starProjection` is Mathlib's orthogonal projection with values in
the ambient Hilbert space. `MeasureTheory.condExp` is its Bochner conditional
expectation, including for Hilbert-valued random variables.

Guarded graph predicates identify the scalar and Hilbert-vector mixtures
on their almost surely integrable sections.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

section Definitions

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]





example (W : H → Ω → ℝ) (h : H) (ω : Ω) :
    wickExp W h ω = Real.exp (W h ω - ‖h‖ ^ 2 / 2) := by
  rfl

example {ι : Type*} (W : H → Ω → ℝ) (e : ι → H) :
    gaussianCoordinateSigma W e =
      ⨆ i, MeasurableSpace.comap (W (e i)) (borel ℝ) := by
  rfl

variable {A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]





example (P : Measure Ω) (W : H → Ω → ℝ)
    (ν : Measure A) (k : A → H) (z : Ω → ℝ) :
    IsWickMixture P W ν k z ↔
      ∀ᵐ ω ∂P, Integrable (fun a => wickExp W (k a) ω) ν ∧
        z ω = ∫ a, wickExp W (k a) ω ∂ν := by
  rfl

example (P : Measure Ω) (W : H → Ω → ℝ)
    (ν : Measure A) (k : A → H) (M : Ω → H) :
    IsWickVectorMixture P W ν k M ↔
      ∀ᵐ ω ∂P, Integrable (fun a => wickExp W (k a) ω • k a) ν ∧
        M ω = ∫ a, wickExp W (k a) ω • k a ∂ν := by
  rfl

end Definitions

section DeterministicTests

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace Ω]

/-- Wick exponentials are positive measurable random variables.
Used for the positive path weights in BI-3.1a and BI-4.3. -/
theorem measurable_and_pos_wickExp_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (h : H) :
    Measurable (wickExp W h) ∧ ∀ ω, 0 < wickExp W h ω := by
  exact ⟨((hW.1 h).sub measurable_const).exp, fun _ => Real.exp_pos _⟩

private theorem integral_exp_mul_isonormal
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (h : H) (p : ℝ) :
    Integrable (fun ω => Real.exp (p * W h ω)) P ∧
    (∫ ω, Real.exp (p * W h ω) ∂P) = Real.exp (p ^ 2 * ‖h‖ ^ 2 / 2) := by
  -- Identify the centered Gaussian coordinate and its variance.
  have hvar : Var[W h; P] = ‖h‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (hW.1 h).aemeasurable (hW.2.2.1 h).2]
    simpa only [sq, real_inner_self_eq_norm_sq] using (hW.2.2.2.2 h h).2
  have hlaw : HasLaw (W h) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) P :=
    ⟨(hW.1 h).aemeasurable, by
      rw [(hW.2.1.hasGaussianLaw_eval h).map_eq_gaussianReal,
        (hW.2.2.1 h).2, hvar]⟩
  -- Apply the scalar Gaussian exponential formula.
  refine ⟨hlaw.integrable_comp (integrable_exp_mul_gaussianReal p), ?_⟩
  simpa [mgf, Real.toNNReal_of_nonneg (sq_nonneg ‖h‖), mul_comm] using
    mgf_gaussianReal hlaw p

/-- The exponential moment of a finite linear combination of centered
isonormal evaluations is the exponential of half its variance.
Used for the initial Gaussian reward in BI-4.4 and the moments in BI-5.2. -/
theorem integral_exp_sum_isonormal_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (c : Fin n → ℝ) (h : Fin n → H) :
    Integrable (fun ω => Real.exp (∑ i, c i * W (h i) ω)) P ∧
    (∫ ω, Real.exp (∑ i, c i * W (h i) ω) ∂P) =
      Real.exp (‖∑ i, c i • h i‖ ^ 2 / 2) := by
  -- Finite linearity reduces the reward to one Gaussian evaluation.
  have heq : (fun ω => Real.exp (W (∑ i, c i • h i) ω)) =ᵐ[P]
      (fun ω => Real.exp (∑ i, c i * W (h i) ω)) :=
    (hW.sum_ae Finset.univ c h).fun_comp Real.exp
  have hm := integral_exp_mul_isonormal P W hW (∑ i, c i • h i) 1
  simp only [one_mul, one_pow] at hm
  exact ⟨hm.1.congr heq, (integral_congr_ae heq).symm.trans hm.2⟩

/-- Every real power of a Wick exponential is integrable, with its exact
Gaussian moment. Negative powers are included. Used in BI-3.1a,
BI-4.3, BI-5.2 and BI-6.1. -/
theorem integral_wickExp_rpow_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (h : H) (p : ℝ) :
    Integrable (fun ω => wickExp W h ω ^ p) P ∧
    (∫ ω, wickExp W h ω ^ p ∂P) =
      Real.exp ((p ^ 2 - p) * ‖h‖ ^ 2 / 2) := by
  -- A real power rescales the Gaussian coordinate and its deterministic correction.
  have heq : (fun ω => wickExp W h ω ^ p) =
      fun ω => Real.exp (-(p * ‖h‖ ^ 2 / 2)) * Real.exp (p * W h ω) := by
    funext ω
    rw [wickExp, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hm := integral_exp_mul_isonormal P W hW h p
  rw [heq]
  refine ⟨hm.1.const_mul _, ?_⟩
  rw [integral_const_mul, hm.2, ← Real.exp_add]
  congr 1
  ring

private theorem norm_sum_sq_pairs (n : ℕ) (h : Fin n → H) :
    ‖∑ i, h i‖ ^ 2 = ∑ i, ‖h i‖ ^ 2 +
      2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), inner ℝ (h i) (h j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_lt_succ_iff,
      Fin.not_lt_zero, Fin.succ_pos, ite_false, ite_true,
      norm_add_sq_real, inner_sum, ih, zero_add]
    ring

/-- The expectation of a finite product of Wick exponentials contains
exactly one covariance for each unordered pair, and no diagonal terms.
Used with two tests in BI-4.3 and four tests in BI-4.4. -/
theorem integral_prod_wickExp_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (h : Fin n → H) :
    Integrable (fun ω => ∏ i, wickExp W (h i) ω) P ∧
    (∫ ω, ∏ i, wickExp W (h i) ω ∂P) =
      Real.exp (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        inner ℝ (h i) (h j)) := by
  -- Combine all Gaussian rewards, retaining one correction per factor.
  have heq : (fun ω => ∏ i, wickExp W (h i) ω) =
      fun ω => Real.exp (-(∑ i, ‖h i‖ ^ 2) / 2) * Real.exp (∑ i, W (h i) ω) := by
    funext ω
    simp only [wickExp, ← Real.exp_sum, ← Real.exp_add, Finset.sum_sub_distrib,
      ← Finset.sum_div]
    congr 1
    ring
  have hm := integral_exp_sum_isonormal_provider P W hW n (fun _ => 1) h
  simp only [one_mul, one_smul] at hm
  rw [heq]
  refine ⟨hm.1.const_mul _, ?_⟩
  rw [integral_const_mul, hm.2, ← Real.exp_add, norm_sum_sq_pairs]
  congr 1
  ring

private theorem memLp_two_wickExp_rpow
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (h : H) (p : ℝ) : MemLp (fun ω => wickExp W h ω ^ p) 2 P := by
  have hpos := (measurable_and_pos_wickExp_provider P W hW h).2
  have hmeas := (measurable_and_pos_wickExp_provider P W hW h).1
  apply (memLp_two_iff_integrable_sq (hmeas.pow_const p).aestronglyMeasurable).2
  convert (integral_wickExp_rpow_provider P W hW h (p * 2)).1 using 1
  funext ω
  rw [Real.rpow_mul (hpos ω).le, Real.rpow_two]

/-- A Gaussian insertion of any nonnegative real order remains integrable
against any real power of a Wick exponential. Used for the differentiated
path weights and their Hölder bounds in BI-3.1a and BI-5.2. -/
theorem integrable_abs_isonormal_rpow_mul_wickExp_rpow_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (g h : H) (p q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => |W g ω| ^ q * wickExp W h ω ^ p) P := by
  -- Gaussian absolute moments and Wick moments supply the two Hölder factors.
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  rcases hq.eq_or_lt with hq | hq
  · subst q
    simpa using (integral_wickExp_rpow_provider P W hW h p).1
  have hg := (hW.2.1.hasGaussianLaw_eval g).memLp
    (p := ENNReal.ofReal (q * 2)) (by simp)
  have hgsq : Integrable (fun ω => (|W g ω| ^ q) ^ 2) P := by
    have hm := hg.integrable_norm_rpow'
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ q * 2), Real.norm_eq_abs,
      Real.rpow_mul (abs_nonneg _) q 2, Real.rpow_two] using hm
  have hg2 : MemLp (fun ω => |W g ω| ^ q) 2 P :=
    (memLp_two_iff_integrable_sq (by
      simpa only [Real.norm_eq_abs] using
        ((hW.1 g).norm.pow_const q).aestronglyMeasurable)).2 hgsq
  exact hg2.integrable_mul (memLp_two_wickExp_rpow P W hW h p)

/-- The squared `L²` distance between two Wick exponentials is given by
their two variances and covariance. For an orthogonal projection of a test
this becomes `exp(‖h‖²) - exp(‖P_m h‖²)`, as used in BI-4.3.
The same identity supports the deterministic-test limits in BI-6.1. -/
theorem integral_sq_sub_wickExp_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (h g : H) :
    Integrable (fun ω => (wickExp W h ω - wickExp W g ω) ^ 2) P ∧
    (∫ ω, (wickExp W h ω - wickExp W g ω) ^ 2 ∂P) =
      Real.exp (‖h‖ ^ 2) + Real.exp (‖g‖ ^ 2) -
        2 * Real.exp (inner ℝ h g) := by
  -- The two-test Gaussian formula gives the cross term.
  have hcross := integral_prod_wickExp_provider P W hW 2 ![h, g]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Finset.sum_filter,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.lt_irrefl, ite_false,
    show (0 : Fin 2) < 1 from by decide, ite_true,
    show ¬ (1 : Fin 2) < 0 from by decide, add_zero, zero_add] at hcross
  have hh := integral_wickExp_rpow_provider P W hW h 2
  have hg := integral_wickExp_rpow_provider P W hW g 2
  norm_num only [Real.rpow_two, show ((2 : ℝ) ^ 2 - 2) = 2 by norm_num,
    mul_div_cancel_left₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] at hh hg
  -- Expand the square using the three integrable terms.
  have heq : (fun ω => (wickExp W h ω - wickExp W g ω) ^ 2) =
      fun ω => (wickExp W h ω ^ 2 + wickExp W g ω ^ 2) -
        2 * (wickExp W h ω * wickExp W g ω) := by
    funext ω
    ring
  rw [heq]
  have hadd : Integrable (fun ω => wickExp W h ω ^ 2 + wickExp W g ω ^ 2) P :=
    hh.1.add hg.1
  refine ⟨hadd.sub (hcross.1.const_mul 2), ?_⟩
  rw [integral_sub hadd (hcross.1.const_mul 2), integral_add hh.1 hg.1,
    integral_const_mul, hh.2, hg.2, hcross.2]

/-- Conditioning a Wick exponential on finitely many orthonormal Gaussian
coordinates projects its Hilbert test. The sigma-algebra is generated by
the specified finite coordinates, without any samplewise linearity claim.
Used in BI-4.3. -/
theorem condExp_wickExp_starProjection_provider
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ K) (h : H) :
    gaussianCoordinateSigma W (fun i => (b i : H)) ≤ ‹MeasurableSpace Ω› ∧
    Integrable (wickExp W h) P ∧
    Integrable (wickExp W (K.starProjection h)) P ∧
    P[wickExp W h | gaussianCoordinateSigma W (fun i => (b i : H))] =ᵐ[P]
      wickExp W (K.starProjection h) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let mΩ := ‹MeasurableSpace Ω›
  let m := gaussianCoordinateSigma W (fun i => (b i : H))
  let : MeasurableSpace Ω := mΩ
  let r := h - K.starProjection h
  have hm : m ≤ mΩ :=
    iSup_le fun i => (hW.1 (b i)).comap_le
  have hint (g : H) : Integrable (wickExp W g) P := by
    simpa using (integral_wickExp_rpow_provider P W hW g 1).1
  refine ⟨hm, hint h, hint (K.starProjection h), ?_⟩
  -- Orthogonality makes the residual independent of the coordinate vector.
  have hjoint : IsGaussianProcess
      (Sum.elim (fun _ : Unit => W r) (fun i : Fin n => W (b i))) P := by
    convert hW.2.1.comp_right
      (Sum.elim (fun _ : Unit => r) (fun i => (b i : H))) using 1
    funext i
    cases i <;> rfl
  have hind := hjoint.indepFun_of_covariance_eq_zero
    (fun _ => (hW.1 r).aemeasurable) (fun i => (hW.1 (b i)).aemeasurable)
    (fun _ i => by
      rw [covariance_eq_sub (hW.2.1.hasGaussianLaw_eval r).memLp_two
        (hW.2.1.hasGaussianLaw_eval (b i)).memLp_two,
        (hW.2.2.1 r).2, (hW.2.2.1 (b i)).2]
      simp only [Pi.mul_apply, (hW.2.2.2.2 r (b i)).2, mul_zero, sub_zero]
      simp [r])
  have hind' : IndepFun (W r) (fun ω i => W (b i) ω) P :=
    hind.comp (measurable_pi_apply ()) measurable_id
  have hsigma : MeasurableSpace.comap (fun ω i => W (b i) ω) inferInstance = m :=
    MeasurableSpace.comap_process_pi _
  have hres : P[wickExp W r | m] =ᵐ[P] fun _ => 1 := by
    have hce := condExp_indep_eq (hW.1 r).comap_le hm
      (((comap_measurable (W r)).sub
        (measurable_const (a := ‖r‖ ^ 2 / 2))).exp.stronglyMeasurable)
      (show Indep (MeasurableSpace.comap (W r) (borel ℝ)) m P from by
        change Indep (MeasurableSpace.comap (W r) (borel ℝ))
          (MeasurableSpace.comap (fun ω i => W (b i) ω) inferInstance) P at hind'
        rwa [hsigma] at hind')
    have hmean : (∫ ω, wickExp W r ω ∂P) = 1 := by
      simpa using (integral_wickExp_rpow_provider P W hW r 1).2
    change P[wickExp W r | m] =ᵐ[P] fun _ => ∫ ω, wickExp W r ω ∂P at hce
    rwa [hmean] at hce
  -- Finite linearity supplies a coordinate-measurable version of the projected factor.
  have hproj : K.starProjection h = ∑ i, inner ℝ (b i : H) h • (b i : H) := by
    simpa using congrArg (fun x : K => (x : H))
      (b.orthogonalProjectionOnto_apply_eq_sum h)
  have hlin := hW.sum_ae Finset.univ (fun i => inner ℝ (b i : H) h)
    (fun i => (b i : H))
  rw [← hproj] at hlin
  have hmeas : AEStronglyMeasurable[m] (wickExp W (K.starProjection h)) P := by
    have hcoord (i : Fin n) : Measurable[m] (W (b i)) :=
      Measurable.of_comap_le (le_iSup (fun i =>
        MeasurableSpace.comap (W (b i)) (borel ℝ)) i)
    have hsum : Measurable[m] (fun ω =>
        ∑ i, inner ℝ (b i : H) h * W (b i) ω) :=
      Finset.measurable_sum _ fun i _ => (hcoord i).const_mul _
    have hw : Measurable[m] (fun ω => Real.exp
        ((∑ i, inner ℝ (b i : H) h * W (b i) ω) - ‖K.starProjection h‖ ^ 2 / 2)) :=
      (hsum.sub measurable_const).exp
    exact hw.stronglyMeasurable.aestronglyMeasurable.congr
      ((hlin.fun_comp (fun x => Real.exp (x - ‖K.starProjection h‖ ^ 2 / 2))).symm)
  -- The orthogonal norm decomposition splits the Wick weight into independent factors.
  have hsplit : wickExp W h =ᵐ[P]
      (wickExp W (K.starProjection h) * wickExp W r) := by
    have hnorm : ‖h‖ ^ 2 = ‖K.starProjection h‖ ^ 2 + ‖r‖ ^ 2 := by
      have hz := K.starProjection_inner_eq_zero h (K.starProjection h)
        (K.starProjection_apply_mem h)
      have he := norm_add_sq_real (K.starProjection h) r
      rw [real_inner_comm] at hz
      dsimp [r] at he ⊢
      rw [add_sub_cancel, hz] at he
      linarith
    filter_upwards [hW.2.2.2.1 1 1 (K.starProjection h) r] with ω hω
    have hv : K.starProjection h + r = h := by dsimp [r]; abel
    simp only [one_smul, one_mul, hv] at hω
    simp only [wickExp, Pi.mul_apply, ← Real.exp_add, hω, hnorm]
    congr 1
    ring
  have hprod := (hint h).congr hsplit
  have hpull := condExp_mul_of_aestronglyMeasurable_left hmeas hprod (hint r)
  exact (condExp_congr_ae hsplit).trans (hpull.trans (by
    filter_upwards [hres] with ω hω
    simp only [Pi.mul_apply, hω, mul_one]))

end DeterministicTests

section WeightedMixtures

variable {H Ω A E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω] [MeasurableSpace A]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]

omit [MeasurableSpace H] [BorelSpace H] in
/-- The two-test Wick moment used in the mixture exchanges in BI-4.3. -/
theorem integral_mul_wickExp (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (h g : H) :
    Integrable (fun ω => wickExp W h ω * wickExp W g ω) P ∧
      (∫ ω, wickExp W h ω * wickExp W g ω ∂P) = Real.exp (inner ℝ h g) := by
  have hm := integral_prod_wickExp_provider P W hW 2 ![h, g]
  simpa only [Fin.prod_univ_two, Fin.sum_univ_two, Finset.sum_filter,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.lt_irrefl, ite_false,
    show (0 : Fin 2) < 1 from by decide, ite_true,
    show ¬ (1 : Fin 2) < 0 from by decide, add_zero, zero_add] using hm

/-- Fubini gives the mean and Hilbert second moment of a bounded-coefficient
Wick mixture; this is the common scalar/vector calculation in BI-4.3. -/
theorem wick_weighted_moments
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (hjoint : Measurable (fun z : H × Ω => W z.1 z.2))
    (ν : Measure A) [IsProbabilityMeasure ν]
    (k : A → H) (hk : Measurable k) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ a, ‖k a‖ ≤ R)
    (v : A → E) (hv : Measurable v) (S : ℝ) (hS : 0 ≤ S)
    (hvbound : ∀ a, ‖v a‖ ≤ S) :
    let f := fun a ω => wickExp W (k a) ω • v a
    Integrable v ν ∧
    Integrable (fun p : A × Ω => f p.1 p.2) (ν.prod P) ∧
    Integrable (fun ω => ∫ a, f a ω ∂ν) P ∧
    MemLp (fun ω => ∫ a, f a ω ∂ν) 2 P ∧
    Integrable (fun ω => ‖∫ a, f a ω ∂ν‖ ^ 2) P ∧
    Integrable (fun a : A × A => inner ℝ (v a.1) (v a.2) *
      Real.exp (inner ℝ (k a.1) (k a.2))) (ν.prod ν) ∧
    (∫ ω, (∫ a, f a ω ∂ν) ∂P) = ∫ a, v a ∂ν ∧
    (∫ ω, ‖∫ a, f a ω ∂ν‖ ^ 2 ∂P) =
      ∫ a : A × A, inner ℝ (v a.1) (v a.2) *
        Real.exp (inner ℝ (k a.1) (k a.2)) ∂(ν.prod ν) := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  let w := fun a ω => wickExp W (k a) ω
  let f := fun a ω => w a ω • v a
  have hw : Measurable (fun p : A × Ω => w p.1 p.2) :=
    ((hjoint.comp ((hk.comp measurable_fst).prodMk measurable_snd)).sub
      (((hk.comp measurable_fst).norm.pow_const 2).div_const 2)).exp
  have hpos (a : A) (ω : Ω) : 0 < w a ω := Real.exp_pos _
  have hwint (a : A) : Integrable (w a) P := by
    simpa [w] using (integral_wickExp_rpow_provider P W hW (k a) 1).1
  have hwmean (a : A) : (∫ ω, w a ω ∂P) = 1 := by
    simpa [w] using (integral_wickExp_rpow_provider P W hW (k a) 1).2
  have hfmeas : Measurable (fun p : A × Ω => f p.1 p.2) :=
    hw.smul (hv.comp measurable_fst)
  -- A fixed coefficient has noise integral equal to itself.
  have hfint (a : A) : Integrable (f a) P := (hwint a).smul_const (v a)
  have hfmean (a : A) : (∫ ω, f a ω ∂P) = v a := by
    rw [show f a = fun ω => w a ω • v a from rfl, integral_smul_const, hwmean, one_smul]
  have hfnorm (a : A) : (∫ ω, ‖f a ω‖ ∂P) = ‖v a‖ := by
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos a _)]
    rw [integral_mul_const, hwmean, one_mul]
  have hvint : Integrable (fun a => ‖v a‖) ν :=
    ⟨hv.norm.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun a => by simpa using hvbound a)⟩
  have hf : Integrable (fun p : A × Ω => f p.1 p.2) (ν.prod P) :=
    (integrable_prod_iff hfmeas.aestronglyMeasurable).2
      ⟨ae_of_all _ hfint, by simpa only [hfnorm] using hvint⟩
  -- The norm of the two-coefficient contraction has a uniformly bounded expectation.
  let q := fun (a : A × A) ω => inner ℝ (f a.1 ω) (f a.2 ω)
  have hqmeas : Measurable (fun p : (A × A) × Ω => q p.1 p.2) := by
    exact (hfmeas.comp ((measurable_fst.fst).prodMk measurable_snd)).inner
      (hfmeas.comp ((measurable_fst.snd).prodMk measurable_snd))
  have hqeq (a : A × A) (ω : Ω) : q a ω =
      (inner ℝ (v a.1) (v a.2)) * (w a.1 ω * w a.2 ω) := by
    simp only [q, f, real_inner_smul_left, real_inner_smul_right]
    ring
  have hqint (a : A × A) : Integrable (q a) P := by
    change Integrable (fun ω => q a ω) P
    simp_rw [hqeq]
    exact (integral_mul_wickExp P W hW (k a.1) (k a.2)).1.const_mul
      (inner ℝ (v a.1) (v a.2))
  have hqmean (a : A × A) : (∫ ω, q a ω ∂P) =
      inner ℝ (v a.1) (v a.2) * Real.exp (inner ℝ (k a.1) (k a.2)) := by
    simp only [hqeq, integral_const_mul]
    rw [(integral_mul_wickExp P W hW (k a.1) (k a.2)).2]
  have hqnorm (a : A × A) : (∫ ω, ‖q a ω‖ ∂P) =
      |inner ℝ (v a.1) (v a.2)| * Real.exp (inner ℝ (k a.1) (k a.2)) := by
    simp only [hqeq, Real.norm_eq_abs, abs_mul, abs_of_pos (hpos _ _), integral_const_mul]
    rw [(integral_mul_wickExp P W hW (k a.1) (k a.2)).2]
  have hqbound (a : A × A) : |inner ℝ (v a.1) (v a.2)| *
      Real.exp (inner ℝ (k a.1) (k a.2)) ≤ S ^ 2 * Real.exp (R ^ 2) := by
    apply mul_le_mul
    · exact (abs_real_inner_le_norm _ _).trans (by
        simpa only [pow_two] using
          mul_le_mul (hvbound a.1) (hvbound a.2) (norm_nonneg _) hS)
    · apply Real.exp_le_exp.mpr
      exact (real_inner_le_norm _ _).trans (by
        simpa only [pow_two] using
          mul_le_mul (hbound a.1) (hbound a.2) (norm_nonneg _) hR)
    · positivity
    · positivity
  have hqnint : Integrable (fun a => ∫ ω, ‖q a ω‖ ∂P) (ν.prod ν) :=
    ⟨hqmeas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun a => by
        rw [hqnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hqbound a)⟩
  have hq : Integrable (fun p : (A × A) × Ω => q p.1 p.2) ((ν.prod ν).prod P) :=
    (integrable_prod_iff hqmeas.aestronglyMeasurable).2 ⟨ae_of_all _ hqint, hqnint⟩
  -- On integrable parameter sections, the double inner product is the squared norm.
  have hsq : (fun ω => ∫ a : A × A, q a ω ∂(ν.prod ν)) =ᵐ[P]
      fun ω => ‖∫ a, f a ω ∂ν‖ ^ 2 := by
    filter_upwards [hf.prod_left_ae] with ω hi
    have hiprod := hi.op_fst_snd (by fun_prop : Continuous (Function.uncurry (inner ℝ)))
      ⟨1, fun x y => by simpa using norm_inner_le_norm (𝕜 := ℝ) x y⟩ hi
    change (∫ a : A × A, inner ℝ (f a.1 ω) (f a.2 ω) ∂ν.prod ν) = _
    rw [integral_prod _ hiprod]
    simp_rw [integral_inner hi]
    calc
      _ = ∫ x, inner ℝ (∫ a, f a ω ∂ν) (f x ω) ∂ν :=
        integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
      _ = _ := by rw [integral_inner hi, real_inner_self_eq_norm_sq]
  have hsqi := hq.integral_prod_right.congr hsq
  refine ⟨(integrable_norm_iff hv.aestronglyMeasurable).1 hvint, hf, hf.integral_prod_right,
    (memLp_two_iff_integrable_sq_norm hf.integral_prod_right.aestronglyMeasurable).2 hsqi,
    hsqi, ?_, ?_, ?_⟩
  · simpa only [hqmean] using hq.integral_prod_left
  · rw [← integral_integral_swap hf]
    change (∫ a, (∫ ω, f a ω ∂P) ∂ν) = _
    simp only [hfmean]
  · rw [← integral_congr_ae hsq, ← integral_integral_swap hq]
    simp only [hqmean]

end WeightedMixtures

section ConditionalFubini
variable {A Ω E : Type*} [MeasurableSpace A] [mΩ : MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Conditional expectation commutes with a parameter integral when the
conditional sections have a jointly measurable version, as used in BI-4.3. -/
theorem condExp_integral_of_joint_version
    (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure A) [SFinite ν]
    (f g : A × Ω → E) (hf : Integrable f (ν.prod P)) (hg : Integrable g (ν.prod P))
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hgm : StronglyMeasurable[‹MeasurableSpace A›.prod m] g)
    (hce : ∀ a, P[fun ω => f (a, ω) | m] =ᵐ[P] fun ω => g (a, ω)) :
    P[fun ω => ∫ a, f (a, ω) ∂ν | m] =ᵐ[P] fun ω => ∫ a, g (a, ω) ∂ν := by
  let : MeasurableSpace Ω := mΩ
  have hgs : StronglyMeasurable[m] (fun ω => ∫ a, g (a, ω) ∂ν) := by
    let : MeasurableSpace Ω := m
    exact hgm.integral_prod_left'
  -- Compare integrals on every event of the conditioning sigma-algebra.
  apply (ae_eq_condExp_of_forall_setIntegral_eq hm hf.integral_prod_right
    (fun _ _ _ => hg.integral_prod_right.integrableOn) ?_
    hgs.aestronglyMeasurable).symm
  intro s hs _
  have hfp : Integrable f (ν.prod (P.restrict s)) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hgp : Integrable g (ν.prod (P.restrict s)) :=
    hg.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← integral_integral_swap (f := fun a ω => g (a, ω)) hgp,
    ← integral_integral_swap (f := fun a ω => f (a, ω)) hfp]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with a ha
  exact (setIntegral_congr_ae (hm s hs) ((hce a).symm.mono fun _ h _ => h)).trans
    (setIntegral_condExp hm ha hs)

end ConditionalFubini
end GaussianAnalysis
end
