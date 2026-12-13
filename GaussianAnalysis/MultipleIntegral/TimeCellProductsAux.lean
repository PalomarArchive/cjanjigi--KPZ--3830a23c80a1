module

public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.TensorKernel
public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.ChronologicalTensorKernel
public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.DistinctCellKernel
public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.IsOrderedTimeCells
public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.TimeCellsCoverSupport
public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.TimeCellMeshLE
public import GaussianAnalysis.Frozen.BI.A6aTimeCellProducts.TimeCellPart

public import GaussianAnalysis.Operators.Restriction
public import GaussianAnalysis.Exponential.Wick
public import GaussianAnalysis.MultipleIntegral.Elementary
public import GaussianAnalysis.MultipleIntegral.OffDiagonalDensity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.MGFAnalytic
public import GaussianAnalysis.MultipleIntegral.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Order.Hom.Set
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Gaussian identities for time-cell products

Standard finite Gaussian calculations used in [BI-6.1].
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Classical

/-- Finite products of variables having every finite moment also have
all finite moments. This includes the empty product in [BI-6.1]. -/
theorem memLp_prod_of_all_moments {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (f i) p P)
    {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp (fun ω => ∏ i ∈ s, f i ω) q P := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using memLp_const (1 : ℝ)
  have hc0 : (s.card : ℝ≥0∞) ≠ 0 := by simpa using hs.card_pos.ne'
  have hct : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hprod := MemLp.fun_prod (s := s) (p := fun _ => (s.card : ℝ≥0∞) * q) (fun i hi => hf i hi _ (ENNReal.mul_ne_top hct hq))
  have hinv : (s.card : ℝ≥0∞) * ((s.card : ℝ≥0∞) * q)⁻¹ = q⁻¹ := by rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have hexp : (∑ _i ∈ s, ((s.card : ℝ≥0∞) * q)⁻¹)⁻¹ = q := by rw [Finset.sum_const, nsmul_eq_mul, hinv, inv_inv]
  rwa [hexp] at hprod

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- Orthogonal finite families of isonormal coordinates are independent,
as used for the cell products in [BI-6.1]. -/
theorem IsIsonormalProcess.iIndepFun_orthogonal {ι : Type*} [Fintype ι]
    {P : Measure Ω} {W : H → Ω → ℝ} (hW : IsIsonormalProcess P W)
    (f : ι → H) (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0)) :
    iIndepFun (fun i => W (f i)) P := by
  classical
  -- Joint Gaussianity is preserved by evaluation at the deterministic tests.
  have hfinite := (hW.2.1.comp_right f).hasGaussianLaw (Finset.univ : Finset ι); let L : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun x i := x ⟨i, Finset.mem_univ i⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hlaw : HasGaussianLaw (fun ω i => W (f i) ω) P := hfinite.map L
  -- The isonormal covariance is the Hilbert inner product.
  apply hlaw.iIndepFun_of_covariance_eq_zero; intro i j hij; simp only [covariance, (hW.2.2.1 (f i)).2, (hW.2.2.1 (f j)).2, sub_zero]; rw [(hW.2.2.2.2 (f i) (f j)).2, hf hij]

/-- A Wick exponential belongs to `L²`, by its second Gaussian moment.
This is the integrability input for [BI-6.1]. -/
theorem memLp_two_wickExp (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (h : H) : MemLp (wickExp W h) 2 P := by
  apply (memLp_two_iff_integrable_sq (measurable_and_pos_wickExp_provider P W hW h).1.aestronglyMeasurable).2
  simpa only [Real.rpow_two] using (integral_wickExp_rpow_provider P W hW h 2).1

/-- The Gaussian Wick tilt shifts the mean of its own coordinate by its
variance. This scalar identity is used in the cross moment in [BI-6.1]. -/
theorem integral_isonormal_mul_wickExp_self (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (h : H) : Integrable (fun ω => W h ω * wickExp W h ω) P ∧
      (∫ ω, W h ω * wickExp W h ω ∂P) = ‖h‖ ^ 2 := by
  have hi := (hW.2.1.hasGaussianLaw_eval h).memLp_two.integrable_mul (memLp_two_wickExp P W hW h); have hvar : Var[W h; P] = ‖h‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (hW.1 h).aemeasurable (hW.2.2.1 h).2]; simpa only [show 1 + 1 = (2 : ℕ) from rfl, sq, real_inner_self_eq_norm_sq] using (hW.2.2.2.2 h h).2
  have hlaw : HasLaw (W h) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) P := ⟨(hW.1 h).aemeasurable, by
      rw [(hW.2.1.hasGaussianLaw_eval h).map_eq_gaussianReal, (hW.2.2.1 h).2, hvar]⟩
  have hmgf : mgf (W h) P = fun t => Real.exp (‖h‖ ^ 2 * t ^ 2 / 2) := by
    funext t; simpa only [zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg ‖h‖)] using mgf_gaussianReal hlaw t
  have hset : integrableExpSet (W h) P = Set.univ := by
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hlaw.integrable_comp (integrable_exp_mul_gaussianReal t)
  -- Differentiate the scalar Gaussian moment-generating function at one.
  have hd := hasDerivAt_mgf (X := W h) (μ := P) (t := 1) (by simp only [hset, interior_univ, Set.mem_univ])
  have hcalc : HasDerivAt (fun t : ℝ => Real.exp (‖h‖ ^ 2 * t ^ 2 / 2)) (Real.exp (‖h‖ ^ 2 / 2) * ‖h‖ ^ 2) 1 := by
    convert ((((hasDerivAt_id (1 : ℝ)).pow 2).const_mul (‖h‖ ^ 2)).div_const 2).exp using 1 <;> norm_num
  rw [hmgf] at hd; have he := hd.unique hcalc; simp only [one_mul] at he; refine ⟨hi, ?_⟩
  calc
    _ = Real.exp (-(‖h‖ ^ 2 / 2)) * ∫ ω, W h ω * Real.exp (W h ω) ∂P := by
      rw [← integral_const_mul]; apply integral_congr_ae; exact ae_of_all _ fun ω => by simp only [wickExp, Real.exp_sub, Real.exp_neg]; ring
    _ = ‖h‖ ^ 2 := by
      rw [he, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Products indexed by different subsets of an orthogonal Gaussian family
are orthogonal. For equal subsets the cross moment is the product of
variances, including the empty subset, as used in [BI-6.1]. -/
theorem integral_prod_mul_prod_isonormal_orthogonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (f : ι → H) (hf : Pairwise (fun i j => inner ℝ (f i) (f j) = 0))
    (s t : Finset ι) :
    Integrable (fun ω => (∏ i ∈ s, W (f i) ω) * (∏ i ∈ t, W (f i) ω)) P ∧
    (∫ ω, (∏ i ∈ s, W (f i) ω) * (∏ i ∈ t, W (f i) ω) ∂P) = if s = t then ∏ i ∈ s, ‖f i‖ ^ 2 else 0 := by
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure; have hmom (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (W (f i)) p P := (hW.2.1.hasGaussianLaw_eval (f i)).memLp hp
  have hmem (u : Finset ι) : MemLp (fun ω => ∏ i ∈ u, W (f i) ω) 2 P := memLp_prod_of_all_moments u _ (fun i _ p hp => hmom i p hp) ENNReal.ofNat_ne_top
  refine ⟨(hmem s).integrable_mul (hmem t), ?_⟩
  -- Independence reduces the cross moment to moments with exponents 0, 1 or 2.
  let degree : ι → ℕ := fun i => (if i ∈ s then 1 else 0) + (if i ∈ t then 1 else 0)
  have hpow (u : Finset ι) (ω : Ω) : (∏ i, W (f i) ω ^ (if i ∈ u then 1 else 0)) = ∏ i ∈ u, W (f i) ω := by
    rw [← Fintype.prod_ite_mem u]; apply Finset.prod_congr rfl; intro i _; split_ifs <;> simp only [pow_zero, pow_one]
  have heq (ω : Ω) : (∏ i ∈ s, W (f i) ω) * (∏ i ∈ t, W (f i) ω) = ∏ i, W (f i) ω ^ degree i := by simp only [degree, pow_add, Finset.prod_mul_distrib, hpow]
  simp_rw [heq]; rw [(hW.iIndepFun_orthogonal f hf).integral_fun_prod_comp (f := fun i x => x ^ degree i) (fun i => (hW.1 (f i)).aemeasurable)
    (fun i => (continuous_pow (degree i)).aestronglyMeasurable)]
  by_cases hst : s = t
  · subst t; rw [ite_eq_left rfl, ← Fintype.prod_ite_mem s]; apply Finset.prod_congr rfl; intro i _; by_cases hi : i ∈ s
    · simp only [degree, hi, ↓reduceIte]; simpa only [show 1 + 1 = (2 : ℕ) from rfl, sq, real_inner_self_eq_norm_sq] using (hW.2.2.2.2 (f i) (f i)).2
    · simp only [degree, hi, ↓reduceIte, zero_add, pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · rw [ite_eq_right hst]; obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra h; exact hst (Finset.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ i); by_cases hs : i ∈ s
    · have ht : i ∉ t := fun ht => hi ⟨fun _ => ht, fun _ => hs⟩; simp only [degree, hs, ht, ↓reduceIte, add_zero, pow_one]; exact (hW.2.2.1 (f i)).2
    · have ht : i ∈ t := by
        by_contra ht; exact hi ⟨fun hs' => (hs hs').elim, fun ht' => (ht ht').elim⟩
      simp only [degree, hs, ht, ↓reduceIte, zero_add, pow_one]; exact (hW.2.2.1 (f i)).2

/-- On an atomless base measure, the cross moment of two multiple Wiener
integrals is the sum of kernel cross moments over coordinate permutations.
This general isometry identity supplies the normalization in [BI-6.1]. -/
theorem inner_offDiagonal_eq_sum_permutations
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W n I)
    (f g : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ))) :
    inner ℝ (I f) (I g) = ∑ σ : Equiv.Perm (Fin n), inner ℝ f (Lp.compMeasurePreserving _ (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ) g) := by
  classical
  let Q := Measure.pi (fun _ : Fin n => μ)
  let U (σ : Equiv.Perm (Fin n)) : Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 Q := (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ)).toContinuousLinearMap
  let D : Set (Lp ℝ 2 Q) := {g | ∃ (A : Fin n → Set T) (hA : ∀ i, MeasurableSet (A i)) (_ : ∀ i, μ (A i) ≠ ∞) (hAp : Q (Set.univ.pi A) ≠ ∞), Pairwise (Function.onFun Disjoint A) ∧
      g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)}
  have hdense : Dense (Submodule.span ℝ D : Set (Lp ℝ 2 Q)) := dense_span_offDiagonal_indicator μ hμ n
  -- Compute on two disjoint boxes, using the accepted Gaussian permanent formula.
  have hbox : ∀ u ∈ D, ∀ v ∈ D, inner ℝ (I u) (I v) = ∑ σ : Equiv.Perm (Fin n), inner ℝ u (U σ v) := by
    rintro u ⟨A, hA, hAf, hAp, hdA, rfl⟩ v ⟨B, hB, hBf, hBp, hdB, rfl⟩; obtain ⟨X, Y, hX, hY, hXY⟩ := exists_offDiagonal_product_cross_inner μ P W hW n A B hA hB hAf hBf hdA hdB
    have hu : I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) = X := Lp.ext ((hI A hA hAf hAp hdA).trans hX.symm)
    have hv : I (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ)) = Y := Lp.ext ((hI B hB hBf hBp hdB).trans hY.symm); rw [hu, hv, hXY]; apply Finset.sum_congr rfl
    intro σ _; let Bσ : Fin n → Set T := fun i => B (σ i); have hmBσ : ∀ i, MeasurableSet (Bσ i) := fun i => hB (σ i); have hfBσ : Q (Set.univ.pi Bσ) ≠ ∞ := by
      rw [Measure.pi_pi]; exact ENNReal.prod_ne_top fun i _ => hBf (σ i)
    have hperm : U σ (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ)) = indicatorConstLp 2 (MeasurableSet.univ_pi hmBσ) hfBσ (1 : ℝ) := by
      apply Lp.ext; have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ
      filter_upwards [Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ)) hmp, hmp.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2)
          (hs := MeasurableSet.univ_pi hB) (hμs := hBp) (c := (1 : ℝ))),
        indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi hmBσ) (hμs := hfBσ) (c := (1 : ℝ))] with z hz hzB hzBσ
      change (Lp.compMeasurePreserving _ hmp (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ))) z = _; rw [hz]; simp only [Function.comp_apply]; rw [hzB, hzBσ]
      have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => T) σ) z ∈ Set.univ.pi B ↔ z ∈ Set.univ.pi Bσ := by
        simp only [Set.mem_univ_pi]; constructor
        · intro hz i; simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using hz (σ i)
        · intro hz i
          have hi := hz (σ.symm i); have heval := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => T) σ z (σ.symm i); simp only [Equiv.apply_symm_apply] at heval; rw [heval]
          simpa only [Bσ, Equiv.apply_symm_apply] using hi
      by_cases hz : z ∈ Set.univ.pi Bσ <;> simp only [Set.indicator_apply, he, hz, ↓reduceIte]
    rw [hperm, L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) (MeasurableSet.univ_pi hA) (MeasurableSet.univ_pi hmBσ) hAp hfBσ]
    simp only [real_inner_self_eq_norm_sq, norm_one, one_pow, smul_eq_mul, mul_one]; rw [← Set.pi_inter_distrib, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  -- Extend first in the second kernel, then in the first, by density and continuity.
  have hfirst (u : Lp ℝ 2 Q) (hu : u ∈ D) (v : Lp ℝ 2 Q) : inner ℝ (I u) (I v) = ∑ σ : Equiv.Perm (Fin n), inner ℝ u (U σ v) := by
    let L : Lp ℝ 2 Q →L[ℝ] ℝ := (innerSL ℝ (I u)).comp I; let R : Lp ℝ 2 Q →L[ℝ] ℝ := ∑ σ : Equiv.Perm (Fin n), (innerSL ℝ u).comp (U σ)
    have heq : L = R := ContinuousLinearMap.ext_on hdense fun v hv => by
      simpa only [L, R, ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply] using hbox u hu v hv
    simpa only [L, R, ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply] using congrArg (fun F : Lp ℝ 2 Q →L[ℝ] ℝ => F v) heq
  let L : Lp ℝ 2 Q →L[ℝ] ℝ := (innerSL ℝ (I g)).comp I; let R : Lp ℝ 2 Q →L[ℝ] ℝ := ∑ σ : Equiv.Perm (Fin n), innerSL ℝ (U σ g)
  have heq : L = R := ContinuousLinearMap.ext_on hdense fun u hu => by
    simpa only [L, R, ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply, real_inner_comm] using hfirst u hu g
  change inner ℝ (I f) (I g) = ∑ σ : Equiv.Perm (Fin n), inner ℝ f (U σ g); have heval := congrArg (fun F : Lp ℝ 2 Q →L[ℝ] ℝ => F f) heq
  simpa only [L, R, ContinuousLinearMap.comp_apply, sum_apply, innerSL_apply_apply, real_inner_comm] using heval

/-- On kernels supported on increasing values of a time coordinate, the
multiple Wiener integral is an isometry, without a factorial. The empty
coordinate tuple is allowed. This is the chronological convention of [BI-6.1]. -/
theorem inner_offDiagonal_of_strictMono
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W n I)
    (τ : T → ℝ) (f g : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)))
    (hf : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), ¬ StrictMono (fun i => τ (z i)) → f z = 0)
    (hg : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => μ), ¬ StrictMono (fun i => τ (z i)) → g z = 0) :
    inner ℝ (I f) (I g) = inner ℝ f g := by
  classical
  rw [inner_offDiagonal_eq_sum_permutations μ hμ P W hW n I hI f g]; rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · congr 1
    apply Lp.ext; filter_upwards [Lp.coeFn_compMeasurePreserving g (measurePreserving_piCongrLeft (fun _ : Fin n => μ) (1 : Equiv.Perm (Fin n)))] with z hz; rw [hz]; congr 1
  · intro σ _ hσ
    rw [L2.inner_def]; apply integral_eq_zero_of_ae; let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => T) σ; have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ
    filter_upwards [hf, hmp.quasiMeasurePreserving.ae hg, Lp.coeFn_compMeasurePreserving g hmp] with z hfz hgz hcomp; rw [hcomp]; simp only [Function.comp_apply, Pi.zero_apply]
    by_cases hz : StrictMono (fun i => τ (z i))
    · have hnot : ¬ StrictMono (fun i => τ (e z i)) := by
        intro hz'; have hmono : StrictMono σ.symm := by
          intro i j hij; apply hz.lt_iff_lt.mp; have heval (a : Fin n) : e z a = z (σ.symm a) := by
            nth_rw 1 [← σ.apply_symm_apply a]; exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => T) σ z (σ.symm a)
          simpa only [heval] using hz' hij
        apply hσ; apply Equiv.ext; intro i; have heq := hmono.apply_eq (x := σ i); simpa only [Equiv.symm_apply_apply, Equiv.Perm.coe_one, id_eq] using heq.symm
      rw [hgz hnot]; exact inner_zero_right _
    · rw [hfz hz]; exact inner_zero_left _
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Pointwise splitting of an indicator along a disjoint family. -/
private lemma timeCell_indicator_one_eq_diff_add_sum {T : Type*} {k : ℕ} (S : Set T) (D : Fin k → Set T) (hD : Pairwise (Function.onFun Disjoint D)) (x : T) :
    S.indicator (fun _ => (1 : ℝ)) x = (S \ ⋃ j, D j).indicator (fun _ => (1 : ℝ)) x + ∑ j, (S ∩ D j).indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ S
  · by_cases hU : x ∈ ⋃ j, D j
    · obtain ⟨j0, hj0⟩ := Set.mem_iUnion.mp hU; rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (fun h => h.2 hU), zero_add, Finset.sum_eq_single j0]
      · rw [Set.indicator_of_mem (show x ∈ S ∩ D j0 from ⟨hx, hj0⟩)]
      · intro j _ hj; rw [Set.indicator_of_notMem]; exact fun h => Set.disjoint_left.mp (show Disjoint (D j) (D j0) from hD hj) h.2 hj0
      · intro h; exact absurd (Finset.mem_univ j0) h
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ S \ ⋃ j, D j from ⟨hx, hU⟩), Finset.sum_eq_zero, add_zero]
      intro j _; rw [Set.indicator_of_notMem]; exact fun h => hU (Set.mem_iUnion.mpr ⟨j, h.2⟩)
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx h.1), Finset.sum_eq_zero, add_zero]; intro j _; rw [Set.indicator_of_notMem]; exact fun h => hx h.1

/-- Distinct orders have zero cross moment on disjoint-box generators.
The common refinement reduces this to products of different numbers of
independent centered coordinates, including order zero ([BI-6.1]). -/
theorem integral_offDiagonal_products_eq_zero_of_ne
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ)
    (hW : IsIsonormalProcess P W) (k l : ℕ) (hkl : k ≠ l)
    (A : Fin k → Set T) (B : Fin l → Set T)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hAf : ∀ i, μ (A i) ≠ ∞) (hBf : ∀ i, μ (B i) ≠ ∞)
    (hdA : Pairwise (Function.onFun Disjoint A))
    (hdB : Pairwise (Function.onFun Disjoint B)) :
    Integrable (fun ω =>
      (∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) *
      (∏ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) ω)) P ∧
    (∫ ω, (∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) * (∏ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) ω) ∂P) = 0 := by
  classical
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure; have hmom (f : Lp ℝ 2 μ) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (W f) p P := (hW.2.1.hasGaussianLaw_eval f).memLp hp
  have hXmem : MemLp (fun ω => ∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) 2 P := memLp_prod_of_all_moments _ _ (fun i _ p hp => hmom _ p hp) ENNReal.ofNat_ne_top
  have hYmem : MemLp (fun ω => ∏ i, W (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ)) ω) 2 P := memLp_prod_of_all_moments _ _ (fun i _ p hp => hmom _ p hp) ENNReal.ofNat_ne_top
  refine ⟨hXmem.integrable_mul hYmem, ?_⟩
  -- the common refinement into cells
  obtain ⟨cell, hc1, hc2, hc3⟩ : ∃ cell : (Fin k × Fin l) ⊕ (Fin k ⊕ Fin l) → Set T, (∀ i j, cell (Sum.inl (i, j)) = A i ∩ B j) ∧
      (∀ i, cell (Sum.inr (Sum.inl i)) = A i \ ⋃ j, B j) ∧
      (∀ j, cell (Sum.inr (Sum.inr j)) = B j \ ⋃ i, A i) :=
    ⟨Sum.elim (fun ij => A ij.1 ∩ B ij.2) (Sum.elim (fun i => A i \ ⋃ j, B j) (fun j => B j \ ⋃ i, A i)), fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hcm : ∀ c, MeasurableSet (cell c) := by
    rintro (⟨i, j⟩ | i | j)
    · rw [hc1]; exact (hA i).inter (hB j)
    · rw [hc2]; exact (hA i).diff (MeasurableSet.iUnion hB)
    · rw [hc3]; exact (hB j).diff (MeasurableSet.iUnion hA)
  have hcf : ∀ c, μ (cell c) ≠ ∞ := by
    rintro (⟨i, j⟩ | i | j)
    · rw [hc1]; exact ((measure_mono Set.inter_subset_left).trans_lt (hAf i).lt_top).ne
    · rw [hc2]; exact ((measure_mono Set.sdiff_subset).trans_lt (hAf i).lt_top).ne
    · rw [hc3]; exact ((measure_mono Set.sdiff_subset).trans_lt (hBf j).lt_top).ne
  have hcd : ∀ c c', c ≠ c' → Disjoint (cell c) (cell c') := by
    rintro (⟨i, j⟩ | i | j) (⟨i', j'⟩ | i' | j') hne
    · rw [hc1, hc1]; by_cases hi : i = i'
      · subst hi; have hj : j ≠ j' := by rintro rfl; exact hne rfl
        exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdB hj)
      · exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (hdA hi)
    · rw [hc1, hc2]; exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 (Set.mem_iUnion.mpr ⟨j, hx.2⟩)
    · rw [hc1, hc3]; exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 (Set.mem_iUnion.mpr ⟨i, hx.1⟩)
    · rw [hc2, hc1]; exact Set.disjoint_left.mpr fun x hx hx' => hx.2 (Set.mem_iUnion.mpr ⟨j', hx'.2⟩)
    · rw [hc2, hc2]; have hi : i ≠ i' := by rintro rfl; exact hne rfl
      exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (hdA hi)
    · rw [hc2, hc3]; exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 (Set.mem_iUnion.mpr ⟨i, hx.1⟩)
    · rw [hc3, hc1]; exact Set.disjoint_left.mpr fun x hx hx' => hx.2 (Set.mem_iUnion.mpr ⟨i', hx'.1⟩)
    · rw [hc3, hc2]; exact Set.disjoint_left.mpr fun x hx hx' => hx.2 (Set.mem_iUnion.mpr ⟨i', hx'.1⟩)
    · rw [hc3, hc3]; have hj : j ≠ j' := by rintro rfl; exact hne rfl
      exact Disjoint.mono Set.sdiff_subset Set.sdiff_subset (hdB hj)
  -- the cell variables
  let ind : (Fin k × Fin l) ⊕ (Fin k ⊕ Fin l) → Lp ℝ 2 μ := fun c => indicatorConstLp 2 (hcm c) (hcf c) (1 : ℝ)
  let G : (Fin k × Fin l) ⊕ (Fin k ⊕ Fin l) → Ω → ℝ := fun c => W (ind c); have hdind : Pairwise (fun c c' => inner ℝ (ind c) (ind c') = 0) := by
    intro c c' hne; rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) (hcm c) (hcm c') (hcf c) (hcf c'), (hcd c c' hne).inter_eq, measureReal_empty, zero_smul]
  have hcore := integral_prod_mul_prod_isonormal_orthogonal P W hW ind hdind
  -- labels of the cells inside each `A i` and each `B j`
  obtain ⟨ca, hca1, hca2⟩ : ∃ ca : Fin k → Option (Fin l) → (Fin k × Fin l) ⊕ (Fin k ⊕ Fin l), (∀ i, ca i none = Sum.inr (Sum.inl i)) ∧ (∀ i j, ca i (some j) = Sum.inl (i, j)) :=
    ⟨fun i o => o.elim (Sum.inr (Sum.inl i)) (fun j => Sum.inl (i, j)), fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨cb, hcb1, hcb2⟩ : ∃ cb : Fin l → Option (Fin k) → (Fin k × Fin l) ⊕ (Fin k ⊕ Fin l), (∀ j, cb j none = Sum.inr (Sum.inr j)) ∧ (∀ j i, cb j (some i) = Sum.inl (i, j)) :=
    ⟨fun j o => o.elim (Sum.inr (Sum.inr j)) (fun i => Sum.inl (i, j)), fun _ => rfl, fun _ _ => rfl⟩
  have hcaI : ∀ i i' o o', ca i o = ca i' o' → i = i' := by
    intro i i' o o' h; cases o <;> cases o' <;>
      simp only [hca1, hca2, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq] at h
    case none.none => exact h
    case some.some => exact h.1
  have hcbI : ∀ j j' o o', cb j o = cb j' o' → j = j' := by
    intro j j' o o' h; cases o <;> cases o' <;>
      simp only [hcb1, hcb2, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq] at h
    case none.none => exact h
    case some.some => exact h.2
  -- splitting each noise value along the cells
  have hdecA : ∀ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) =ᵐ[P] fun ω => ∑ o, G (ca i o) ω := by
    intro i; have hsum : indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ) = ∑ o, ind (ca i o) := by
      apply Lp.ext; filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA i) (hμs := hAf i) (c := (1 : ℝ)),
        Lp.coeFn_finsetSum (Finset.univ : Finset (Option (Fin l))) (fun o => ind (ca i o)),
        ae_all_iff.mpr fun o : Option (Fin l) =>
          indicatorConstLp_coeFn (p := 2) (hs := hcm (ca i o)) (hμs := hcf (ca i o)) (c := (1 : ℝ))] with x h1 h2 h3
      rw [h1, h2, Finset.sum_apply]; simp only [ind]; simp_rw [h3]; rw [Fintype.sum_option, hca1, hc2]; simp_rw [hca2, hc1]
      exact timeCell_indicator_one_eq_diff_add_sum (A i) B hdB x
    rw [hsum]; have heq := hW.sum_ae Finset.univ (fun _ => (1 : ℝ)) (fun o : Option (Fin l) => ind (ca i o)); simpa only [one_smul, one_mul] using heq
  have hdecB : ∀ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) =ᵐ[P] fun ω => ∑ o, G (cb j o) ω := by
    intro j; have hsum : indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ) = ∑ o, ind (cb j o) := by
      apply Lp.ext; filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB j) (hμs := hBf j) (c := (1 : ℝ)),
        Lp.coeFn_finsetSum (Finset.univ : Finset (Option (Fin k))) (fun o => ind (cb j o)),
        ae_all_iff.mpr fun o : Option (Fin k) =>
          indicatorConstLp_coeFn (p := 2) (hs := hcm (cb j o)) (hμs := hcf (cb j o)) (c := (1 : ℝ))] with x h1 h2 h3
      rw [h1, h2, Finset.sum_apply]; simp only [ind]; simp_rw [h3]; rw [Fintype.sum_option, hcb1, hc3]; simp_rw [hcb2, hc1, Set.inter_comm (A _) (B j)]
      exact timeCell_indicator_one_eq_diff_add_sum (B j) A hdA x
    rw [hsum]; have heq := hW.sum_ae Finset.univ (fun _ => (1 : ℝ)) (fun o : Option (Fin k) => ind (cb j o)); simpa only [one_smul, one_mul] using heq
  -- the expansion of the product of the two products
  let Sa : (Fin k → Option (Fin l)) → Finset ((Fin k × Fin l) ⊕ (Fin k ⊕ Fin l)) := fun φ => Finset.univ.image fun i => ca i (φ i)
  let Sb : (Fin l → Option (Fin k)) → Finset ((Fin k × Fin l) ⊕ (Fin k ⊕ Fin l)) := fun ψ => Finset.univ.image fun j => cb j (ψ j)
  have hexpand : ∀ᵐ ω ∂P, (∏ i, W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω) * (∏ j, W (indicatorConstLp 2 (hB j) (hBf j) (1 : ℝ)) ω) =
      ∑ φ : Fin k → Option (Fin l), ∑ ψ : Fin l → Option (Fin k), (∏ c ∈ Sa φ, G c ω) * (∏ c ∈ Sb ψ, G c ω) := by
    filter_upwards [ae_all_iff.mpr hdecA, ae_all_iff.mpr hdecB] with ω hωA hωB; simp_rw [hωA, hωB]
    rw [Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun ψ _ => ?_; congr 1
    · rw [Finset.prod_image fun i _ i' _ h => hcaI i i' _ _ h]
    · rw [Finset.prod_image fun j _ j' _ h => hcbI j j' _ _ h]
  have hint : ∀ Sa' Sb' : Finset ((Fin k × Fin l) ⊕ (Fin k ⊕ Fin l)), Integrable (fun ω => (∏ c ∈ Sa', G c ω) * (∏ c ∈ Sb', G c ω)) P := by
    intro Sa' Sb'; exact (memLp_prod_of_all_moments (q := 2) Sa' G (fun c _ p hp => hmom _ p hp) ENNReal.ofNat_ne_top).integrable_mul
      (memLp_prod_of_all_moments (q := 2) Sb' G (fun c _ p hp => hmom _ p hp) ENNReal.ofNat_ne_top)
  rw [integral_congr_ae hexpand, integral_finsetSum _ fun φ _ =>
    integrable_finsetSum _ fun ψ _ => hint _ _]
  apply Finset.sum_eq_zero; intro φ _; rw [integral_finsetSum _ fun ψ _ => hint _ _]; apply Finset.sum_eq_zero; intro ψ _; have ha : (Sa φ).card = k := by
    dsimp only [Sa]; rw [Finset.card_image_of_injective _ (fun i i' h => hcaI i i' _ _ h), Finset.card_univ, Fintype.card_fin]
  have hb : (Sb ψ).card = l := by dsimp only [Sb]; rw [Finset.card_image_of_injective _ (fun j j' h => hcbI j j' _ _ h), Finset.card_univ, Fintype.card_fin]
  have hne : Sa φ ≠ Sb ψ := fun he => hkl (ha.symm.trans ((congrArg Finset.card he).trans hb)); exact (hcore (Sa φ) (Sb ψ)).2.trans (ite_eq_right hne)

/-- Products of `L²` tests in separate variables are `L²`; their squared
norm is the product of the squared norms, also in order zero ([BI-6.1]). -/
theorem exists_tensorKernel_lp_provider
    {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ]
    (n : ℕ) (f : Fin n → Lp ℝ 2 μ) :
    ∃ K : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)), (K : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)] tensorKernel (fun i => (f i : T → ℝ)) ∧ ‖K‖ ^ 2 = ∏ i, ‖f i‖ ^ 2 := by
  -- Fubini gives integrability and the product formula for the squared tensor.
  have hsq : Integrable (fun z : Fin n → T => ∏ i, (f i (z i)) ^ 2) (Measure.pi (fun _ : Fin n => μ)) := Integrable.fintype_prod fun i => (Lp.memLp (f i)).integrable_sq
  have hmeas : StronglyMeasurable (tensorKernel (fun i => (f i : T → ℝ))) := Finset.stronglyMeasurable_fun_prod _ fun i _ =>
      (Lp.stronglyMeasurable (f i)).comp_measurable (measurable_pi_apply i)
  have hmem : MemLp (tensorKernel (fun i => (f i : T → ℝ))) 2 (Measure.pi (fun _ : Fin n => μ)) := by
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2; simpa only [tensorKernel, Finset.prod_pow] using hsq
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  -- Identify the norm of the unique almost-everywhere class.
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = ∫ z : Fin n → T, ∏ i, f i (z i) ^ 2 ∂Measure.pi (fun _ : Fin n => μ) := by
      apply integral_congr_ae; filter_upwards [hmem.coeFn_toLp] with z hz; rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; exact (Finset.prod_pow _ _ _).symm
    _ = ∏ i, ∫ z, f i z ^ 2 ∂μ := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) (fun i z => f i z ^ 2)
    _ = ∏ i, ‖f i‖ ^ 2 := by
      apply Finset.prod_congr rfl; intro i _; rw [← real_inner_self_eq_norm_sq, L2.inner_def]; apply integral_congr_ae
      exact ae_of_all _ fun z => by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The `L²` tensor class constructed from the separate-variable product ([BI-6.1]). -/
noncomputable def tensorLp {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ] (n : ℕ) (f : Fin n → Lp ℝ 2 μ) : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) :=
  (exists_tensorKernel_lp_provider μ n f).choose

/-- The tensor class has the literal tensor representative and product norm ([BI-6.1]). -/
theorem tensorLp_spec {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ] (n : ℕ) (f : Fin n → Lp ℝ 2 μ) :
    (tensorLp μ n f : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)] tensorKernel (fun i => (f i : T → ℝ)) ∧ ‖tensorLp μ n f‖ ^ 2 = ∏ i, ‖f i‖ ^ 2 :=
  (exists_tensorKernel_lp_provider μ n f).choose_spec

/-- The separate-variable tensor as a continuous multilinear map; [BI-6.1]. -/
noncomputable def tensorMultilinear {T : Type*} [MeasurableSpace T] (μ : Measure T) [SigmaFinite μ] (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Lp ℝ 2 μ)
      (Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ))) := by
  classical
  -- Multilinearity follows coordinatewise from the literal tensor representative.
  let M : MultilinearMap ℝ (fun _ : Fin n => Lp ℝ 2 μ) (Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ))) :=
    { toFun := tensorLp μ n
      map_update_add' := by
        intro _ f i x y; apply Lp.ext
        filter_upwards [(tensorLp_spec μ n (Function.update f i (x + y))).1, (tensorLp_spec μ n (Function.update f i x)).1, (tensorLp_spec μ n (Function.update f i y)).1,
          Lp.coeFn_add (tensorLp μ n (Function.update f i x)) (tensorLp μ n (Function.update f i y)),
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae (Lp.coeFn_add x y)]
          with z hxy hx hy hadd hi
        rw [hadd]; simp only [Pi.add_apply]; rw [hxy, hx, hy]; simp only [tensorKernel]
        have hcoeff (v : Lp ℝ 2 μ) : (fun j => (Function.update f i v j) (z j)) = Function.update (fun j => f j (z j)) i (v (z i)) := by
          exact funext (Function.apply_update (fun j (v : Lp ℝ 2 μ) => v (z j)) f i v)
        rw [hcoeff, hcoeff, hcoeff, hi]; exact (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_update_add _ _ _ _
      map_update_smul' := by
        intro _ f i c x; apply Lp.ext
        filter_upwards [(tensorLp_spec μ n (Function.update f i (c • x))).1, (tensorLp_spec μ n (Function.update f i x)).1, Lp.coeFn_smul c (tensorLp μ n (Function.update f i x)),
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae (Lp.coeFn_smul c x)]
          with z hcx hx hsmul hi
        rw [hsmul]; simp only [Pi.smul_apply]; rw [hcx, hx]; simp only [Pi.smul_apply, smul_eq_mul, tensorKernel] at hi ⊢
        have hcoeff (v : Lp ℝ 2 μ) : (fun j => (Function.update f i v j) (z j)) = Function.update (fun j => f j (z j)) i (v (z i)) := by
          exact funext (Function.apply_update (fun j (v : Lp ℝ 2 μ) => v (z j)) f i v)
        rw [hcoeff, hcoeff, hi]; exact (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_update_smul _ _ _ _ }
  -- The product norm bounds this multilinear map by one, also at order zero.
  refine M.mkContinuous 1 fun f => ?_; have hn := (tensorLp_spec μ n f).2; have hn' : ‖tensorLp μ n f‖ = ∏ i, ‖f i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)).mp; rw [← Finset.prod_pow]; exact hn
  change ‖tensorLp μ n f‖ ≤ 1 * ∏ i, ‖f i‖; rw [hn', one_mul]

/-- L² tensors depend continuously on all their factors; [BI-6.1]. -/
theorem continuous_tensorLp {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (n : ℕ) : Continuous (tensorLp μ n) :=
  (tensorMultilinear μ n).cont

private theorem exists_orthogonal_product_multilinear
    {H Ω E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W) (n : ℕ)
    (R : Fin n → E →L[ℝ] H) (hR : ∀ i x, ‖R i x‖ ≤ ‖x‖)
    (horth : ∀ f : Fin n → E, Pairwise (fun i j => inner ℝ (R i (f i)) (R j (f j)) = 0)) :
    ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (Lp ℝ 2 P), ∀ f, (M f : Ω → ℝ) =ᵐ[P] (fun ω => ∏ i, W (R i (f i)) ω) ∧ ‖M f‖ ^ 2 = ∏ i, ‖R i (f i)‖ ^ 2 := by
  classical
  have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hmem (f : Fin n → E) : MemLp (fun ω => ∏ i, W (R i (f i)) ω) 2 P := memLp_prod_of_all_moments _ _ (fun i _ p hp =>
      (hW.2.1.hasGaussianLaw_eval _).memLp hp) ENNReal.ofNat_ne_top
  let X (f : Fin n → E) : Lp ℝ 2 P := (hmem f).toLp _; have hX (f : Fin n → E) : (X f : Ω → ℝ) =ᵐ[P] fun ω => ∏ i, W (R i (f i)) ω := (hmem f).coeFn_toLp
  let L : MultilinearMap ℝ (fun _ : Fin n => E) (Lp ℝ 2 P) :=
    { toFun := X
      map_update_add' := by
        intro _ f i x y
        have hcoeff (f : Fin n → E) (i : Fin n) (v : E) (ω : Ω) : (fun j => W (R j (Function.update f i v j)) ω) = Function.update (fun j => W (R j (f j)) ω) i (W (R i v) ω) := by
          exact funext (Function.apply_update (fun j v => W (R j v) ω) f i v)
        apply Lp.ext; have hlin : W (R i (x + y)) =ᵐ[P] fun ω => W (R i x) ω + W (R i y) ω := by
          filter_upwards [hW.2.2.2.1 1 1 (R i x) (R i y)] with ω hω; simpa only [map_add, one_smul, one_mul] using hω
        filter_upwards [hX (Function.update f i (x + y)), hX (Function.update f i x), hX (Function.update f i y), Lp.coeFn_add (X (Function.update f i x))
            (X (Function.update f i y)), hlin] with ω hxy hx hy hadd hi
        rw [hadd]; simp only [Pi.add_apply]; rw [hxy, hx, hy]; change Finset.univ.prod (fun j => W (R j (Function.update f i (x + y) j)) ω) = _; rw [hcoeff, hcoeff, hcoeff, hi]
        exact (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_update_add _ _ _ _
      map_update_smul' := by
        intro _ f i c x
        have hcoeff (f : Fin n → E) (i : Fin n) (v : E) (ω : Ω) : (fun j => W (R j (Function.update f i v j)) ω) = Function.update (fun j => W (R j (f j)) ω) i (W (R i v) ω) := by
          exact funext (Function.apply_update (fun j v => W (R j v) ω) f i v)
        apply Lp.ext; have hlin : W (R i (c • x)) =ᵐ[P] fun ω => c * W (R i x) ω := by
          filter_upwards [hW.2.2.2.1 c 0 (R i x) 0] with ω hω; simpa only [map_smul, zero_smul, add_zero, zero_mul] using hω
        filter_upwards [hX (Function.update f i (c • x)), hX (Function.update f i x), Lp.coeFn_smul c (X (Function.update f i x)), hlin] with ω hcx hx hsmul hi; rw [hsmul]
        simp only [Pi.smul_apply, smul_eq_mul]; rw [hcx, hx]; change Finset.univ.prod (fun j => W (R j (Function.update f i (c • x) j)) ω) = _; rw [hcoeff, hcoeff, hi]
        exact (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_update_smul _ _ _ _ }
  have hnorm (f : Fin n → E) : ‖X f‖ ^ 2 = ∏ i, ‖R i (f i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ ω, (∏ i, W (R i (f i)) ω) * (∏ i, W (R i (f i)) ω) ∂P := by
        apply integral_congr_ae; filter_upwards [hX f] with ω hω; rw [hω, real_inner_comm, RCLike.inner_apply, conj_trivial]
      _ = _ := by
        simpa only [ite_true] using (integral_prod_mul_prod_isonormal_orthogonal P W hW _ (horth f) Finset.univ Finset.univ).2
  have hbound (f : Fin n → E) : ‖L f‖ ≤ 1 * ∏ i, ‖f i‖ := by
    change ‖X f‖ ≤ 1 * ∏ i, ‖f i‖; rw [one_mul]; have heq : ‖X f‖ = ∏ i, ‖R i (f i)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp; rw [← Finset.prod_pow]; exact hnorm f
    rw [heq]; exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg (R i (f i))) (fun i _ => hR i (f i))
  exact ⟨L.mkContinuous 1 hbound, fun f => ⟨hX f, hnorm f⟩⟩

private theorem multilinear_eq_of_indicator
    {T F : Type*} [MeasurableSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure T) (n : ℕ)
    (M N : ContinuousMultilinearMap ℝ (fun _ : Fin n => Lp ℝ 2 μ) F)
    (h : ∀ (A : Fin n → Set T) (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, μ (A i) ≠ ∞) (c : Fin n → ℝ), M (fun i => indicatorConstLp 2 (hA i) (hAf i) (c i)) =
        N (fun i => indicatorConstLp 2 (hA i) (hAf i) (c i))) : M = N := by
  classical
  let S : Set (Lp ℝ 2 μ) := {f | ∃ (A : Set T) (hA : MeasurableSet A) (hAf : μ A ≠ ∞) (c : ℝ), f = indicatorConstLp 2 hA hAf c}
  have hstep (s : Finset (Fin n)) : ∀ f, (∀ i, i ∉ s → f i ∈ S) → M f = N f := by
    induction s using Finset.induction_on with
    | empty =>
      intro f hf; have hh : ∀ i, ∃ (A : Set T) (hA : MeasurableSet A) (hAf : μ A ≠ ∞) (c : ℝ), f i = indicatorConstLp 2 hA hAf c := fun i => hf i (Finset.notMem_empty i)
      choose A hA hAf c hc using hh; have he : f = fun i => indicatorConstLp 2 (hA i) (hAf i) (c i) := funext hc; rw [he]; exact h A hA hAf c
    | @insert i s hi ih =>
      intro f hf; let L := M.toContinuousLinearMap f i; let R := N.toContinuousLinearMap f i; have heq : ∀ x : Lp ℝ 2 μ, L x = R x := by
        apply Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun x => L x = R x)
        · intro c A hA hAf; change M (Function.update f i _) = N (Function.update f i _); apply ih; intro j hj; by_cases hji : j = i
          · subst j; simp only [Function.update_self]; exact ⟨A, hA, hAf.ne, c, Lp.simpleFunc.coe_indicatorConst hA hAf.ne c⟩
          · rw [Function.update_of_ne hji]; exact hf j (by simp only [Finset.mem_insert, not_or]; exact ⟨hji, hj⟩)
        · intro x y hx hy _ hxe hye; rw [map_add, map_add, hxe, hye]
        · exact isClosed_eq L.continuous R.continuous
      have he := heq (f i); simpa only [L, R, ContinuousMultilinearMap.toContinuousLinearMap_apply, Function.update_eq_self] using he
  apply ContinuousMultilinearMap.ext; intro f; exact hstep Finset.univ f (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- The off-diagonal characterization extends from disjoint boxes to
arbitrary `L²` tests supported in disjoint measurable sets. The integral
of their tensor is their Gaussian product, with squared norm the product
of their variances. No atomlessness or finite cell measure is needed for
this local assertion; order zero is included ([BI-6.1]). -/
theorem offDiagonal_integral_tensorKernel_provider
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) [SigmaFinite μ] (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W n I)
    (A : Fin n → Set T) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A))
    (f : Fin n → Lp ℝ 2 μ)
    (hf : ∀ i, ∀ᵐ z ∂μ, z ∉ A i → f i z = 0) :
    MemLp (fun ω => ∏ i, W (f i) ω) 2 P ∧
    ∃ K : Lp ℝ 2 (Measure.pi (fun _ : Fin n => μ)), (K : (Fin n → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin n => μ)] tensorKernel (fun i => (f i : T → ℝ)) ∧
      (I K : Ω → ℝ) =ᵐ[P] (fun ω => ∏ i, W (f i) ω) ∧
      ‖I K‖ ^ 2 = ∏ i, ‖f i‖ ^ 2 := by
  classical
  let R : Fin n → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun i => lpRestriction μ (A i) (hA i); have hR (i : Fin n) (x : Lp ℝ 2 μ) : ‖R i x‖ ≤ ‖x‖ := by
    exact norm_lpRestriction_le μ (A i) (hA i) x
  have horth (g : Fin n → Lp ℝ 2 μ) : Pairwise (fun i j => inner ℝ (R i (g i)) (R j (g j)) = 0) := by
    intro i j hij; rw [L2.inner_def]; apply integral_eq_zero_of_ae; filter_upwards [lpRestriction_coe μ (A i) (hA i) (g i), lpRestriction_coe μ (A j) (hA j) (g j)] with t hi hj
    rw [hi, hj]; by_cases ht : t ∈ A i
    · have htj : t ∉ A j := fun hj => Set.disjoint_left.mp (hdisj hij) ht hj; rw [Set.indicator_of_notMem htj, inner_zero_right]; rfl
    · rw [Set.indicator_of_notMem ht, inner_zero_left]; rfl
  obtain ⟨N, hN⟩ := exists_orthogonal_product_multilinear P W hW n R hR horth; let M := I.compContinuousMultilinearMap ((tensorMultilinear μ n).compContinuousLinearMap R)
  -- On finite-measure indicators the assertion is exactly the disjoint-box rule.
  have hMN : M = N := by
    apply multilinear_eq_of_indicator μ n M N; intro B hB hBf c
    have hscale (i : Fin n) : indicatorConstLp 2 (hB i) (hBf i) (c i) = c i • indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB i) (hμs := hBf i) (c := c i), indicatorConstLp_coeFn (p := 2) (hs := hB i) (hμs := hBf i) (c := (1 : ℝ)),
        Lp.coeFn_smul (c i) (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ))] with t hc h1 hsmul
      rw [hsmul]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hc, h1]; by_cases ht : t ∈ B i <;> simp only [Set.indicator_apply, ht, ↓reduceIte, mul_one, mul_zero]
    rw [funext hscale, M.map_smul_univ, N.map_smul_univ]; congr 1; let D (i : Fin n) := A i ∩ B i; have hD (i : Fin n) : MeasurableSet (D i) := (hA i).inter (hB i)
    have hDf (i : Fin n) : μ (D i) ≠ ∞ := ne_top_of_le_ne_top (hBf i) (measure_mono Set.inter_subset_right); have hDd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
      (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hDp : Measure.pi (fun _ : Fin n => μ) (Set.univ.pi D) ≠ ∞ := by rw [Measure.pi_pi]; exact ENNReal.prod_ne_top fun i _ => hDf i
    let g (i : Fin n) := indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ); have hRg (i : Fin n) : R i (g i) = indicatorConstLp 2 (hD i) (hDf i) (1 : ℝ) := by
      apply Lp.ext; filter_upwards [lpRestriction_coe μ (A i) (hA i) (g i), indicatorConstLp_coeFn (p := 2) (hs := hB i) (hμs := hBf i) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hD i) (hμs := hDf i) (c := (1 : ℝ))]
        with t hR htB htD
      rw [hR, htD]; by_cases ht : t ∈ A i
      · rw [Set.indicator_of_mem ht, htB]; by_cases ht' : t ∈ B i <;> simp only [Set.indicator_apply, D, Set.mem_inter_iff, ht, ht', true_and, ↓reduceIte]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht h.1)]
    have hK : tensorLp μ n (fun i => R i (g i)) = indicatorConstLp 2 (MeasurableSet.univ_pi hD) hDp (1 : ℝ) := by
      apply Lp.ext; filter_upwards [(tensorLp_spec μ n (fun i => R i (g i))).1, ae_all_iff.mpr (fun i : Fin n => (Measure.quasiMeasurePreserving_eval
          (fun _ : Fin n => μ) i).ae (indicatorConstLp_coeFn (p := 2) (hs := hD i) (hμs := hDf i) (c := (1 : ℝ)))),
        indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi hD) (hμs := hDp) (c := (1 : ℝ))] with z hz hi hbox
      rw [hz, hbox]; simp only [tensorKernel, hRg]; simp_rw [hi]; simp only [Set.indicator_apply, Set.mem_univ_pi, Function.eval]; by_cases h : ∀ i, z i ∈ D i
      · rw [ite_eq_left h]; exact Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
      · rw [ite_eq_right h]; obtain ⟨i, hi⟩ := not_forall.mp h; exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    change I (tensorLp μ n (fun i => R i (g i))) = N g; rw [hK]; apply Lp.ext; exact (hI D hD hDf hDp hDd).trans (by
      simpa only [hRg] using (hN g).1.symm)
  -- Extend in every L² coordinate, then remove the restrictions using the support hypotheses.
  have hRf (i : Fin n) : R i (f i) = f i := by
    apply Lp.ext; filter_upwards [lpRestriction_coe μ (A i) (hA i) (f i), hf i] with t hR ht; rw [hR]; by_cases h : t ∈ A i
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h, ht h]
  have hIf : I (tensorLp μ n f) = N f := by have he := congrArg (fun L => L f) hMN; change I (tensorLp μ n (fun i => R i (f i))) = N f at he; simpa only [hRf] using he
  have hco : (I (tensorLp μ n f) : Ω → ℝ) =ᵐ[P] fun ω => ∏ i, W (f i) ω := by rw [hIf]; simpa only [hRf] using (hN f).1
  refine ⟨(memLp_congr_ae hco).mp (Lp.memLp (I (tensorLp μ n f))), tensorLp μ n f, (tensorLp_spec μ n f).1, hco, ?_⟩; rw [hIf]; simpa only [hRf] using (hN f).2

end GaussianAnalysis

end
