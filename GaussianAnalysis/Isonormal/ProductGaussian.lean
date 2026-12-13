module
public import GaussianAnalysis.Isonormal.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space
import GaussianAnalysis.Isonormal.GaussianLimit
import GaussianAnalysis.Isonormal.L2Families
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Product-Gaussian construction from a Hilbert basis

The standard construction for isonormal processes (Nualart 2006, Definition 1.1.1):
independent coordinate Gaussians give an orthonormal family in L², and Hilbert-basis
synthesis extends it to the whole space. The coordinate index is arbitrary.
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

private noncomputable abbrev productP (α : Type*) : Measure (α → ℝ) :=
  Measure.infinitePi (fun _ : α => gaussianReal 0 1)

private theorem coordinate_law {α : Type*} (k : α) :
    HasLaw (fun ω : α → ℝ => ω k) (gaussianReal 0 1) (productP α) where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := Measure.infinitePi_map_eval _ k

private theorem coordinate_memLp {α : Type*} (k : α) :
    MemLp (fun ω : α → ℝ => ω k) 2 (productP α) :=
  (coordinate_law k).hasGaussianLaw.memLp_two

private noncomputable def coordinate {α : Type*} (k : α) : Lp ℝ 2 (productP α) :=
  (coordinate_memLp k).toLp (fun ω => ω k)

private theorem coordinate_coe {α : Type*} (k : α) :
    (coordinate k : (α → ℝ) → ℝ) =ᵐ[(productP α)] fun ω => ω k :=
  (coordinate_memLp k).coeFn_toLp

private theorem coordinate_mean {α : Type*} (k : α) : ∫ ω, ω k ∂(productP α) = 0 := by
  rw [(coordinate_law k).integral_eq, integral_id_gaussianReal]

private theorem coordinate_second {α : Type*} (k : α) : ∫ ω, (ω k) ^ 2 ∂(productP α) = 1 := by
  have hv : Var[fun ω : α → ℝ => ω k; (productP α)] = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [← (coordinate_law k).map_eq, variance_map (by fun_prop) (coordinate_law k).aemeasurable] at h
    exact h
  rw [variance_eq_sub (coordinate_memLp k), coordinate_mean] at hv
  simpa using hv

private theorem coordinate_indep {α : Type*} :
    iIndepFun (fun k (ω : α → ℝ) => ω k) (productP α) :=
  iIndepFun_infinitePi (X := fun (_ : α) (x : ℝ) => x) (by fun_prop)

private theorem coordinate_orthonormal {α : Type*} : Orthonormal ℝ (coordinate (α := α)) := by
  classical
  -- Independence and the first two Gaussian moments give orthonormality.
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have heq : (fun ω => ⟪(coordinate i : (α → ℝ) → ℝ) ω,
      (coordinate j : (α → ℝ) → ℝ) ω⟫_ℝ) =ᵐ[(productP α)] fun ω => ω i * ω j := by
    filter_upwards [coordinate_coe i, coordinate_coe j] with ω hi hj
    simp [hi, hj, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae heq]
  by_cases hij : i = j
  · subst j
    simpa [← sq] using coordinate_second i
  · rw [IndepFun.integral_fun_mul_eq_mul_integral (coordinate_indep.indepFun hij)
        (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable, coordinate_mean, coordinate_mean]
    simp [hij]

private theorem coordinate_sum_gaussian {α : Type*} {ι : Type*} (e : ι → α)
    (he : Function.Injective e) (s : Finset ι) (c : ι → ℝ) :
    HasGaussianLaw (fun ω : α → ℝ => ∑ i ∈ s, c i * ω (e i)) (productP α) := by
  classical
  -- Each finite coordinate family is jointly Gaussian.
  have hg : HasGaussianLaw (fun ω : α → ℝ => fun i : s => ω (e i)) (productP α) :=
    ((coordinate_indep.precomp he).restrict s).hasGaussianLaw
      (fun i => (coordinate_law (e i)).hasGaussianLaw)
  let L : (s → ℝ) →L[ℝ] ℝ := ∑ i : s, c i • ContinuousLinearMap.proj i
  convert hg.map_fun L using 1
  funext ω
  simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact (Finset.sum_coe_sort s (fun i => c i * ω (e i))).symm

private theorem coordinate_combination_coe {α : Type*} {ι : Type*} (e : ι → α)
    (s : Finset ι) (c : ι → ℝ) :
    ((∑ i ∈ s, c i • coordinate (e i) : Lp ℝ 2 (productP α)) : (α → ℝ) → ℝ)
      =ᵐ[(productP α)] fun ω => ∑ i ∈ s, c i * ω (e i) := by
  classical
  have hs := Lp.coeFn_fun_finsetSum s (fun i => c i • coordinate (e i))
  have hall : ∀ᵐ ω ∂(productP α), ∀ i : s,
      (c i • coordinate (e i) : Lp ℝ 2 (productP α)) ω = c i * ω (e i) :=
    ae_all_iff.mpr fun i =>
      (Lp.coeFn_smul (c i) (coordinate (e i))).trans
        ((coordinate_coe (e i)).const_smul (c i))
  filter_upwards [hs, hall] with ω hsum hallω
  rw [hsum]
  exact Finset.sum_congr rfl fun i hi => hallω ⟨i, hi⟩

private theorem coordinate_combination_mean {α : Type*} {ι : Type*} (e : ι → α)
    (s : Finset ι) (c : ι → ℝ) :
    ∫ ω, (∑ i ∈ s, c i * ω (e i)) ∂(productP α) = 0 := by
  rw [integral_finsetSum s (fun i _ =>
    ((coordinate_memLp (e i)).integrable (by norm_num)).const_mul (c i))]
  simp only [integral_const_mul, coordinate_mean, mul_zero, Finset.sum_const_zero]

private theorem basis_isometry {α : Type*} {H : Type*} {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (e : ι → α) (he : Function.Injective e) :
    ∃ Φ : H →ₗᵢ[ℝ] Lp ℝ 2 (productP α), ∀ i, Φ (b i) = coordinate (e i) := by
  classical
  -- Synthesize the coordinate family using the Hilbert-basis representation.
  have hv : Orthonormal ℝ (fun i => coordinate (e i)) :=
    coordinate_orthonormal.comp e he
  let Φ := hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  refine ⟨Φ, fun i => ?_⟩
  change hv.orthogonalFamily.linearIsometry (b.repr (b i)) = _
  rw [b.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  simp only [LinearIsometry.toSpanSingleton_apply, one_smul]

private theorem span_properties {α : Type*} {H : Type*} {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (e : ι → α) (he : Function.Injective e)
    (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 (productP α)) (hΦ : ∀ i, Φ (b i) = coordinate (e i))
    (x : H) (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    (∫ ω, (Φ x : (α → ℝ) → ℝ) ω ∂(productP α) = 0) ∧
      HasGaussianLaw (Φ x : (α → ℝ) → ℝ) (productP α) := by
  classical
  -- In the algebraic span, use the same finite coefficients for the coordinates.
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hmap : Φ x = ∑ i ∈ c.support, c i • coordinate (e i) := by
    rw [← hc]
    simp only [Finsupp.sum, map_sum, map_smul, hΦ]
  have hae : (Φ x : (α → ℝ) → ℝ) =ᵐ[(productP α)]
      fun ω => ∑ i ∈ c.support, c i * ω (e i) := by
    rw [hmap]
    exact coordinate_combination_coe e c.support c
  exact ⟨(integral_congr_ae hae).trans (coordinate_combination_mean e c.support c),
    (coordinate_sum_gaussian e he c.support c).congr hae.symm⟩

private theorem isometry_properties {α : Type*} {H : Type*} {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (e : ι → α) (he : Function.Injective e)
    (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 (productP α)) (hΦ : ∀ i, Φ (b i) = coordinate (e i))
    (x : H) : (∫ ω, (Φ x : (α → ℝ) → ℝ) ω ∂(productP α) = 0) ∧
      HasGaussianLaw (Φ x : (α → ℝ) → ℝ) (productP α) := by
  -- Approximate by the algebraic span and pass to the L² limit.
  have hx : x ∈ closure (Submodule.span ℝ (Set.range b) : Set H) := by
    change x ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure
    rw [b.dense_span]
    trivial
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  have hp := fun n => span_properties b e he Φ hΦ (xs n) (hxs n)
  have hconv : Tendsto (fun n => Φ (xs n)) atTop (𝓝 (Φ x)) :=
    (Φ.continuous.tendsto x).comp hlim
  -- The mean is the continuous inner product with the constant one.
  let one : Lp ℝ 2 (productP α) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (productP α) Set.univ) (1 : ℝ)
  have hm : ∀ Y : Lp ℝ 2 (productP α),
      ∫ ω, (Y : (α → ℝ) → ℝ) ω ∂(productP α) = ⟪one, Y⟫_ℝ := by
    intro Y
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  have hc : Continuous (fun Y : Lp ℝ 2 (productP α) => ⟪one, Y⟫_ℝ) :=
    continuous_const.inner continuous_id
  have hmean : ∫ ω, (Φ x : (α → ℝ) → ℝ) ω ∂(productP α) = 0 := by
    rw [hm]
    apply tendsto_nhds_unique ((hc.tendsto (Φ x)).comp hconv)
    have heq : (fun n => ⟪one, Φ (xs n)⟫_ℝ) = fun _ => (0 : ℝ) := by
      funext n
      rw [← hm, (hp n).1]
    simp only [Function.comp_def]
    rw [heq]
    exact tendsto_const_nhds
  exact ⟨hmean, hasGaussianLaw_of_tendsto_L2 (productP α) (fun n => Φ (xs n)) (Φ x)
    (fun n => (hp n).2) hconv⟩

/-- The Hilbert-basis construction of an isonormal process (Nualart 2006,
Definition 1.1.1), realized in L² of a product of standard Gaussians. Any injection
of the basis index into the coordinate index suffices; separability is unnecessary. -/
theorem exists_productGaussian_isometry_of_hilbertBasis {α : Type*} {H : Type*} {ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (e : ι → α) (he : Function.Injective e) :
    ∃ Φ : H →ₗᵢ[ℝ] Lp ℝ 2 (Measure.infinitePi (fun _ : α => gaussianReal 0 1)),
      (∀ f, Integrable (Φ f : (α → ℝ) → ℝ)
        (Measure.infinitePi (fun _ : α => gaussianReal 0 1)) ∧
        ∫ ω, (Φ f : (α → ℝ) → ℝ) ω
          ∂(Measure.infinitePi (fun _ : α => gaussianReal 0 1)) = 0) ∧
      IsGaussianProcess (fun f => (Φ f : (α → ℝ) → ℝ))
        (Measure.infinitePi (fun _ : α => gaussianReal 0 1)) := by
  -- Extend the orthonormal coordinates from the basis, then pass to limits.
  obtain ⟨Φ, hΦ⟩ := basis_isometry b e he
  have hp := isometry_properties b e he Φ hΦ
  -- Scalar Gaussianity gives the Gaussian law of every finite family.
  exact ⟨Φ, (fun f => ⟨(Lp.memLp (Φ f)).integrable (by norm_num), (hp f).1⟩),
    gaussian_process_of_L2_scalars (productP α) Φ (fun f => (hp f).2)⟩

end GaussianAnalysis
end
