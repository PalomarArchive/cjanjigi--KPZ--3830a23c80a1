module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tensor products of a real L² Hilbert basis

The products of the vectors of a countable real L² basis form a Hilbert basis
on the product plane. Fubini gives orthonormality, and completeness follows by
applying the one-dimensional basis first to section coefficients and then to
almost every section. This is the tensor-basis argument used in `sec:WNsetting`
(Simon, Theorem 4.8.11).
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

local notation "E" => Lp ℝ 2 (volume : Measure ℝ)
local notation "P" => Lp ℝ 2 (volume : Measure (ℝ × ℝ))

private theorem lp_mul_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : Lp ℝ 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) = inner ℝ f g := by
  constructor
  · simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f g
  · simp only [L2.inner_def, Real.inner_apply]

private theorem memLp_tensor (f g : E) :
    MemLp (fun z : ℝ × ℝ => f z.1 * g z.2) 2 volume := by
  -- The square of a product is integrable by the product-integrability theorem.
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1 * g z.2)
      (volume.prod volume) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  rw [Measure.volume_eq_prod]
  apply (memLp_two_iff_integrable_sq hm).2
  simpa only [mul_pow] using
    (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp g).integrable_sq

private def tensorVector (f g : E) : P :=
  (memLp_tensor f g).toLp (fun z : ℝ × ℝ => f z.1 * g z.2)

private theorem tensorVector_ae (f g : E) :
    tensorVector f g =ᵐ[volume] fun z => f z.1 * g z.2 :=
  (memLp_tensor f g).coeFn_toLp

private theorem tensorVector_inner (f g u v : E) :
    inner ℝ (tensorVector f g) (tensorVector u v) =
      inner ℝ f u * inner ℝ g v := by
  -- Each one-dimensional inner-product integrand is integrable.
  have hi := (lp_mul_integral f u).1.mul_prod (lp_mul_integral g v).1
  have he : (fun z : ℝ × ℝ => tensorVector f g z * tensorVector u v z) =ᵐ[volume]
      fun z => (f z.1 * u z.1) * (g z.2 * v z.2) := by
    filter_upwards [tensorVector_ae f g, tensorVector_ae u v] with z hz hz'
    rw [hz, hz']
    ring
  rw [← (lp_mul_integral _ _).2, integral_congr_ae he, Measure.volume_eq_prod]
  -- Fubini factors the product of the two integrable functions.
  rw [integral_prod _ hi]
  simp only [integral_const_mul, integral_mul_const,
    (lp_mul_integral f u).2, (lp_mul_integral g v).2]

private theorem tensorVector_orthonormal (b : HilbertBasis ℕ ℝ E) :
    Orthonormal ℝ (fun i : ℕ × ℕ => tensorVector (b i.1) (b i.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [tensorVector_inner, orthonormal_iff_ite.mp b.orthonormal,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

private theorem memLp_sections (F : P) :
    ∀ᵐ t ∂volume, MemLp (fun x => F (t, x)) 2 volume := by
  -- Fubini for the integrable square gives square-integrable sections a.e.
  have hi : Integrable (fun z : ℝ × ℝ => F z ^ 2) (volume.prod volume) :=
    (Lp.memLp F).integrable_sq
  filter_upwards [hi.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq
    ((Lp.stronglyMeasurable F).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable).2 ht

private theorem section_coefficient_memLp (F : P) (g : E)
    (hg : inner ℝ g g = 1) :
    (∀ᵐ t ∂volume, Integrable (fun x => F (t, x) * g x) volume) ∧
      MemLp (fun t => ∫ x, F (t, x) * g x) 2 volume := by
  have hsections := memLp_sections F
  refine ⟨hsections.mono (fun _ ht => ht.integrable_mul (Lp.memLp g)), ?_⟩
  -- Parameter integration is measurable, and Cauchy–Schwarz bounds its square.
  have hm : AEStronglyMeasurable (fun t => ∫ x, F (t, x) * g x) volume :=
    ((Lp.aestronglyMeasurable F).mul
      (Lp.aestronglyMeasurable g).comp_snd).integral_prod_right'
  have hi : Integrable (fun t => ∫ x, F (t, x) ^ 2) volume :=
    (Lp.memLp F).integrable_sq.integral_prod_left
  apply (memLp_two_iff_integrable_sq hm).2
  refine hi.mono_nonneg (hm.pow 2) (Eventually.of_forall fun t => sq_nonneg _) ?_
  filter_upwards [hsections] with t ht
  let s : E := ht.toLp (fun x => F (t, x))
  have ha : (∫ x, F (t, x) * g x) = inner ℝ s g := by
    rw [← (lp_mul_integral s g).2]
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp] with x hx
    rw [hx]
  have hs : (∫ x, F (t, x) ^ 2) = inner ℝ s s := by
    rw [← (lp_mul_integral s s).2]
    apply integral_congr_ae
    filter_upwards [ht.coeFn_toLp] with x hx
    rw [hx, pow_two]
  rw [ha, hs, pow_two]
  simpa only [hg, mul_one] using real_inner_mul_inner_self_le s g

private theorem eq_zero_of_basis_inner (b : HilbertBasis ℕ ℝ E) (f : E)
    (hf : ∀ n, inner ℝ (b n) f = 0) : f = 0 := by
  apply b.repr.injective
  ext n
  rw [b.repr_apply_apply, hf n, b.repr_apply_apply, inner_zero_right]

private theorem tensorVector_complete (b : HilbertBasis ℕ ℝ E) (F : P)
    (hF : ∀ i : ℕ × ℕ, inner ℝ (tensorVector (b i.1) (b i.2)) F = 0) :
    F = 0 := by
  -- Each section coefficient is L² and orthogonal to the whole basis.
  have hc : ∀ n : ℕ, (fun t => ∫ x, F (t, x) * b n x) =ᵐ[volume] 0 := by
    intro n
    have hn : MemLp (fun t => ∫ x, F (t, x) * b n x) 2 volume :=
      (section_coefficient_memLp F (b n)
        (by simp only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow])).2
    let a : E := hn.toLp (fun t => ∫ x, F (t, x) * b n x)
    have ha : a = 0 := by
      apply eq_zero_of_basis_inner b a
      intro m
      -- Cauchy–Schwarz makes the actual triple product integrable before Fubini.
      have hi : Integrable (fun z : ℝ × ℝ => F z * (b m z.1 * b n z.2))
          (volume.prod volume) :=
        (Lp.memLp F).integrable_mul (memLp_tensor (b m) (b n))
      rw [real_inner_comm, ← (lp_mul_integral a (b m)).2]
      calc
        (∫ t, a t * b m t) = ∫ t, (∫ x, F (t, x) * b n x) * b m t := by
          apply integral_congr_ae
          filter_upwards [hn.coeFn_toLp] with t ht
          rw [ht]
        _ = ∫ z : ℝ × ℝ, F z * (b m z.1 * b n z.2) := by
          change _ = ∫ z : ℝ × ℝ, F z * (b m z.1 * b n z.2) ∂volume.prod volume
          rw [integral_prod _ hi]
          apply integral_congr_ae
          exact Eventually.of_forall fun t => by
            dsimp only
            rw [← integral_mul_const]
            congr 1
            ext x
            ring
        _ = inner ℝ F (tensorVector (b m) (b n)) := by
          rw [← (lp_mul_integral F (tensorVector (b m) (b n))).2]
          apply integral_congr_ae
          filter_upwards [tensorVector_ae (b m) (b n)] with z hz
          rw [hz]
        _ = 0 := by rw [real_inner_comm, hF (m, n)]
    exact hn.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp ha)
  -- Intersect the countably many coefficient events, then use section completeness.
  have hsections : ∀ᵐ t ∂volume, (fun x => F (t, x)) =ᵐ[volume] 0 := by
    filter_upwards [memLp_sections F, ae_all_iff.2 hc] with t ht htc
    have hs : ht.toLp (fun x => F (t, x)) = 0 := by
      apply eq_zero_of_basis_inner b
      intro n
      rw [← (lp_mul_integral (b n) (ht.toLp (fun x => F (t, x)))).2]
      calc
        (∫ x, b n x * ht.toLp (fun y => F (t, y)) x) =
            ∫ x, F (t, x) * b n x := by
          apply integral_congr_ae
          filter_upwards [ht.coeFn_toLp] with x hx
          rw [hx, mul_comm]
        _ = 0 := htc n
    exact ht.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hs)
  -- Measurability lets the a.e. section identity return to the product measure.
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  exact (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable F).measurableSet_eq_fun stronglyMeasurable_zero)).2 hsections

/-- A countable real L² basis has a unique product basis on the plane
(`sec:WNsetting`, Simon, Theorem 4.8.11). -/
theorem exists_unique_tensor_hilbertBasis
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    ∃! c : HilbertBasis (ℕ × ℕ) ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
      ∀ i : ℕ × ℕ, (c i : ℝ × ℝ → ℝ) =ᵐ[volume]
        fun z => (b i.1 : ℝ → ℝ) z.1 * (b i.2 : ℝ → ℝ) z.2 := by
  -- The section argument makes the orthogonal complement trivial.
  have hbot : (Submodule.span ℝ (Set.range
      (fun i : ℕ × ℕ => tensorVector (b i.1) (b i.2))))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro F hF
    change F = 0
    apply tensorVector_complete b F
    intro i
    exact (Submodule.mem_orthogonal _ _).1 hF _
      (Submodule.subset_span (Set.mem_range_self i))
  -- The complete orthonormal tensor family constructs the product Hilbert basis.
  let c : HilbertBasis (ℕ × ℕ) ℝ P :=
    HilbertBasis.mkOfOrthogonalEqBot (tensorVector_orthonormal b) hbot
  have hc : ∀ i : ℕ × ℕ, (c i : ℝ × ℝ → ℝ) =ᵐ[volume]
      fun z => (b i.1 : ℝ → ℝ) z.1 * (b i.2 : ℝ → ℝ) z.2 := by
    intro i
    have hci : c i = tensorVector (b i.1) (b i.2) :=
      congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot (tensorVector_orthonormal b) hbot) i
    rw [hci]
    exact tensorVector_ae (b i.1) (b i.2)
  -- A Hilbert basis is determined by its vectors, which are L² a.e. classes.
  exact ⟨c, hc, fun d hd => DFunLike.ext _ _ fun i => Lp.ext ((hd i).trans (hc i).symm)⟩

end HermiteSobolev
