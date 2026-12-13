module

public import HermiteSobolev.Hermite.PlaneBasis
public import HermiteSobolev.Hermite.Coefficients
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.SobolevBasis
public import HermiteSobolev.Space.SchwartzEmbedding

/-! The diagonal inclusion, its Schwartz compatibility and norm identities (`eq:norm1`, `sec:WNsetting`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

private theorem weight_pos (i : ℕ × ℕ) : 0 < hermiteWeight i := by
  unfold hermiteWeight
  positivity

private theorem weight_four_le (i : ℕ × ℕ) : 4 ≤ hermiteWeight i := by
  have h : 1 ≤ 1 + (i.1 : ℝ) + (i.2 : ℝ) := by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1), (Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2)]
  unfold hermiteWeight
  nlinarith [sq_nonneg (1 + (i.1 : ℝ) + (i.2 : ℝ) - 1)]

private theorem coeff_norm_le (f : H) (i : ℕ × ℕ) :
    ‖f i / hermiteWeight i‖ ≤ ‖f i‖ := by
  rw [norm_div, Real.norm_of_nonneg (weight_pos i).le]
  exact div_le_self (norm_nonneg _) ((by norm_num : (1 : ℝ) ≤ 4).trans (weight_four_le i))

private def diagonal : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => f i / hermiteWeight i,
        (lp.memℓp f).mono' (coeff_norm_le f)⟩
      map_add' := by intro f g; apply Subtype.ext; funext i; exact add_div _ _ _
      map_smul' := by intro c f; apply Subtype.ext; funext i; exact mul_div_assoc _ _ _ }
    (1 / 4) (fun f => by
      change ‖(⟨fun i => f i / hermiteWeight i,
        (lp.memℓp f).mono' (coeff_norm_le f)⟩ : H)‖ ≤ (1 / 4) * ‖f‖
      -- The smallest Hermite weight is four.
      have hc : ∀ i, ‖f i / hermiteWeight i‖ ≤ ‖((1 / 4 : ℝ) • f) i‖ := by
        intro i
        simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 4), norm_div,
          Real.norm_of_nonneg (weight_pos i).le]
        calc
          ‖f i‖ / hermiteWeight i ≤ ‖f i‖ / 4 :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (weight_four_le i)
          _ = 1 / 4 * ‖f i‖ := by ring
      simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
        lp.norm_mono (p := 2)
          (x := (⟨fun i => f i / hermiteWeight i, (lp.memℓp f).mono' (coeff_norm_le f)⟩ : H))
          (y := (1 / 4 : ℝ) • f) (by norm_num) hc)

/-- The defining integral is precisely the Hermite coordinate (`eq:norm1`). -/
theorem Inclusion.repr_apply
    (ι : Inclusion) (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : H) (i : ℕ × ℕ) :
    b.repr (ι.val f) i = f i / hermiteWeight i := by
  exact (hermite_repr_eq_integral b hb (ι.val f) i).2.trans (ι.property f i).2

/-- Existence by bounded diagonal multiplication, and uniqueness by coordinates (`eq:norm1`). -/
theorem Inclusion.exists_unique : ∃! ι : H →L[ℝ] L2, IsInclusion ι :=
by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  -- Synthesize the divided coordinates in the complete Hermite basis.
  let T : H →L[ℝ] L2 := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp diagonal
  have hT : IsInclusion T := by
    intro f i
    obtain ⟨hint, heq⟩ := hermite_repr_eq_integral b hb (T f) i
    refine ⟨hint, ?_⟩
    rw [← heq]
    change b.repr (b.repr.symm (diagonal f)) i = _
    rw [b.repr.apply_symm_apply]
    rfl
  refine ⟨T, hT, ?_⟩
  -- Every inclusion has the same complete array of coefficients.
  intro S hS
  apply ContinuousLinearMap.ext
  intro f
  apply b.repr.injective
  apply Subtype.ext
  funext i
  exact (Inclusion.repr_apply ⟨S, hS⟩ b hb f i).trans
    (Inclusion.repr_apply ⟨T, hT⟩ b hb f i).symm

/-- Weighted Sobolev basis vectors map to the unit L² Hermite basis (`sec:WNsetting`). -/
theorem Inclusion.apply_smul_sobolevBasis
    (ι : Inclusion) (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (i : ℕ × ℕ) :
    ι.val (hermiteWeight i • sobolevBasis i) = b i := by
  classical
  apply b.repr.injective
  apply Subtype.ext
  funext j
  rw [Inclusion.repr_apply ι b hb, b.repr_self]
  have hs : sobolevBasis i = lp.single 2 i (1 : ℝ) := by
    exact (sobolevBasis.repr_self i)
  rw [hs]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst j
    simp only [mul_one, div_self (weight_pos i).ne']
  · simp only [mul_zero, zero_div]

/-- A Sobolev basis vector maps to the reciprocal-weight Hermite vector
for the same supplied basis (`sec:WNsetting`). -/
theorem inclusion_sobolev_basis_eq_smul
    (ι : Inclusion) (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (i : ℕ × ℕ) :
    ι.val (sobolevBasis i) = (hermiteWeight i)⁻¹ • b i := by
  -- Undo the normalization in the same complete Hermite basis.
  rw [← Inclusion.apply_smul_sobolevBasis ι b hb i, ← map_smul, smul_smul,
    inv_mul_cancel₀ (weight_pos i).ne', one_smul]

/-- The inclusion extends the Schwartz inclusion (`eq:norm1`). -/
theorem Inclusion.apply_schwartzEmbedding (ι : Inclusion) (J : SchwartzEmbedding) (f : Schwartz) :
    ι.val (J.val f) = f.toLp 2 volume := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  -- Cancel the weight and identify every Hilbert coordinate.
  apply b.repr.injective
  apply Subtype.ext
  funext i
  rw [Inclusion.repr_apply ι b hb, (J.property f i).2, (schwartz_hermite_repr_eq_integral b hb f i).2]
  exact mul_div_cancel_left₀ _ (weight_pos i).ne'

/-- Continuity, coefficientwise injectivity and density of the inclusion (`sec:WNsetting`). -/
theorem Inclusion.continuous_injective_denseRange (ι : Inclusion) :
    Continuous ι.val ∧ Function.Injective ι.val ∧ DenseRange ι.val :=
by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  refine ⟨ι.val.continuous, ?_, ?_⟩
  · intro f g hfg
    apply Subtype.ext
    funext i
    have hc := congrArg (fun v => b.repr v i) hfg
    rw [Inclusion.repr_apply ι b hb, Inclusion.repr_apply ι b hb] at hc
    exact (div_left_inj' (weight_pos i).ne').mp hc
  · -- Every Schwartz L² image lies in the inclusion range.
    obtain ⟨J, hJ, _⟩ := SchwartzEmbedding.exists_unique
    have hr : Set.range (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Plane)) ⊆
        Set.range ι.val := by
      rintro _ ⟨f, rfl⟩
      exact ⟨J f, Inclusion.apply_schwartzEmbedding ι ⟨J, hJ⟩ f⟩
    -- Schwartz density gives density of the containing inclusion range.
    exact Dense.mono hr (SchwartzMap.denseRange_toLpCLM (by norm_num))

/-- The Sobolev basis has its prescribed a.e. Hermite representatives (`sec:WNsetting`). -/
theorem Inclusion.sobolevBasis_ae_eq (ι : Inclusion) (i : ℕ × ℕ) :
    (ι.val (sobolevBasis i) : Plane → ℝ) =ᵐ[volume]
      fun z => (4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2)⁻¹ * planeHermite i z :=
by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  rw [inclusion_sobolev_basis_eq_smul ι b hb i]
  filter_upwards [Lp.coeFn_smul ((hermiteWeight i)⁻¹) (b i), hb i] with z hz hbi
  rw [hz, Pi.smul_apply, smul_eq_mul, hbi]
  rfl

/-- Parseval gives the square norm of the inclusion (`eq:norm1`). -/
theorem Inclusion.norm_sq (ι : Inclusion) (f : H) :
    Summable (fun i : ℕ × ℕ => (f i / hermiteWeight i) ^ 2) ∧
    ‖ι.val f‖ ^ 2 = ∑' i : ℕ × ℕ, (f i / hermiteWeight i) ^ 2 := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  have hc : ∀ i, b.repr (ι.val f) i = f i / hermiteWeight i := Inclusion.repr_apply ι b hb f
  constructor
  · simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hc] using
      lp.summable_inner (𝕜 := ℝ) (b.repr (ι.val f)) (b.repr (ι.val f))
  · rw [← b.repr.norm_map, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hc]

/-- The L² images have the weighted coefficient inner product (`eq:norm1`). -/
theorem Inclusion.inner (ι : Inclusion) (f g : H) :
    inner ℝ (ι.val f) (ι.val g) = ∑' i : ℕ × ℕ, f i * g i / hermiteWeight i ^ 2 := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [Real.inner_apply, Inclusion.repr_apply ι b hb, Inclusion.repr_apply ι b hb]
  ring

/-- The approved Appendix A inclusion result (eq:norm1). -/
theorem exists_unique_inclusion_provider : ∃! ι : H →L[ℝ] L2, IsInclusion ι :=
by
  exact Inclusion.exists_unique

/-- Inclusion divides each Hermite coordinate by its Sobolev weight (`eq:norm1`). -/
theorem inclusion_repr
    (ι : Inclusion) (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (f : H) (i : ℕ × ℕ) :
    b.repr (ι.val f) i = f i / hermiteWeight i :=
  Inclusion.repr_apply ι b hb f i

/-- Weighted Sobolev basis vectors have unit L² Hermite images (`sec:WNsetting`). -/
theorem inclusion_normalized_basis
    (ι : Inclusion) (b : HilbertBasis (ℕ × ℕ) ℝ L2)
    (hb : ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i)
    (i : ℕ × ℕ) :
    ι.val (hermiteWeight i • sobolevBasis i) = b i :=
  Inclusion.apply_smul_sobolevBasis ι b hb i

/-- The squared L² image norm is the sum of the squared divided coordinates (`eq:norm1`). -/
theorem inclusion_norm_sq (ι : Inclusion) (f : H) :
    Summable (fun i : ℕ × ℕ => (f i / hermiteWeight i) ^ 2) ∧
    ‖ι.val f‖ ^ 2 = ∑' i : ℕ × ℕ, (f i / hermiteWeight i) ^ 2 :=
  Inclusion.norm_sq ι f

/-- The L² images have the weighted coefficient inner product (`eq:norm1`). -/
theorem inclusion_inner (ι : Inclusion) (f g : H) :
    inner ℝ (ι.val f) (ι.val g) = ∑' i : ℕ × ℕ, f i * g i / hermiteWeight i ^ 2 :=
  Inclusion.inner ι f g

end HermiteSobolev
