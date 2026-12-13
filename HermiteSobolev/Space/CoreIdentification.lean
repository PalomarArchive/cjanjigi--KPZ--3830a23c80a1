module

public import HermiteSobolev.Space.Inclusion

/-! Injectivity and density identify the Schwartz core (`eq:norm1`, `sec:WNsetting`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

private theorem weight_ne_zero (i : ℕ × ℕ) : hermiteWeight i ≠ 0 := by
  unfold hermiteWeight
  positivity

/-- Completeness and continuity make the Schwartz coefficient map injective (`eq:norm1`). -/
theorem SchwartzEmbedding.injective (J : SchwartzEmbedding) :
    Function.Injective J.val := by
  intro f g hfg
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  -- Equality of weighted coefficients gives equality in L² by completeness.
  have hL : f.toLp 2 volume = g.toLp 2 volume := by
    apply b.repr.injective
    apply Subtype.ext
    funext i
    have hc := congrArg (fun v : H => v i) hfg
    rw [(J.property f i).2, (J.property g i).2] at hc
    rw [(schwartz_hermite_repr_eq_integral b hb f i).2, (schwartz_hermite_repr_eq_integral b hb g i).2]
    exact mul_left_cancel₀ (weight_ne_zero i) hc
  -- Continuous representatives agreeing almost everywhere agree everywhere.
  exact SchwartzMap.injective_toLp 2 volume hL

/-- Finite Hermite synthesis is dense in the weighted coefficient space (`eq:norm1`). -/
theorem SchwartzEmbedding.denseRange (J : SchwartzEmbedding) : DenseRange J.val := by
  classical
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  -- Each coordinate vector is the image of a scaled Schwartz Hermite function.
  have hs : Submodule.span ℝ (Set.range sobolevBasis) ≤
      LinearMap.range J.val.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨e, he, _⟩ := Hermite.exists_unique_plane_schwartz i
    have heL : e.toLp 2 volume = b i := by
      apply Lp.ext
      filter_upwards [e.coeFn_toLp 2 volume, hb i] with z hz hbi
      exact hz.trans ((he z).trans hbi.symm)
    have hJe : J.val e = hermiteWeight i • sobolevBasis i := by
      apply Subtype.ext
      funext j
      rw [(J.property e j).2, ← (schwartz_hermite_repr_eq_integral b hb e j).2, heL, b.repr_self]
      have hs := sobolevBasis.repr_self i
      change sobolevBasis i = lp.single 2 i (1 : ℝ) at hs
      rw [hs]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
      split_ifs with hij
      · subst j; rfl
      · simp only [mul_zero]
    refine ⟨(hermiteWeight i)⁻¹ • e, ?_⟩
    change J.val ((hermiteWeight i)⁻¹ • e) = sobolevBasis i
    rw [map_smul, hJe, smul_smul, inv_mul_cancel₀ (weight_ne_zero i), one_smul]
  -- The finite coordinate span is dense in ℓ².
  have hd := Submodule.topologicalClosure_mono hs
  rw [sobolevBasis.dense_span] at hd
  have ht : (LinearMap.range J.val.toLinearMap).topologicalClosure = ⊤ := top_unique hd
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun s : Submodule ℝ H => (s : Set H)) ht

/-- Schwartz core identification (`eq:norm1`, `sec:WNsetting`). -/
theorem inclusion_schwartz_provider (ι : Inclusion) (J : SchwartzEmbedding) (f : Schwartz) :
    ι.val (J.val f) = f.toLp 2 volume :=
  Inclusion.apply_schwartzEmbedding ι J f

end HermiteSobolev
