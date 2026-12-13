module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The classes of a white noise form an isonormal isometry

Interface of helper item H1a (Run 033 reconciliation, bridge 2; Run 035 plan revision 2.1,
§2.3). For a white noise `W`, the map `f ↦ [W f]` into `L²(ℙ)` is a linear isometry
`L²(ℝ²) → L²(ℙ)` whose values have mean zero and whose representatives form a Gaussian process,
and these representatives are a modification of `W`. Run 009's predicate `IsIsonormalL2` is
written out inline: this item adds no definition.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

/-- H1a: the `L²(ℙ)` classes of a white noise form an isonormal linear isometry
`L²(ℝ²) → L²(ℙ)`: each value is integrable with mean zero, the representatives are a Gaussian
process, and they are a modification of `W`. -/
theorem exists_isonormal_linearIsometry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) :
    ∃ Φ : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ] Lp ℝ 2 P,
      (∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        Integrable (Φ f : Ω → ℝ) P ∧ ∫ ω, (Φ f : Ω → ℝ) ω ∂P = 0) ∧
      IsGaussianProcess (fun f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) => (Φ f : Ω → ℝ)) P ∧
      ∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), (Φ f : Ω → ℝ) =ᵐ[P] W f := by
  obtain ⟨_hmeas, hG, hmean, hlin, hcov⟩ := hW
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hmem : ∀ f, MemLp (W f) 2 P := fun f => (hG.hasGaussianLaw_eval f).memLp_two
  let L : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun f => (hmem f).toLp (W f)
      map_add' := by
        intro f g
        apply Lp.ext
        have h5 := hlin 1 1 f g
        filter_upwards [MemLp.coeFn_toLp (hmem (f + g)),
          Lp.coeFn_add ((hmem f).toLp (W f)) ((hmem g).toLp (W g)),
          MemLp.coeFn_toLp (hmem f), MemLp.coeFn_toLp (hmem g), h5] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        simpa using h5
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply]
        apply Lp.ext
        have h5 := hlin c 0 f f
        filter_upwards [MemLp.coeFn_toLp (hmem (c • f)),
          Lp.coeFn_smul c ((hmem f).toLp (W f)), MemLp.coeFn_toLp (hmem f), h5]
          with ω h1 h2 h3 h5
        rw [h1, h2, Pi.smul_apply, h3]
        simpa using h5 }
  have hL : ∀ f, (L f : Ω → ℝ) =ᵐ[P] W f := fun f => MemLp.coeFn_toLp (hmem f)
  have hinner : ∀ f g, inner ℝ (L f) (L g) = inner ℝ f g := by
    intro f g
    rw [L2.inner_def, ← (hcov f g).2]
    apply integral_congr_ae
    filter_upwards [hL f, hL g] with ω h1 h2
    simp [h1, h2, mul_comm]
  let Φ : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ] Lp ℝ 2 P :=
    { L with
      norm_map' := by
        intro f
        have h := hinner f f
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h }
  refine ⟨Φ, fun f => ⟨(Lp.memLp (Φ f)).integrable one_le_two, ?_⟩,
    hG.congr fun f => (hL f).symm, hL⟩
  rw [← (hmean f).2]
  exact integral_congr_ae (hL f)


end GreensCDRP

end
