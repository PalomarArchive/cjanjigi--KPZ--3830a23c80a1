module

public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
public import HermiteSobolev.Frozen.Hermite.Oscillator
public import HermiteSobolev.Hermite.Parseval
public import HermiteSobolev.Hermite.Coefficients

/-! The continuous weighted Schwartz coefficient embedding (`eq:norm1`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

private def timeDerivCLM : Schwartz →L[ℝ] Schwartz :=
  (SchwartzMap.evalCLM ℝ Plane ℝ (1, 0)).comp (SchwartzMap.fderivCLM ℝ Plane ℝ)

private def spaceDerivCLM : Schwartz →L[ℝ] Schwartz :=
  (SchwartzMap.evalCLM ℝ Plane ℝ (0, 1)).comp (SchwartzMap.fderivCLM ℝ Plane ℝ)

private def oscillatorCLM : Schwartz →L[ℝ] Schwartz :=
  -(timeDerivCLM.comp timeDerivCLM) - spaceDerivCLM.comp spaceDerivCLM +
    SchwartzMap.smulLeftCLM ℝ (fun z : Plane => z.1 ^ 2 + z.2 ^ 2)

private theorem oscillatorCLM_apply (f : Schwartz) : oscillatorCLM f = oscillator f :=
  rfl

/-- The weighted coefficient embedding is continuous and unique (`eq:norm1`). -/
theorem SchwartzEmbedding.exists_unique :
    ∃! J : Schwartz →L[ℝ] H, IsSchwartzEmbedding J := by
  -- Realize the weighted coefficients through H² and the plane Hermite basis.
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  let J : Schwartz →L[ℝ] H := b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℝ ℝ 2 volume).comp (oscillatorCLM.comp oscillatorCLM))
  have hJ : IsSchwartzEmbedding J := by
    intro f i
    have hc := (oscillator_iterate_parseval b hb f 2).1 i
    refine ⟨hc.2.1, ?_⟩
    change b.repr ((oscillatorCLM (oscillatorCLM f)).toLp 2 volume) i = _
    rw [oscillatorCLM_apply, oscillatorCLM_apply, (schwartz_hermite_repr_eq_integral b hb _ i).2]
    have hiterate : (oscillator^[2]) f = oscillator (oscillator f) := rfl
    rw [← hiterate, hc.2.2]
    unfold hermiteWeight
    ring
  -- Every admissible map has these same coordinates.
  refine ⟨J, hJ, ?_⟩
  intro K hK
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext i
  exact (hK f i).2.trans (hJ f i).2.symm

/-- The approved final characterization (`eq:norm1`). -/
theorem exists_unique_schwartz_embedding_provider :
    ∃! J : Schwartz →L[ℝ] H, IsSchwartzEmbedding J := by
  exact SchwartzEmbedding.exists_unique

end HermiteSobolev
