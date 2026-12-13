module
public import GaussianAnalysis.MultipleIntegral.Defs
import GaussianAnalysis.MultipleIntegral.Uniqueness

/-!
# Permutation invariance of multiple Wiener integrals

Coordinate permutations act isometrically on product L² spaces and leave off-diagonal multiple
Wiener integrals unchanged, as used in `lem:cov`.
-/

public section
namespace GaussianAnalysis
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- Preimage of a rectangle under a coordinate permutation. -/
private theorem preimage_comp_perm_univ_pi {T : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (A : Fin k → Set T) :
    (fun q : Fin k → T => q ∘ σ) ⁻¹' Set.univ.pi A = Set.univ.pi (fun j => A (σ.symm j)) := by
  ext q
  simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
  constructor
  · intro h j
    simpa using h (σ.symm j)
  · intro h i
    simpa using h (σ i)

/-- Coordinate permutations preserve a power of a σ-finite measure. -/
private theorem measurePreserving_comp_perm {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [SigmaFinite μ] {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun q : Fin k → T => q ∘ σ) (Measure.pi fun _ : Fin k => μ)
      (Measure.pi fun _ : Fin k => μ) := by
  have hm : Measurable (fun q : Fin k → T => q ∘ σ) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), preimage_comp_perm_univ_pi,
    Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => μ (s i))

/-- Coordinate permutations act isometrically on product L² spaces and leave off-diagonal
multiple Wiener integrals unchanged, as used in `lem:cov`. Source: `lem:cov`. -/
theorem exists_offDiagonalMultipleWienerIntegral_permutation {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I) (σ : Equiv.Perm (Fin k)) :
    ∃ U : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →ₗᵢ[ℝ]
        Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)),
      (∀ g, (U g : (Fin k → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
        fun q => (g : (Fin k → T) → ℝ) (q ∘ σ)) ∧
      I.comp U.toContinuousLinearMap = I := by
  have hmp := measurePreserving_comp_perm μ σ
  refine ⟨Lp.compMeasurePreservingₗᵢ ℝ _ hmp, fun g => Lp.coeFn_compMeasurePreserving g hmp, ?_⟩
  refine isOffDiagonalMultipleWienerIntegral_unique μ hμ P W k _ I ?_ hI
  intro A hA hAf hAp hd
  have hB : ∀ j, MeasurableSet (A (σ.symm j)) := fun j => hA (σ.symm j)
  have hBf : ∀ j, μ (A (σ.symm j)) ≠ ∞ := fun j => hAf (σ.symm j)
  have hBp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi fun j => A (σ.symm j)) ≠ ∞ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun j _ => hBf j
  have hBd : Pairwise (Function.onFun Disjoint fun j => A (σ.symm j)) :=
    fun i j hij => hd (σ.symm.injective.ne hij)
  have hU : Lp.compMeasurePreservingₗᵢ ℝ _ hmp
      (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) =
      indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ) := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ hmp).trans ?_
    refine (hmp.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn).trans ?_
    refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
    refine Eventually.of_forall fun q => ?_
    simp only [Function.comp_apply]
    rw [← preimage_comp_perm_univ_pi σ A]
    rfl
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hU]
  filter_upwards [hI _ hB hBf hBp hBd] with ω hω
  rw [hω]
  exact Equiv.prod_comp σ.symm (fun i => W (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) ω)

end GaussianAnalysis
end
