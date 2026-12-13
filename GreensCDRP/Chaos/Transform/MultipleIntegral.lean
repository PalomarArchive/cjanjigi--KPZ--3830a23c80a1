module

public import GreensCDRP.Chaos.Transform.Plane
public import GaussianAnalysis.Transform.Permutation
import GreensCDRP.GaussianAdapters.PlaneSplitting

/-! # Multiple Wiener integral transport for `lem:cov` -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal

/-- One term of a transported chaos series in `lem:cov`, at the supplied representatives. -/
theorem transport_term {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))) →L[ℝ] Lp ℝ 2 P)
    (hI : GaussianAnalysis.IsOffDiagonalMultipleWienerIntegral volume P W k I)
    (F : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (c : ℝ≥0∞) (hF : (volume : Measure (ℝ × ℝ)).map F = c • volume)
    (w b b' : ℝ) (σ : Equiv.Perm (Fin k))
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))) →ₗᵢ[ℝ]
      Lp ℝ 2 (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))))
    (hU : ∀ G, (U G : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[Measure.pi fun _ : Fin k => volume]
      fun q => w ^ k * (G : (Fin k → ℝ × ℝ) → ℝ) (fun i => F (q i)))
    (h h' : (Fin k → ℝ × ℝ) → ℝ)
    (g g' : Lp ℝ 2 (Measure.pi fun _ : Fin k => (volume : Measure (ℝ × ℝ))))
    (hg : (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[Measure.pi fun _ : Fin k => volume] h)
    (hg' : (g' : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[Measure.pi fun _ : Fin k => volume] h')
    (hker : ∀ q, b' ^ k * (w ^ k * h' (fun i => F (q i))) = b ^ k * h (q ∘ σ)) :
    b' ^ k • I (U g') = b ^ k • I g := by
  -- Use permutation invariance of the multiple Wiener integral.
  obtain ⟨Uσ, hUσ, hIσ⟩ := GaussianAnalysis.exists_offDiagonalMultipleWienerIntegral_permutation
    volume GaussianAdapters.volume_plane_splits P W k I hI σ
  have hmp := plane_coordinatePermutation_measurePreserving k σ
  have hq := quasiMeasurePreserving_plane_pi F c hF k
  -- Compare the same representatives after the plane map and permutation.
  have key : b' ^ k • U g' = b ^ k • Uσ g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (b' ^ k) (U g'), Lp.coeFn_smul (b ^ k) (Uσ g), hU g',
      hq.ae_eq_comp hg', hUσ g, hmp.quasiMeasurePreserving.ae_eq_comp hg]
      with q h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply] at h4 h6
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h3, h5, h4, h6]
    exact hker q
  -- Apply linearity to the representative identity.
  have hIg : I (Uσ g) = I g := by
    simpa using congrArg (fun J : Lp ℝ 2 (Measure.pi fun _ : Fin k =>
      (volume : Measure (ℝ × ℝ))) →L[ℝ] Lp ℝ 2 P => J g) hIσ
  rw [← map_smul, key, map_smul, hIg]

end GreensCDRP

end
