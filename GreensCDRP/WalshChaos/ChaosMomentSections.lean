module

public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.MeasureTheory.L2Sections
public import GreensCDRP.Walsh.Defs

/-! # Section estimates for the chaos moment induction (`eq:SHEchaos`) -/

@[expose] public section

namespace GreensCDRP.ChaosMoment

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- An almost-everywhere identity on `α × ℝ²` holds on almost every section `a ↦ · (a, y)` (`eq:SHEchaos`). -/
theorem ae_section_of_ae_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {f g : α × (ℝ × ℝ) → ℝ} (h : f =ᵐ[μ.prod (volume : Measure (ℝ × ℝ))] g) :
    ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), (fun a => f (a, y)) =ᵐ[μ] fun a => g (a, y) := by
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
    (ν := μ)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with y hy
  exact hy

/-- Two classes in `L²(μ ⊗ dy)` whose sections agree almost everywhere for almost every `y` are
equal (`eq:SHEchaos`). -/
theorem eq_of_ae_section_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (Z Z' : Lp ℝ 2 (μ.prod (volume : Measure (ℝ × ℝ))))
    (h : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)),
      (fun a => (Z : α × (ℝ × ℝ) → ℝ) (a, y)) =ᵐ[μ] fun a => (Z' : α × (ℝ × ℝ) → ℝ) (a, y)) :
    Z = Z' := by
  refine Lp.ext ?_
  have hm : MeasurableSet {z : α × (ℝ × ℝ) |
      (Z : α × (ℝ × ℝ) → ℝ) z = (Z' : α × (ℝ × ℝ) → ℝ) z} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable Z).measurable
      (Lp.stronglyMeasurable Z').measurable
  rw [EventuallyEq, Measure.ae_prod_iff_ae_ae hm]
  exact (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (ℝ × ℝ)))
    (p := fun a y => (Z : α × (ℝ × ℝ) → ℝ) (a, y) = (Z' : α × (ℝ × ℝ) → ℝ) (a, y)) hm).2 h

/-- The time order at `Fin.snoc u y` gives the time order at `u` (`eq:SHEchaos`). -/
theorem strictMono_of_snoc {k : ℕ} (u : Fin k → ℝ × ℝ) (y : ℝ × ℝ)
    (h : StrictMono fun i => (Fin.snoc (α := fun _ => ℝ × ℝ) u y i).1) :
    StrictMono fun i => (u i).1 := by
  intro a b hab
  have h1 := h (Fin.castSucc_lt_castSucc_iff.2 hab)
  simp only [Fin.snoc_castSucc] at h1
  exact h1

/-- The `M, r` norm of a sectionwise integral, from a bound for `I_k` on time-ordered kernels (`eq:SHEchaos`). -/
theorem walshMNormSq_le_of_sections {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (Ik : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P) (r c : ℝ≥0∞)
    (hc : c ≠ ⊤)
    (hA : ∀ F : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      (∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)), ¬ StrictMono (fun i => (u i).1) → F u = 0) →
      eLpNorm (Ik F : Ω → ℝ) r P ^ 2 ≤ c * eLpNorm (F : (Fin k → ℝ × ℝ) → ℝ) 2 volume ^ 2)
    (F : Lp ℝ 2 (volume : Measure (Fin (k + 1) → ℝ × ℝ)))
    (hF : ∀ᵐ v ∂(volume : Measure (Fin (k + 1) → ℝ × ℝ)),
      ¬ StrictMono (fun i => (v i).1) → F v = 0)
    (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))
    (hX : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)), ∃ Fy : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)),
      ((Fy : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
        fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) ∧
      ((fun ω => (X : Ω × (ℝ × ℝ) → ℝ) (ω, y)) =ᵐ[P] (Ik Fy : Ω → ℝ))) :
    walshMNormSq P r X ≤ c * eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2 := by
  have hψ := measurePreserving_snoc k
  -- `‖F‖² = ∫ ‖F(Fin.snoc · y)‖² dy`.
  have hker : ∫⁻ y, eLpNorm (fun u => (F : (Fin (k + 1) → ℝ × ℝ) → ℝ)
      (Fin.snoc (α := fun _ => ℝ × ℝ) u y)) 2 (volume : Measure (Fin k → ℝ × ℝ)) ^ 2
        ∂(volume : Measure (ℝ × ℝ)) =
      eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume ^ 2 := by
    have h1 := lintegral_eLpNorm_section_sq (volume : Measure (Fin k → ℝ × ℝ))
      (volume : Measure (ℝ × ℝ)) (Lp.compMeasurePreserving _ hψ F)
    have h2 : eLpNorm ((Lp.compMeasurePreserving _ hψ F : Lp ℝ 2
        ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))) :
          (Fin k → ℝ × ℝ) × (ℝ × ℝ) → ℝ) 2
        ((volume : Measure (Fin k → ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) =
        eLpNorm (F : (Fin (k + 1) → ℝ × ℝ) → ℝ) 2 volume := by
      rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving F hψ)]
      exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) hψ
    rw [← h2, ← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_section_of_ae_eq _ (Lp.coeFn_compMeasurePreserving F hψ)] with y hy
    rw [eLpNorm_congr_ae hy]
    rfl
  rw [walshMNormSq_eq, ← hker, ← lintegral_const_mul' c _ hc]
  refine lintegral_mono_ae ?_
  filter_upwards [hX, ae_ae_snoc hF] with y hy hFy
  obtain ⟨Fy, h1, h2⟩ := hy
  have hFyo : ∀ᵐ u ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ StrictMono (fun i => (u i).1) → Fy u = 0 := by
    filter_upwards [h1, hFy] with u e1 e2 hnot
    rw [e1]
    exact e2 fun h => hnot (strictMono_of_snoc u y h)
  rw [eLpNorm_congr_ae h2, ← eLpNorm_congr_ae h1]
  exact hA Fy hFyo

end GreensCDRP.ChaosMoment

end
