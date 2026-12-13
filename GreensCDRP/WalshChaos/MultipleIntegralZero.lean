module

public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral

/-!
# The common order-zero multiple-integral witness

The convention in `eq:SHEchaos` is obtained directly from the defining property of
the multiple Wiener integral on the empty product. No noise-law assumption is needed.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- The order-zero convention in `eq:SHEchaos`: one fixed class equal to `1` a.e.
works for every constant kernel. No probability or white-noise hypothesis is required. -/
theorem exists_multipleWienerIntegral_zero_eq_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I0 : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI0 : IsMultipleWienerIntegral P W 0 I0) :
    ∃ one : Lp ℝ 2 P, (one : Ω → ℝ) =ᵐ[P] (fun _ => (1 : ℝ)) ∧
      ∀ (F : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ))) (c : ℝ),
        (F : (Fin 0 → ℝ × ℝ) → ℝ) =ᵐ[volume] (fun _ => c) → I0 F = c • one := by
  -- The empty product is the whole one-point kernel space.
  have hA : ∀ i : Fin 0, MeasurableSet ((fun _ => (∅ : Set (ℝ × ℝ))) i) := fun i => i.elim0
  have hAf : ∀ i : Fin 0, (volume : Measure (ℝ × ℝ)) ((fun _ => (∅ : Set (ℝ × ℝ))) i) ≠ ⊤ :=
    fun i => i.elim0
  have hAp : (volume : Measure (Fin 0 → ℝ × ℝ)) (Set.univ.pi fun _ => (∅ : Set (ℝ × ℝ))) ≠ ⊤ := by
    rw [volume_pi_pi]
    simp
  have hpi : (Set.univ.pi fun _ : Fin 0 => (∅ : Set (ℝ × ℝ))) = Set.univ := by
    ext p
    simp
  -- Choose the image of its indicator once, before the constant kernel.
  refine ⟨I0 (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)), ?_, ?_⟩
  · filter_upwards [hI0 (fun _ => ∅) hA hAf hAp (fun i => i.elim0)] with ω hω
    rw [hω]
    simp
  · -- Linearity identifies every constant kernel with a multiple of that indicator.
    intro F c hF
    have hFc : F = c • indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ) := by
      refine Lp.ext ?_
      filter_upwards [hF, Lp.coeFn_smul c (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp
        (1 : ℝ)), indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ_pi hA) (hμs := hAp)
        (c := (1 : ℝ))] with p h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, hpi]
      simp
    rw [hFc, map_smul]

end GreensCDRP

end
