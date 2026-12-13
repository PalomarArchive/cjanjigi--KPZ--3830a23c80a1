module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
import GaussianAnalysis.Law.Isonormal
import GaussianAnalysis.Law.L2Limit
import GaussianAnalysis.MultipleIntegral.OffDiagonalDensity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Run 080 intake: ga_L1b

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Law.MultipleIntegral`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-L), with its import moved to GaussianAnalysis.Law.Isonormal (audit fix); calibration written in the audit
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- Canonical finite white-noise laws, over any finite index type. -/
private theorem isWhiteNoise_joint_identDistrib_fintype {T Ω Ω' : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure T} {P : Measure Ω} {P' : Measure Ω'}
    {W : Lp ℝ 2 μ → Ω → ℝ} {W' : Lp ℝ 2 μ → Ω' → ℝ}
    (hW : IsWhiteNoise μ P W) (hW' : IsWhiteNoise μ P' W')
    {ι : Type} [Fintype ι] (e : ι → Lp ℝ 2 μ) :
    IdentDistrib (fun ω i => W (e i) ω) (fun ω i => W' (e i) ω) P P' := by
  have h := isIsonormalProcess_joint_identDistrib P P' W W' hW hW' _
    (e ∘ (Fintype.equivFin ι).symm)
  have hu : Measurable fun (x : Fin (Fintype.card ι) → ℝ) (i : ι) =>
      x (Fintype.equivFin ι i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  convert h.comp hu using 1 <;> funext ω i <;> simp

/-- An element of the span of the off-diagonal indicators has, under both families, the same
measurable function of finitely many noise values as its integral. -/
private theorem exists_rep_of_mem_span {T Ω Ω' : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure T} {P : Measure Ω} {P' : Measure Ω'}
    {W : Lp ℝ 2 μ → Ω → ℝ} {W' : Lp ℝ 2 μ → Ω' → ℝ} {k : ℕ}
    {I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P}
    {I' : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P'}
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hI' : IsOffDiagonalMultipleWienerIntegral μ P' W' k I')
    {h : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))}
    (hh : h ∈ Submodule.span ℝ
      {g : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) |
        ∃ (A : Fin k → Set T) (hA : ∀ i, MeasurableSet (A i))
          (_ : ∀ i, μ (A i) ≠ ∞)
          (hAp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi A) ≠ ∞),
          Pairwise (Function.onFun Disjoint A) ∧
          g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)}) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → Lp ℝ 2 μ) (Φ : (ι → ℝ) → ℝ), Measurable Φ ∧
      (I h : Ω → ℝ) =ᵐ[P] (fun ω => Φ (fun i => W (e i) ω)) ∧
      (I' h : Ω' → ℝ) =ᵐ[P'] (fun ω => Φ (fun i => W' (e i) ω)) := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, hAf, hAp, hd, rfl⟩ := hx
    exact ⟨Fin k, inferInstance, fun i => indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ),
      fun z => ∏ i, z i, Finset.measurable_prod _ fun i _ => measurable_pi_apply i,
      hI A hA hAf hAp hd, hI' A hA hAf hAp hd⟩
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, fun _ => 0, measurable_const, ?_, ?_⟩
    · rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    · rw [map_zero]
      exact Lp.coeFn_zero _ _ _
  | add x y _ _ hx hy =>
    obtain ⟨ι₁, _, e₁, Φ₁, hΦ₁, h₁, h₁'⟩ := hx
    obtain ⟨ι₂, _, e₂, Φ₂, hΦ₂, h₂, h₂'⟩ := hy
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim e₁ e₂,
      fun z => Φ₁ (fun i => z (Sum.inl i)) + Φ₂ (fun i => z (Sum.inr i)), ?_, ?_, ?_⟩
    · exact (hΦ₁.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)).add
        (hΦ₂.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _))
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (I x) (I y), h₁, h₂] with ω hs ha hb
      rw [hs, Pi.add_apply, ha, hb]
      rfl
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (I' x) (I' y), h₁', h₂'] with ω hs ha hb
      rw [hs, Pi.add_apply, ha, hb]
      rfl
  | smul a x _ hx =>
    obtain ⟨ι, _, e, Φ, hΦ, h₁, h₁'⟩ := hx
    refine ⟨ι, inferInstance, e, fun z => a * Φ z, hΦ.const_mul a, ?_, ?_⟩
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul a (I x), h₁] with ω hs ha
      rw [hs, Pi.smul_apply, smul_eq_mul, ha]
    · rw [map_smul]
      filter_upwards [Lp.coeFn_smul a (I' x), h₁'] with ω hs ha
      rw [hs, Pi.smul_apply, smul_eq_mul, ha]

/-- The joint law of a finite vector of integrals of elements of the spans. -/
private theorem identDistrib_of_mem_span {T Ω Ω' : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure T} {P : Measure Ω} {P' : Measure Ω'}
    {W : Lp ℝ 2 μ → Ω → ℝ} {W' : Lp ℝ 2 μ → Ω' → ℝ}
    {I : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P}
    {I' : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P'}
    (hW : IsWhiteNoise μ P W) (hW' : IsWhiteNoise μ P' W')
    {n : ℕ} {κ : Fin n → ℕ}
    (hI : ∀ j, IsOffDiagonalMultipleWienerIntegral μ P W (κ j) (I (κ j)))
    (hI' : ∀ j, IsOffDiagonalMultipleWienerIntegral μ P' W' (κ j) (I' (κ j)))
    (h : (j : Fin n) → Lp ℝ 2 (Measure.pi (fun _ : Fin (κ j) => μ)))
    (hh : ∀ j, h j ∈ Submodule.span ℝ
      {g : Lp ℝ 2 (Measure.pi (fun _ : Fin (κ j) => μ)) |
        ∃ (A : Fin (κ j) → Set T) (hA : ∀ i, MeasurableSet (A i))
          (_ : ∀ i, μ (A i) ≠ ∞)
          (hAp : (Measure.pi (fun _ : Fin (κ j) => μ)) (Set.univ.pi A) ≠ ∞),
          Pairwise (Function.onFun Disjoint A) ∧
          g = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)}) :
    IdentDistrib (fun ω j => (I (κ j) (h j) : Ω → ℝ) ω)
      (fun ω j => (I' (κ j) (h j) : Ω' → ℝ) ω) P P' := by
  choose ι hfin e Φ hΦ h₁ h₁' using fun j => exists_rep_of_mem_span (hI j) (hI' j) (hh j)
  let e' : (Σ j, ι j) → Lp ℝ 2 μ := fun p => e p.1 p.2
  let Ψ : ((Σ j, ι j) → ℝ) → (Fin n → ℝ) := fun z j => Φ j (fun l => z ⟨j, l⟩)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun j =>
    (hΦ j).comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)
  have hA : (fun ω j => (I (κ j) (h j) : Ω → ℝ) ω) =ᵐ[P]
      Ψ ∘ (fun ω p => W (e' p) ω) := by
    filter_upwards [eventually_all.2 h₁] with ω hω
    funext j
    exact hω j
  have hA' : (fun ω j => (I' (κ j) (h j) : Ω' → ℝ) ω) =ᵐ[P']
      Ψ ∘ (fun ω p => W' (e' p) ω) := by
    filter_upwards [eventually_all.2 h₁'] with ω hω
    funext j
    exact hω j
  have hm : AEMeasurable (fun ω j => (I (κ j) (h j) : Ω → ℝ) ω) P :=
    AEMeasurable.of_eval fun j => (Lp.aestronglyMeasurable _).aemeasurable
  have hm' : AEMeasurable (fun ω j => (I' (κ j) (h j) : Ω' → ℝ) ω) P' :=
    AEMeasurable.of_eval fun j => (Lp.aestronglyMeasurable _).aemeasurable
  exact ((IdentDistrib.of_ae_eq hm hA).trans
    ((isWhiteNoise_joint_identDistrib_fintype hW hW' e').comp hΨ)).trans
    (IdentDistrib.of_ae_eq hm' hA').symm

theorem offDiagonalMultipleWienerIntegral_joint_identDistrib {T Ω Ω' : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (P' : Measure Ω')
    (W : Lp ℝ 2 μ → Ω → ℝ) (W' : Lp ℝ 2 μ → Ω' → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (I' : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P')
    (hW : IsWhiteNoise μ P W) (hW' : IsWhiteNoise μ P' W')
    (n : ℕ) (κ : Fin n → ℕ)
    (g : (j : Fin n) → Lp ℝ 2 (Measure.pi (fun _ : Fin (κ j) => μ)))
    (hI : ∀ j, IsOffDiagonalMultipleWienerIntegral μ P W (κ j) (I (κ j)))
    (hI' : ∀ j, IsOffDiagonalMultipleWienerIntegral μ P' W' (κ j) (I' (κ j))) :
    IdentDistrib (fun ω j => (I (κ j) (g j) : Ω → ℝ) ω)
      (fun ω j => (I' (κ j) (g j) : Ω' → ℝ) ω) P P' := by
  have := hW.2.1.isProbabilityMeasure
  have := hW'.2.1.isProbabilityMeasure
  choose x hx hxt using fun j =>
    mem_closure_iff_seq_limit.1 (dense_span_offDiagonal_indicator μ hμ (κ j) (g j))
  exact identDistrib_of_tendsto_L2 P P' n (fun m j => I (κ j) (x j m))
    (fun m j => I' (κ j) (x j m)) (fun j => I (κ j) (g j)) (fun j => I' (κ j) (g j))
    (fun j => ((I (κ j)).continuous.tendsto _).comp (hxt j))
    (fun j => ((I' (κ j)).continuous.tendsto _).comp (hxt j))
    (fun m => identDistrib_of_mem_span hW hW' hI hI' (fun j => x j m) (fun j => hx j m))

end GaussianAnalysis
end
