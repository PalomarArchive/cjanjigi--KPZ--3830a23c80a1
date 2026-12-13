module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import Mathlib.Probability.IdentDistrib

import GaussianAnalysis.Law.MultipleIntegral
import GaussianAnalysis.Law.L2Limit
import GreensCDRP.GaussianAdapters.PlaneSplitting
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Run 087 intake: law_L2

Chaos series with the same deterministic kernels have the same joint law across white-noise realizations.

Origin: Run 083 (drafting), audited in Run 087 (group IL)
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

private theorem offDiagonalMultipleWienerIntegral_joint_identDistrib_fintype {T Ω Ω' : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (μ : Measure T) [SigmaFinite μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) (P' : Measure Ω')
    (W : Lp ℝ 2 μ → Ω → ℝ) (W' : Lp ℝ 2 μ → Ω' → ℝ)
    (I : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (I' : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P')
    (hW : GaussianAnalysis.IsWhiteNoise μ P W) (hW' : GaussianAnalysis.IsWhiteNoise μ P' W')
    {ι : Type*} [Fintype ι] (κ : ι → ℕ)
    (g : (j : ι) → Lp ℝ 2 (Measure.pi (fun _ : Fin (κ j) => μ)))
    (hI : ∀ j, GaussianAnalysis.IsOffDiagonalMultipleWienerIntegral μ P W (κ j) (I (κ j)))
    (hI' : ∀ j, GaussianAnalysis.IsOffDiagonalMultipleWienerIntegral μ P' W' (κ j) (I' (κ j))) :
    IdentDistrib (fun ω j => (I (κ j) (g j) : Ω → ℝ) ω)
      (fun ω j => (I' (κ j) (g j) : Ω' → ℝ) ω) P P' := by
  have h := GaussianAnalysis.offDiagonalMultipleWienerIntegral_joint_identDistrib μ hμ P P'
    W W' I I' hW hW' _ (κ ∘ (Fintype.equivFin ι).symm)
    (fun j => g ((Fintype.equivFin ι).symm j)) (fun _ => hI _) (fun _ => hI' _)
  have hu : Measurable fun (x : Fin (Fintype.card ι) → ℝ) (i : ι) =>
      x (Fintype.equivFin ι i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have key : ∀ a b : ι, a = b →
      (fun ω => (I (κ a) (g a) : Ω → ℝ) ω) = (fun ω => (I (κ b) (g b) : Ω → ℝ) ω) ∧
      (fun ω => (I' (κ a) (g a) : Ω' → ℝ) ω) = (fun ω => (I' (κ b) (g b) : Ω' → ℝ) ω) := by
    rintro a b rfl
    exact ⟨rfl, rfl⟩
  convert h.comp hu using 1 <;> funext ω i
  · exact congrFun (key _ _ (Equiv.symm_apply_apply _ i)).1.symm ω
  · exact congrFun (key _ _ (Equiv.symm_apply_apply _ i)).2.symm ω

private theorem partialSum_ae_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (n : ℕ)
    (β : Fin n → ℝ) (g : Fin n → (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (I₀ : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P₀)) (N : ℕ) :
    (fun ω j => ((∑ k ∈ Finset.Icc 1 N, β j ^ k • I₀ k (g j k) : Lp ℝ 2 P₀) : Ω₀ → ℝ) ω)
      =ᵐ[P₀] (fun z j => ∑ k : Finset.Icc 1 N, β j ^ k.1 * z (j, k)) ∘
        (fun ω (p : Fin n × Finset.Icc 1 N) => (I₀ p.2.1 (g p.1 p.2.1) : Ω₀ → ℝ) ω) := by
  have h : ∀ j, ∀ᵐ ω ∂P₀,
      ((∑ k ∈ Finset.Icc 1 N, β j ^ k • I₀ k (g j k) : Lp ℝ 2 P₀) : Ω₀ → ℝ) ω =
        ∑ k ∈ Finset.Icc 1 N, β j ^ k * (I₀ k (g j k) : Ω₀ → ℝ) ω := by
    intro j
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Icc 1 N) (fun k => β j ^ k • I₀ k (g j k)),
      ae_all_iff.2 fun k : ℕ => Lp.coeFn_smul (β j ^ k) (I₀ k (g j k))] with ω h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => h2 k
  filter_upwards [eventually_all.2 h] with ω hω
  funext j
  rw [hω j]
  exact (Finset.sum_coe_sort (Finset.Icc 1 N)
    (fun k => β j ^ k * (I₀ k (g j k) : Ω₀ → ℝ) ω)).symm

theorem chaosSeriesSum_joint_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (W' : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω' → ℝ)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (I' : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P'))
    (n : ℕ) (β : Fin n → ℝ)
    (f : Fin n → (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ)
    (V : Fin n → Lp ℝ 2 P) (V' : Fin n → Lp ℝ 2 P')
    (hW : IsWhiteNoise P W) (hW' : IsWhiteNoise P' W')
    (hI : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P W k (I k))
    (hI' : ∀ k, 1 ≤ k → IsMultipleWienerIntegral P' W' k (I' k))
    (hV : ∀ j, HasChaosSeriesSum P I (β j) (f j) (V j))
    (hV' : ∀ j, HasChaosSeriesSum P' I' (β j) (f j) (V' j)) :
    IdentDistrib (fun ω j => 1 + (V j : Ω → ℝ) ω)
      (fun ω j => 1 + (V' j : Ω' → ℝ) ω) P P' := by
  have := hW.2.1.isProbabilityMeasure
  have := hW'.2.1.isProbabilityMeasure
  choose g hg hgt using hV
  choose g' hg' hg't using hV'
  have hgg : ∀ j k, 1 ≤ k → g' j k = g j k := fun j k hk =>
    Lp.ext ((hg' j k hk).trans (hg j k hk).symm)
  have hXY : ∀ N : ℕ, IdentDistrib
      (fun ω j => ((∑ k ∈ Finset.Icc 1 N, β j ^ k • I k (g j k) : Lp ℝ 2 P) : Ω → ℝ) ω)
      (fun ω j => ((∑ k ∈ Finset.Icc 1 N, β j ^ k • I' k (g' j k) : Lp ℝ 2 P') : Ω' → ℝ) ω)
      P P' := by
    intro N
    have hsum : ∀ j, (∑ k ∈ Finset.Icc 1 N, β j ^ k • I' k (g' j k)) =
        ∑ k ∈ Finset.Icc 1 N, β j ^ k • I' k (g j k) := fun j =>
      Finset.sum_congr rfl fun k hk => by rw [hgg j k (Finset.mem_Icc.1 hk).1]
    simp only [hsum]
    have hZ := offDiagonalMultipleWienerIntegral_joint_identDistrib_fintype volume GaussianAdapters.volume_plane_splits P P' W W' I I' hW hW'
      (ι := Fin n × Finset.Icc 1 N) (fun p => p.2.1) (fun p => g p.1 p.2.1)
      (fun p => hI _ (Finset.mem_Icc.1 p.2.2).1) (fun p => hI' _ (Finset.mem_Icc.1 p.2.2).1)
    have hΨ : Measurable (fun (z : Fin n × Finset.Icc 1 N → ℝ) (j : Fin n) =>
        ∑ k : Finset.Icc 1 N, β j ^ k.1 * z (j, k)) :=
      measurable_pi_iff.2 fun j =>
        Finset.measurable_sum _ fun k _ => (measurable_pi_apply _).const_mul _
    have hm : AEMeasurable
        (fun ω j => ((∑ k ∈ Finset.Icc 1 N, β j ^ k • I k (g j k) : Lp ℝ 2 P) : Ω → ℝ) ω) P :=
      AEMeasurable.of_eval fun j => (Lp.aestronglyMeasurable _).aemeasurable
    have hm' : AEMeasurable
        (fun ω j => ((∑ k ∈ Finset.Icc 1 N, β j ^ k • I' k (g j k) : Lp ℝ 2 P') : Ω' → ℝ) ω)
        P' :=
      AEMeasurable.of_eval fun j => (Lp.aestronglyMeasurable _).aemeasurable
    exact ((IdentDistrib.of_ae_eq hm (partialSum_ae_eq P n β g I N)).trans
      (hZ.comp hΨ)).trans (IdentDistrib.of_ae_eq hm' (partialSum_ae_eq P' n β g I' N)).symm
  have hlim := GaussianAnalysis.identDistrib_of_tendsto_L2 P P' n _ _ V V' hgt hg't hXY
  exact hlim.comp (u := fun x j => 1 + x j)
    (measurable_pi_iff.2 fun j => measurable_const.add (measurable_pi_apply j))

end GreensCDRP

end

