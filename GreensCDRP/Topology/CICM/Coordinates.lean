module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.CICMTopology
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.Topology.CICM.Basic

/-! Run 028 r2 hint probe for Q18 (module U, formerly N): the reviewer's fprobe4 proofs of U1–U5
(N1–N5 there), against the r2 interfaces of A9 and H2. -/

public section

namespace GreensCDRP

open MeasureTheory Topology

theorem cicmTopology_le_induced_val :
    cicmTopology ≤ TopologicalSpace.induced (fun f : ↥cicm => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ)))
      inferInstance := by
  unfold cicmTopology
  exact inf_le_left.trans inf_le_left

theorem cicmTopology_le_induced_inv :
    cicmTopology ≤ TopologicalSpace.induced (fun f : ↥cicm =>
      (⟨fun x : ℝ => (f.1 x)⁻¹, f.2.1.inv₀ (fun x : ℝ => ne_of_gt (f.2.2.1 x))⟩ : C(ℝ, ℝ)))
      inferInstance := by
  unfold cicmTopology
  exact inf_le_left.trans inf_le_right

theorem cicmTopology_le_induced_gauss (a : {a : ℝ // 0 < a}) :
    cicmTopology ≤ TopologicalSpace.induced
      (fun f : ↥cicm => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x) inferInstance := by
  unfold cicmTopology
  exact inf_le_right.trans (iInf_le (fun a : {a : ℝ // 0 < a} => TopologicalSpace.induced
      (fun f : ↥cicm => ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x) inferInstance) a)

theorem cicmTopology_le_induced :
    cicmTopology ≤ TopologicalSpace.induced (fun g : ↥cicm =>
      ((⟨g.1, g.2.1⟩ : C(ℝ, ℝ)),
       (⟨fun x : ℝ => (g.1 x)⁻¹, g.2.1.inv₀ (fun x : ℝ => ne_of_gt (g.2.2.1 x))⟩ : C(ℝ, ℝ)),
       (fun m : ℕ => ∫ x, Real.exp (-((1 / (m + 1 : ℝ)) * x ^ 2)) * g.1 x))) inferInstance := by
  rw [← continuous_iff_le_induced]
  let _ : TopologicalSpace ↥cicm := cicmTopology
  exact Continuous.prodMk (continuous_iff_le_induced.2 cicmTopology_le_induced_val)
    (Continuous.prodMk (continuous_iff_le_induced.2 cicmTopology_le_induced_inv)
      (continuous_pi fun m => continuous_iff_le_induced.2
        (cicmTopology_le_induced_gauss ⟨1 / (m + 1 : ℝ), by positivity⟩)))


theorem continuous_cicmDistance_induced (f : ↥cicm) :
    Continuous[TopologicalSpace.induced (fun g : ↥cicm =>
      ((⟨g.1, g.2.1⟩ : C(ℝ, ℝ)),
       (⟨fun x : ℝ => (g.1 x)⁻¹, g.2.1.inv₀ (fun x : ℝ => ne_of_gt (g.2.2.1 x))⟩ : C(ℝ, ℝ)),
       (fun m : ℕ => ∫ x, Real.exp (-((1 / (m + 1 : ℝ)) * x ^ 2)) * g.1 x))) inferInstance, _]
      fun g => cicmDistance f g := by
  let Ψ : ↥cicm → C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ) := fun g =>
      ((⟨g.1, g.2.1⟩ : C(ℝ, ℝ)),
       (⟨fun x : ℝ => (g.1 x)⁻¹, g.2.1.inv₀ (fun x : ℝ => ne_of_gt (g.2.2.1 x))⟩ : C(ℝ, ℝ)),
       (fun m : ℕ => ∫ x, Real.exp (-((1 / (m + 1 : ℝ)) * x ^ 2)) * g.1 x))
  let Fq : C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ) → ℝ := fun q =>
    (∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
      min 1 (sSup ((fun x : ℝ => |f.1 x - q.1 x| + |1 / f.1 x - q.2.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)))) +
    ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
      min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f.1 y) - q.2.2 m|
  have hFq : Continuous Fq := by
    refine (continuous_tsum_two_zpow_mul_min_one (fun m => ?_) (fun m q => ?_)).add
      (continuous_tsum_two_zpow_mul_min_one (fun m => ?_) (fun _ _ => abs_nonneg _))
    · refine IsCompact.continuous_sSup (f := fun (q : C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ)) (x : ℝ) =>
        |f.1 x - q.1 x| + |1 / f.1 x - q.2.1 x|) isCompact_Icc ?_
      have h1 : Continuous fun p : (C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ)) × ℝ => p.1.1 p.2 :=
        Continuous.eval (continuous_fst.comp continuous_fst) continuous_snd
      have h2 : Continuous fun p : (C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ)) × ℝ => p.1.2.1 p.2 :=
        Continuous.eval ((continuous_fst.comp continuous_snd).comp continuous_fst) continuous_snd
      have hf : Continuous fun p : (C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ)) × ℝ => f.1 p.2 :=
        f.2.1.comp continuous_snd
      have hg : Continuous fun p : (C(ℝ, ℝ) × C(ℝ, ℝ) × (ℕ → ℝ)) × ℝ => 1 / f.1 p.2 :=
        (continuous_cicm_one_div f).comp continuous_snd
      exact (hf.sub h1).abs.add (hg.sub h2).abs
    · exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; positivity)
    · exact (continuous_const.sub
        ((continuous_apply m).comp (continuous_snd.comp continuous_snd))).abs
  have hEq : (fun g : ↥cicm => cicmDistance f g) = Fq ∘ Ψ := by
    funext g
    simp only [cicmDistance, Fq, Ψ, Function.comp, ContinuousMap.coe_mk, one_div]
  rw [hEq]
  let _ : TopologicalSpace ↥cicm := TopologicalSpace.induced Ψ inferInstance
  exact hFq.comp (continuous_induced_dom (f := Ψ))

end GreensCDRP

end
