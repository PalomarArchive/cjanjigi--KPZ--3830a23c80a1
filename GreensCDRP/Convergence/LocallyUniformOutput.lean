module

public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-!
# Compact-uniform tests for solutions

Compactness upgrades convergence along moving spatial points to locally uniform convergence.
Gaussian integral convergence then gives convergence in the function topology (`thm:jcont:MC`,
`thm:jcont:CC`).
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology

/-- Convergence along every subsequence of moving points gives uniform convergence on compact sets,
as used in `thm:jcont:MC`. -/
theorem tendstoUniformlyOn_of_tendsto_along_subseq {E : Type*} [MetricSpace E]
    {fn : ℕ → E → ℝ} {f : E → ℝ} (hf : Continuous f) {K : Set E}
    (hK : IsCompact K)
    (h : ∀ (u : ℕ → ℕ), Tendsto u atTop atTop → ∀ (xn : ℕ → E) (x : E),
      Tendsto xn atTop (𝓝 x) → Tendsto (fun n => fn (u n) (xn n)) atTop (𝓝 (f x))) :
    TendstoUniformlyOn fn f atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ∃ x ∈ K, ε ≤ dist (f x) (fn n x) := by
    simp only [Filter.Frequently, not_exists, not_and, not_le]
    exact hnot
  obtain ⟨u, hu, huε⟩ := exists_seq_forall_of_frequently hfreq
  choose xn hxn hεn using huε
  obtain ⟨x, _, v, hv, hvx⟩ := hK.tendsto_subseq hxn
  have hFn := h (u ∘ v) (hu.comp hv.tendsto_atTop) (xn ∘ v) x hvx
  have hf' := hf.continuousAt.tendsto.comp hvx
  have hdist := hf'.dist hFn
  rw [dist_self] at hdist
  have hlt := hdist.eventually (gt_mem_nhds hε)
  have hfals : ∀ᶠ _ : ℕ in atTop, False := hlt.mono fun n hn => (not_lt_of_ge (hεn (v n))) hn
  exact hfals.exists.elim fun _ hn => hn

/-- Local uniform convergence and convergence of Gaussian integrals give convergence in the function
topology (`thm:jcont:CC`). -/
theorem tendsto_cicm_of_locallyUniform_and_gaussian {fn : ℕ → ↥cicm} {f : ↥cicm}
    (hu : ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n => (fn n).1) f.1 atTop K)
    (hg : ∀ a : ℝ, 0 < a →
      Tendsto (fun n => ∫ x, Real.exp (-(a * x ^ 2)) * (fn n).1 x) atTop
        (𝓝 (∫ x, Real.exp (-(a * x ^ 2)) * f.1 x))) :
    Tendsto fn atTop (@nhds _ cicmTopology f) := by
  have huInv (K : Set ℝ) (hK : IsCompact K) : TendstoUniformlyOn (fun n x => ((fn n).1 x)⁻¹)
      (fun x => (f.1 x)⁻¹) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne f.2.1.continuousOn
    let a := f.1 x₀
    have ha : 0 < a := f.2.2.1 x₀
    have hle : ∀ x ∈ K, a ≤ f.1 x := fun x hx => hmin hx
    let δ := min (a / 2) (ε * a ^ 2 / 2)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδa : δ ≤ a / 2 := min_le_left _ _
    have hδε : δ ≤ ε * a ^ 2 / 2 := min_le_right _ _
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hu K hK)) δ hδ] with n hn
    intro x hx
    have hx₁ := hle x hx
    have hx₂ := hn x hx
    rw [Real.dist_eq] at hx₂
    have hx' : a / 2 ≤ (fn n).1 x := by linarith [le_abs_self (f.1 x - (fn n).1 x)]
    have hpos : 0 < f.1 x * (fn n).1 x := mul_pos (f.2.2.1 x) ((fn n).2.2.1 x)
    have heq : (f.1 x)⁻¹ - ((fn n).1 x)⁻¹ =
        ((fn n).1 x - f.1 x) / (f.1 x * (fn n).1 x) := by
      field_simp [(f.2.2.1 x).ne', ((fn n).2.2.1 x).ne']
    rw [Real.dist_eq, heq, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, abs_sub_comm]
    calc
      _ < δ := hx₂
      _ ≤ ε * a ^ 2 / 2 := hδε
      _ ≤ _ := by
        have hprod := mul_le_mul hx₁ hx' (by positivity : 0 ≤ a / 2) (f.2.2.1 x).le
        nlinarith only [mul_le_mul_of_nonneg_left hprod hε.le]
  have hF : Tendsto (fun n => (⟨(fn n).1, (fn n).2.1⟩ : C(ℝ, ℝ))) atTop
      (𝓝 ⟨f.1, f.2.1⟩) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hu
  have hI : Tendsto (fun n => (⟨fun x => ((fn n).1 x)⁻¹,
      (fn n).2.1.inv₀ (fun x => ((fn n).2.2.1 x).ne')⟩ : C(ℝ, ℝ))) atTop
      (𝓝 ⟨fun x => (f.1 x)⁻¹, f.2.1.inv₀ (fun x => (f.2.2.1 x).ne')⟩) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr huInv
  let valueCoord (g : ↥cicm) : C(ℝ, ℝ) := ⟨g.1, g.2.1⟩
  let inverseCoord (g : ↥cicm) : C(ℝ, ℝ) :=
    ⟨fun x => (g.1 x)⁻¹, g.2.1.inv₀ (fun x => (g.2.2.1 x).ne')⟩
  let gaussianCoord (a : {a : ℝ // 0 < a}) (g : ↥cicm) : ℝ :=
    ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * g.1 x
  let valueTopology := TopologicalSpace.induced valueCoord inferInstance
  let inverseTopology := TopologicalSpace.induced inverseCoord inferInstance
  let gaussianTopology (a : {a : ℝ // 0 < a}) :=
    TopologicalSpace.induced (gaussianCoord a) inferInstance
  have hNhds : @nhds ↥cicm cicmTopology f =
      (@nhds ↥cicm valueTopology f ⊓ @nhds ↥cicm inverseTopology f) ⊓
        (⨅ a, @nhds ↥cicm (gaussianTopology a) f) := by
    calc
      @nhds ↥cicm cicmTopology f =
          @nhds ↥cicm ((valueTopology ⊓ inverseTopology) ⊓ iInf gaussianTopology) f := rfl
      _ = @nhds ↥cicm (valueTopology ⊓ inverseTopology) f ⊓
          @nhds ↥cicm (iInf gaussianTopology) f :=
        nhds_inf (t₁ := valueTopology ⊓ inverseTopology) (t₂ := iInf gaussianTopology) (a := f)
      _ = _ := congrArg₂ (fun u v : Filter ↥cicm => u ⊓ v)
        (nhds_inf (t₁ := valueTopology) (t₂ := inverseTopology) (a := f))
        (nhds_iInf (t := gaussianTopology) (a := f))
  have tendsto_induced_coord {Y : Type} [TopologicalSpace Y] (coord : ↥cicm → Y)
      (hcoord : Tendsto (coord ∘ fn) atTop (𝓝 (coord f))) :
      Tendsto fn atTop (@nhds ↥cicm (TopologicalSpace.induced coord inferInstance) f) := by
    exact Eq.mpr (congrArg (Tendsto fn atTop) (nhds_induced coord f))
      (tendsto_comap_iff.mpr hcoord)
  refine Eq.mpr (congrArg (Tendsto fn atTop) hNhds) ?_
  exact tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_induced_coord valueCoord hF,
    tendsto_induced_coord inverseCoord hI⟩,
    tendsto_iInf.mpr fun a => tendsto_induced_coord (gaussianCoord a) (hg a.1 a.2)⟩

end GreensCDRP
end
