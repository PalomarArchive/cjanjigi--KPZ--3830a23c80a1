module

public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib
import GreensCDRP.Analysis.PositiveUniformLimit
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Analysis
import GreensCDRP.Topology.CICM.Measure
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.Complete
import GreensCDRP.Topology.ICM.Convergence
import GreensCDRP.Topology.Provider.ICMTestFamilyExists

/-!
# Limits of Cauchy sequences in `cicm`

The CICM lemma following `lem:ICM`: first take the positive locally uniform limit of the
functions and their reciprocals. Apply `lem:ICM` to their density measures and identify its
limit with the density of that same function using compact tests.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- The CICM lemma following `lem:ICM`: uniform convergence of a positive function and its
reciprocal on each window gives convergence of their combined window suprema. -/
theorem tendsto_cicmSup_of_tendstoUniformlyOn {f : ℕ → ↥cicm} {f₀ : ↥cicm}
    (hu : ∀ m : ℕ, TendstoUniformlyOn (fun n => (f n).1) f₀.1 atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)))
    (hv : ∀ m : ℕ, TendstoUniformlyOn (fun n x => 1 / (f n).1 x)
      (fun x => 1 / f₀.1 x) atTop (Set.Icc (-(m + 1 : ℝ)) (m + 1))) :
    ∀ m : ℕ, Tendsto (fun n =>
      sSup ((fun x : ℝ => |(f n).1 x - f₀.1 x| + |1 / (f n).1 x - 1 / f₀.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ))) atTop (𝓝 0) := by
  intro m
  apply Metric.tendsto_atTop.2
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hu m) (ε / 3) he)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hv m) (ε / 3) he)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cicmSup_nonneg (f n) f₀ m)]
  have hbound : sSup ((fun x : ℝ => |(f n).1 x - f₀.1 x| +
      |1 / (f n).1 x - 1 / f₀.1 x|) ''
      Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) ≤ 2 * (ε / 3) := by
    apply sSup_image_Icc_le (neg_le_self (by positivity))
    intro x hx
    have h₁ := hN₁ n (le_trans (le_max_left _ _) hn) x hx
    have h₂ := hN₂ n (le_trans (le_max_right _ _) hn) x hx
    rw [Real.dist_eq, abs_sub_comm] at h₁ h₂
    change |(f n).1 x - f₀.1 x| + |1 / (f n).1 x - 1 / f₀.1 x| ≤ 2 * (ε / 3)
    linarith only [h₁, h₂]
  linarith only [hbound, hε]

/-- The CICM lemma following `lem:ICM`: Cauchy window suprema and Gaussian coordinates
converge to those of a single positive admissible function. -/
theorem exists_cicm_limit_of_cauchySeq {f : ℕ → ↥cicm}
    (hρ : ∀ m : ℕ, ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N,
      sSup ((fun x : ℝ => |(f p).1 x - (f q).1 x| + |1 / (f p).1 x - 1 / (f q).1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ)) < ε)
    (hI : ∀ m : ℕ,
      CauchySeq fun n => ∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * (f n).1 y) :
    ∃ F : ↥cicm,
      (∀ m : ℕ, Tendsto (fun n =>
        sSup ((fun x : ℝ => |(f n).1 x - F.1 x| + |1 / (f n).1 x - 1 / F.1 x|) ''
          Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ))) atTop (𝓝 0)) ∧
      ∀ m : ℕ, Tendsto (fun n => ∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * (f n).1 y)
        atTop (𝓝 (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * F.1 y)) := by
  -- The window coordinates control the functions and their reciprocals separately.
  have hu : ∀ m : ℕ, UniformCauchySeqOn (fun n => (f n).1) atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    intro m
    apply Metric.uniformCauchySeqOn_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := hρ m ε hε
    refine ⟨N, fun p hp q hq x hx => ?_⟩
    have hh := abs_sub_add_abs_one_div_sub_le_cicmSup (f p) (f q) m hx
    rw [Real.dist_eq]
    linarith only [hh, hN p hp q hq, abs_nonneg (1 / (f p).1 x - 1 / (f q).1 x)]
  have hv : ∀ m : ℕ, UniformCauchySeqOn (fun n x => 1 / (f n).1 x) atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    intro m
    apply Metric.uniformCauchySeqOn_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := hρ m ε hε
    refine ⟨N, fun p hp q hq x hx => ?_⟩
    have hh := abs_sub_add_abs_one_div_sub_le_cicmSup (f p) (f q) m hx
    rw [Real.dist_eq]
    linarith only [hh, hN p hp q hq, abs_nonneg ((f p).1 x - (f q).1 x)]
  obtain ⟨F, hFc, hFp, hFu, hFv⟩ := exists_pos_limit_of_uniformCauchySeqOn
    (fun n => (f n).2.1) (fun n x => (f n).2.2.1 x) hu hv
  -- Locally uniform convergence gives Cauchy compact-test integrals of the density measures.
  obtain ⟨φ, hφ⟩ := Provider.exists_icm_test_family
  let ζ : ℕ → ↥(icm ∪ {0}) := fun n =>
    ⟨volume.withDensity (fun x => ENNReal.ofReal ((f n).1 x)),
      Or.inl (cicm_withDensity_mem_icm (f n))⟩
  have hζ (n : ℕ) (ψ : ℝ → ℝ) : ∫ x, ψ x ∂(ζ n).1 = ∫ x, ψ x * (f n).1 x :=
    integral_withDensity_ofReal (f n).2.1 (fun x => ((f n).2.2.1 x).le) ψ
  have htest (ψ : ℝ → ℝ) (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
      Tendsto (fun n => ∫ x, ψ x ∂(ζ n).1) atTop (𝓝 (∫ x, ψ x * F x)) := by
    simp_rw [hζ]
    exact tendsto_integral_mul_of_tendstoUniformlyOn (fun n => (f n).2.1) hFc hFu hc hs
  -- Apply the coordinate form of ICM completeness to the represented measures.
  obtain ⟨ζ₀, hC₀, hG₀⟩ := exists_icm_limit_of_cauchySeq ⟨φ, hφ⟩
    (fun j => (htest _ (hφ.1 j).1 (hφ.1 j).2.2).cauchySeq)
    (fun m => by simpa only [hζ] using hI m)
  have hvague := (icm_tendsto_of_coord ⟨φ, hφ⟩ hC₀ hG₀).1
  -- Compact tests identify the ICM limit with the density of this same function F.
  let ν : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (F x))
  have hν : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    rw [withDensity_apply _ hK.measurableSet]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => (hFp x).le))).1
      (hFc.continuousOn.integrableOn_compact hK).2
  have hidentify : ζ₀.1 = ν := by
    have := isFiniteMeasureOnCompacts_of_mem_icm_union_zero ζ₀.2
    have := hν
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro ψ
    rw [integral_withDensity_ofReal hFc (fun x => (hFp x).le)]
    exact tendsto_nhds_unique (hvague _ ψ.continuous ψ.hasCompactSupport)
      (htest _ ψ.continuous ψ.hasCompactSupport)
  -- Admissibility and Gaussian convergence now come from ICM completeness and identification.
  have hfinite : ∀ a : ℝ, 0 < a →
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * F x)) < ⊤ := by
    intro a ha
    have hi := integrable_exp_of_mem_icm_union_zero ζ₀.2 ha
    rw [hidentify] at hi
    have hiF := (integrable_withDensity_ofReal_iff hFc (fun x => (hFp x).le)).1 hi
    exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun x => mul_nonneg (Real.exp_pos _).le (hFp x).le))).1 hiF.2
  let F₀ : ↥cicm := ⟨F, hFc, hFp, hfinite⟩
  refine ⟨F₀, ?_, ?_⟩
  -- Uniform convergence of both functions gives convergence of the window suprema.
  · exact tendsto_cicmSup_of_tendstoUniformlyOn hFu hFv
  · intro m
    have hg := hG₀ m
    simp only [hζ] at hg
    rw [hidentify, integral_withDensity_ofReal hFc (fun x => (hFp x).le)] at hg
    exact hg


end GreensCDRP

end
